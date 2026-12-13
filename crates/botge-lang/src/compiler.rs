//! Bounded subprocess client for the Lean 4 `botge_lang` compiler binary.

use std::{
  path::{Path, PathBuf},
  process::Stdio,
  time::Duration,
};

use tokio::{
  io::{AsyncReadExt as _, AsyncWriteExt as _},
  process::Command,
};

use crate::{
  error::LangError,
  plan::{CompileRequest, RawCompileResponse, RenderPlan},
};

/// Environment variable specifying the path to the `botge_lang` executable.
pub const ENV_BOTGE_LANG_BIN: &str = "BOTGE_LANG_BIN";

/// Maximum input source byte length accepted before spawning the compiler.
pub const MAX_SOURCE_BYTES: usize = 4096;

/// Maximum stdout bytes read from `botge_lang` to protect memory.
pub const MAX_STDOUT_BYTES: usize = 256 * 1024;

/// Default wall-clock deadline for one compilation call.
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(2);

/// Bounded wrapper around the compiled Lean 4 `botge_lang` binary.
#[derive(Clone, Debug)]
pub struct Compiler {
  binary: PathBuf,
  timeout: Duration,
}

impl Compiler {
  /// Constructs a compiler pointing at `binary` with the default 2-second timeout.
  #[must_use]
  pub fn new(binary: impl Into<PathBuf>) -> Self {
    Self {
      binary: binary.into(),
      timeout: DEFAULT_TIMEOUT,
    }
  }

  /// Overrides the process execution timeout (useful for bounded tests).
  #[must_use]
  pub const fn with_timeout(mut self, timeout: Duration) -> Self {
    self.timeout = timeout;
    self
  }

  /// Resolves the compiler binary from [`ENV_BOTGE_LANG_BIN`].
  ///
  /// # Errors
  ///
  /// Returns [`LangError::BinaryNotFound`] if the variable is unset or empty.
  pub fn from_env() -> Result<Self, LangError> {
    Self::from_env_value(std::env::var(ENV_BOTGE_LANG_BIN).ok())
  }

  /// Resolves the compiler binary from an optional environment-variable value.
  ///
  /// # Errors
  ///
  /// Returns [`LangError::BinaryNotFound`] if `raw` is `None` or whitespace-only.
  pub(crate) fn from_env_value(raw: Option<String>) -> Result<Self, LangError> {
    let path = raw
      .filter(|value| !value.trim().is_empty())
      .ok_or_else(|| LangError::BinaryNotFound(format!("${ENV_BOTGE_LANG_BIN} unset")))?;
    Ok(Self::new(path))
  }

  /// Returns the configured path to the `botge_lang` executable.
  #[must_use]
  pub fn binary_path(&self) -> &Path {
    &self.binary
  }

  /// Compiles `source` with the given catalog `overlays` tokens into a verified [`RenderPlan`].
  ///
  /// # Errors
  ///
  /// Returns [`LangError::SourceTooLarge`] if `source` exceeds [`MAX_SOURCE_BYTES`],
  /// [`LangError::Compile`] when the expression is invalid, or a process/IO error on failure.
  pub async fn compile(&self, source: &str, overlays: &[String]) -> Result<RenderPlan, LangError> {
    if source.len() > MAX_SOURCE_BYTES {
      return Err(LangError::SourceTooLarge);
    }
    let payload = serde_json::to_vec(&CompileRequest { source, overlays }).map_err(process_err)?;

    let mut child = Command::new(&self.binary)
      .arg("--compile")
      .stdin(Stdio::piped())
      .stdout(Stdio::piped())
      .stderr(Stdio::piped())
      .kill_on_drop(true)
      .spawn()
      .map_err(|err| spawn_err(&self.binary, &err))?;

    let (mut stdin, stdout_pipe, mut stderr_pipe) =
      zip_pipes(child.stdin.take(), child.stdout.take(), child.stderr.take())?;
    stdin.write_all(&payload).await.map_err(process_err)?;
    drop(stdin);

    let result = tokio::time::timeout(self.timeout, async {
      let mut bounded_out = stdout_pipe.take((MAX_STDOUT_BYTES + 1) as u64);
      let mut out_buf = Vec::new();
      let mut err_buf = Vec::new();
      let (out_res, err_res) = tokio::join!(
        bounded_out.read_to_end(&mut out_buf),
        drain_bounded_stderr(&mut stderr_pipe, &mut err_buf)
      );
      out_res.and(err_res).map_err(process_err)?;
      if out_buf.len() > MAX_STDOUT_BYTES {
        return Err(LangError::OutputTooLarge);
      }

      let status = child.wait().await.map_err(process_err)?;
      if !status.success() {
        let stderr_text = String::from_utf8_lossy(&err_buf);
        return Err(LangError::ProcessFailed(format!(
          "exit status {status}: {stderr_text}"
        )));
      }
      Ok(out_buf)
    })
    .await
    .map_err(|_elapsed| LangError::Timeout)??;

    let response: RawCompileResponse =
      serde_json::from_slice(&result).map_err(|err| LangError::InvalidOutput(err.to_string()))?;

    if response.ok {
      response
        .plan
        .ok_or_else(|| LangError::InvalidOutput("missing plan on ok response".to_owned()))
    } else {
      let diag = response
        .error
        .ok_or_else(|| LangError::InvalidOutput("missing error on failed response".to_owned()))?;
      Err(LangError::Compile(diag))
    }
  }
}

/// Collects piped child stdio handles.
///
/// # Errors
///
/// Returns [`LangError::ProcessFailed`] when any stdio pipe is missing.
pub(crate) fn zip_pipes<I, O, E>(
  stdin: Option<I>,
  stdout: Option<O>,
  stderr: Option<E>,
) -> Result<(I, O, E), LangError> {
  stdin
    .zip(stdout)
    .zip(stderr)
    .map(|((i, o), e)| (i, o, e))
    .ok_or_else(|| process_err("missing child stdio pipe"))
}

fn process_err(err: impl std::fmt::Display) -> LangError {
  LangError::ProcessFailed(err.to_string())
}

/// Drains `stderr` to EOF while retaining at most 4 KiB to avoid broken-pipe errors.
///
/// # Errors
///
/// Returns an `std::io::Error` if reading from the child stderr pipe fails.
async fn drain_bounded_stderr(
  stderr: &mut tokio::process::ChildStderr,
  err_buf: &mut Vec<u8>,
) -> std::io::Result<usize> {
  const MAX_STDERR_CAPTURE: usize = 4096;
  let mut chunk = [0u8; 1024];
  let mut total = 0usize;
  loop {
    let read = stderr.read(&mut chunk).await?;
    if read == 0 {
      return Ok(total);
    }
    total = total.saturating_add(read);
    let remaining = MAX_STDERR_CAPTURE.saturating_sub(err_buf.len());
    if remaining > 0 {
      err_buf.extend(chunk.iter().take(read.min(remaining)).copied());
    }
  }
}

fn spawn_err(binary: &Path, err: &std::io::Error) -> LangError {
  if err.kind() == std::io::ErrorKind::NotFound {
    LangError::BinaryNotFound(binary.display().to_string())
  } else {
    process_err(err)
  }
}
