using System.Buffers;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using Windows.Security.Cryptography;
using Windows.Security.Cryptography.DataProtection;

namespace Botge.Services;

/// <summary>Stores encrypted Discord tokens under <c>%LOCALAPPDATA%\Botge\secrets</c> using Windows DPAPI.</summary>
/// <param name="directory">Optional folder path. Defaults to <c>%LOCALAPPDATA%\Botge\secrets</c>.</param>
public sealed class DpapiSecretStore(string? directory = null) : ISecretStore
{
    private const string LegacyDescriptor = "LOCAL=user";

    private static readonly byte[] Entropy = "Botge.Windows.Dpapi.v1"u8.ToArray();

    private static readonly SearchValues<char> KeyChars =
        SearchValues.Create("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_.");

    private readonly string _directory = directory ?? Path.Join(
        Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData),
        "Botge",
        "secrets");

    /// <inheritdoc />
    public byte[]? Read(string key)
    {
        if (FilePath(key) is not { } path)
        {
            return null;
        }

        try
        {
            if (!File.Exists(path))
            {
                return null;
            }

            var protectedBytes = File.ReadAllBytes(path);
            if (protectedBytes.Length == 0)
            {
                return null;
            }

            try
            {
                return ProtectedData.Unprotect(protectedBytes, Entropy, DataProtectionScope.CurrentUser);
            }
            catch (CryptographicException)
            {
                return ReadLegacy(protectedBytes);
            }
        }
        catch (Exception exception) when (exception is IOException or UnauthorizedAccessException or CryptographicException or COMException)
        {
            return null;
        }
    }

    /// <inheritdoc />
    public void Write(string key, byte[] value)
    {
        var path = FilePath(key) ?? throw new ArgumentException("Secret key is invalid.", nameof(key));
        var protectedBytes = ProtectedData.Protect(value, Entropy, DataProtectionScope.CurrentUser);
        AtomicFile.WriteAllBytes(path, protectedBytes);
    }

    /// <inheritdoc />
    public void Delete(string key)
    {
        if (FilePath(key) is not { } path)
        {
            return;
        }

        try
        {
            // Deleting a missing file succeeds, so only a locked or protected file fails.
            File.Delete(path);
        }
        catch (DirectoryNotFoundException)
        {
            // Nothing was ever saved.
        }
        catch (UnauthorizedAccessException exception)
        {
            throw new IOException("The saved secret could not be removed.", exception);
        }
    }

    private static byte[] ReadLegacy(byte[] protectedBytes) =>
        Task.Run(async () =>
        {
            var provider = new DataProtectionProvider(LegacyDescriptor);
            var buffer = await provider.UnprotectAsync(
                CryptographicBuffer.CreateFromByteArray(protectedBytes));
            CryptographicBuffer.CopyToByteArray(buffer, out var clearBytes);
            return clearBytes;
        }).GetAwaiter().GetResult();

    private string? FilePath(string key) =>
        key.Length == 0 || key.Contains("..", StringComparison.Ordinal) || key.AsSpan().ContainsAnyExcept(KeyChars)
            ? null
            : Path.Join(_directory, $"{key}.dpapi");
}
