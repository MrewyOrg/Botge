"""HTTPS-only URL opening helpers that refuse insecure redirects and embedded credentials."""

from http.client import HTTPMessage
from typing import IO, Protocol, Self, cast, override
from urllib.error import URLError
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener


class HttpStream(Protocol):
    """Minimal readable binary stream returned by `open_https`."""

    def __enter__(self) -> Self:
        """Enter the response context."""
        raise NotImplementedError

    def __exit__(self, *args: object) -> None:
        """Exit and close the response context."""

    def read(self, size: int = -1, /) -> bytes:
        """Read up to `size` bytes (or all remaining bytes when negative)."""
        raise NotImplementedError


def _require_https_url(url: str) -> str:
    """Validate that `url` uses HTTPS with a host and no embedded credentials."""
    parsed = urlsplit(url)
    if parsed.scheme != 'https' or not parsed.hostname or parsed.username or parsed.password:
        msg = f'Refusing non-HTTPS or credentialed URL: {url}'
        raise URLError(msg)
    return url


class HttpsOnlyRedirectHandler(HTTPRedirectHandler):
    """Redirect handler that rejects downgrades to non-HTTPS or credentialed targets."""

    @override
    def redirect_request(
        self,
        req: Request,
        fp: IO[bytes],
        code: int,
        msg: str,
        headers: HTTPMessage,
        newurl: str,
    ) -> Request | None:
        """Validate `newurl` before allowing urllib to follow an HTTP redirect."""
        _require_https_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def open_https(url: str, *, timeout: float) -> HttpStream:
    """Open `url` over HTTPS and refuse any redirect to non-HTTPS or credentialed URLs."""
    validated = _require_https_url(url)
    opener = build_opener(HttpsOnlyRedirectHandler)
    return cast('HttpStream', opener.open(validated, timeout=timeout))
