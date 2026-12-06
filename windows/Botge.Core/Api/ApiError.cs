namespace Botge.Api;

/// <summary>How a Botge API request failed.</summary>
public enum ApiFailure
{
    /// <summary>Botge is busy or asked the client to slow down.</summary>
    Busy,

    /// <summary>The body was not the JSON the client understands.</summary>
    Malformed,

    /// <summary>The request could not reach Botge.</summary>
    Network,

    /// <summary>The route does not exist, for example when the app API is disabled.</summary>
    NotFound,

    /// <summary>The user lacks the permission the operation needs.</summary>
    PermissionDenied,

    /// <summary>Botge rejected the request.</summary>
    Rejected,

    /// <summary>Discord no longer accepts the login.</summary>
    SignedOut,

    /// <summary>Botge or Discord failed.</summary>
    Unavailable,
}

/// <summary>A failed Botge API request.</summary>
public sealed class ApiException : Exception
{
    /// <summary>Creates an error classified from an HTTP status.</summary>
    /// <param name="status">The HTTP status, outside 2xx and 401.</param>
    /// <param name="message">The explanation Botge sent.</param>
    public ApiException(int status, string? message)
        : this(Classify(status), message)
    {
    }

    /// <summary>Creates an error of a known kind.</summary>
    /// <param name="failure">The kind of failure.</param>
    /// <param name="detail">The explanation Botge sent, when it sent one.</param>
    public ApiException(ApiFailure failure, string? detail = null)
        : base(detail ?? failure.ToString())
    {
        Failure = failure;
        Detail = detail;
    }

    /// <summary>The kind of failure.</summary>
    public ApiFailure Failure { get; }

    /// <summary>The explanation Botge sent, when it sent one.</summary>
    public string? Detail { get; }

    private static ApiFailure Classify(int status) =>
        status switch
        {
            403 => ApiFailure.PermissionDenied,
            404 => ApiFailure.NotFound,
            429 or 503 => ApiFailure.Busy,
            >= 400 and <= 499 => ApiFailure.Rejected,
            _ => ApiFailure.Unavailable,
        };
}
