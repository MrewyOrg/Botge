namespace Botge;

/// <summary>The color scheme chosen in Settings.</summary>
public enum AppearancePreference
{
    /// <summary>Follow Windows light or dark mode.</summary>
    System,

    /// <summary>Always use light mode.</summary>
    Light,

    /// <summary>Always use dark mode.</summary>
    Dark,
}

/// <summary>How long the app may stay in the background before App Lock asks again.</summary>
public enum AppLockTimeout
{
    /// <summary>Ask every time the app returns.</summary>
    Immediately,

    /// <summary>Ask after one minute.</summary>
    OneMinute,

    /// <summary>Ask after fifteen minutes.</summary>
    FifteenMinutes,

    /// <summary>Ask after one hour.</summary>
    OneHour,
}

/// <summary>Decides when App Lock covers the window.</summary>
public static class AppLockPolicy
{
    /// <summary>Whether the window should ask for Windows Hello.</summary>
    /// <param name="enabled">Whether App Lock is on.</param>
    /// <param name="timeout">How long a backgrounded app may stay unlocked.</param>
    /// <param name="backgroundedAt">When the window deactivated, or <see langword="null"/> at launch.</param>
    /// <param name="now">The current time.</param>
    /// <returns><see langword="true"/> when the lock screen should show.</returns>
    public static bool RequiresUnlock(
        bool enabled,
        AppLockTimeout timeout,
        DateTimeOffset? backgroundedAt,
        DateTimeOffset now)
    {
        if (!enabled)
        {
            return false;
        }

        if (backgroundedAt is null || now < backgroundedAt.Value)
        {
            return true;
        }

        var grace = timeout switch
        {
            AppLockTimeout.Immediately => TimeSpan.Zero,
            AppLockTimeout.OneMinute => TimeSpan.FromMinutes(1),
            AppLockTimeout.FifteenMinutes => TimeSpan.FromMinutes(15),
            AppLockTimeout.OneHour => TimeSpan.FromHours(1),
            _ => TimeSpan.Zero,
        };
        return now - backgroundedAt.Value >= grace;
    }
}
