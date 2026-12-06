using Windows.Storage;

namespace Botge.Services;

/// <summary>App Lock choices kept in local settings for this Windows user.</summary>
public static class AppLockPreferences
{
    private const string EnabledKey = "appLock";
    private const string TimeoutKey = "appLockTimeout";

    /// <summary>Whether App Lock is on.</summary>
    public static bool IsEnabled =>
        ApplicationData.Current.LocalSettings.Values[EnabledKey] is bool enabled && enabled;

    /// <summary>How long the app may stay in the background before it locks.</summary>
    public static AppLockTimeout Timeout =>
        ApplicationData.Current.LocalSettings.Values[TimeoutKey] is string name
        && Enum.TryParse(name, out AppLockTimeout timeout)
            ? timeout
            : AppLockTimeout.Immediately;

    /// <summary>Saves the toggle and the timeout.</summary>
    /// <param name="enabled">Whether App Lock is on.</param>
    /// <param name="timeout">When to ask again.</param>
    public static void Save(bool enabled, AppLockTimeout timeout)
    {
        var values = ApplicationData.Current.LocalSettings.Values;
        values[EnabledKey] = enabled;
        values[TimeoutKey] = timeout.ToString();
    }
}
