using System.Text.Json;
using System.Text.Json.Serialization;

namespace Botge.Services;

/// <summary>Persisted window size and maximized state.</summary>
/// <param name="Width">The restored window width in physical pixels.</param>
/// <param name="Height">The restored window height in physical pixels.</param>
/// <param name="IsMaximized">Whether the window was maximized.</param>
public readonly record struct WindowBounds(int Width, int Height, bool IsMaximized);

/// <summary>Persisted local preferences for this Windows user.</summary>
/// <param name="AppLock">Whether App Lock is on.</param>
/// <param name="AppLockTimeout">How long the app may stay in the background before it locks.</param>
/// <param name="Appearance">The chosen app theme.</param>
/// <param name="SelectedGuildId">The last selected Discord server ID.</param>
/// <param name="WindowBounds">The last window size and maximized state.</param>
public readonly record struct UserPreferences(
    bool AppLock,
    AppLockTimeout AppLockTimeout,
    AppearancePreference Appearance,
    string? SelectedGuildId,
    WindowBounds WindowBounds);

/// <summary>Local user preferences stored atomically in <c>%LOCALAPPDATA%\Botge\preferences.json</c>.</summary>
public static class AppPreferences
{
    /// <summary>Minimum allowed window width in physical pixels.</summary>
    public const int MinWindowWidth = 640;

    /// <summary>Minimum allowed window height in physical pixels.</summary>
    public const int MinWindowHeight = 480;

    /// <summary>Maximum persisted window width or height in physical pixels.</summary>
    public const int MaxWindowSize = 16384;

    private static readonly Lock Gate = new();

    /// <summary>Default window size and maximized state.</summary>
    public static WindowBounds DefaultWindowBounds { get; } = new(1140, 780, IsMaximized: false);

    private static readonly UserPreferences Defaults = new(
        AppLock: false,
        AppLockTimeout.Immediately,
        AppearancePreference.System,
        SelectedGuildId: null,
        DefaultWindowBounds);

    private static readonly JsonSerializerOptions JsonOptions = new(JsonSerializerDefaults.Web)
    {
        Converters = { new JsonStringEnumConverter() },
    };

    private static UserPreferences? s_cachedDefault;

    /// <summary>Default preferences path in local application data.</summary>
    public static string DefaultPath => Path.Join(
        Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData),
        "Botge",
        "preferences.json");

    /// <summary>Whether App Lock is on.</summary>
    public static bool IsAppLockEnabled => Load().AppLock;

    /// <summary>How long the app may stay in the background before it locks.</summary>
    public static AppLockTimeout AppLockTimeout => Load().AppLockTimeout;

    /// <summary>The chosen light, dark, or system appearance.</summary>
    public static AppearancePreference Appearance => Load().Appearance;

    /// <summary>The last selected Discord server ID, if any.</summary>
    public static string? SelectedGuildId => Load().SelectedGuildId;

    /// <summary>The last persisted window size and maximized state.</summary>
    public static WindowBounds WindowBounds => Load().WindowBounds;

    /// <summary>Loads preferences from <paramref name="path"/>.</summary>
    /// <param name="path">Optional preferences file path. Defaults to <see cref="DefaultPath"/>.</param>
    /// <returns>The stored preferences, or defaults when absent or unreadable.</returns>
    public static UserPreferences Load(string? path = null)
    {
        var target = path ?? DefaultPath;
        lock (Gate)
        {
            if (path is null && s_cachedDefault is { } cached)
            {
                return cached;
            }

            var loaded = LoadFromDisk(target);
            if (IsDefaultPath(target))
            {
                s_cachedDefault = loaded;
            }

            return loaded;
        }
    }

    /// <summary>Saves <paramref name="preferences"/> atomically to <paramref name="path"/>.</summary>
    /// <param name="preferences">The preferences to persist.</param>
    /// <param name="path">Optional preferences file path. Defaults to <see cref="DefaultPath"/>.</param>
    public static void Save(UserPreferences preferences, string? path = null)
    {
        var target = path ?? DefaultPath;
        var normalized = Normalize(preferences);
        lock (Gate)
        {
            var stored = new StoredPreferences(
                normalized.AppLock,
                normalized.AppLockTimeout,
                normalized.Appearance,
                normalized.SelectedGuildId,
                normalized.WindowBounds);
            AtomicFile.WriteAllText(target, JsonSerializer.Serialize(stored, JsonOptions));

            if (IsDefaultPath(target))
            {
                s_cachedDefault = normalized;
            }
        }
    }

    /// <summary>Updates App Lock settings while preserving appearance, selected server, and window bounds.</summary>
    /// <param name="enabled">Whether App Lock is on.</param>
    /// <param name="timeout">When to ask again.</param>
    /// <param name="path">Optional preferences file path.</param>
    public static void SaveAppLock(bool enabled, AppLockTimeout timeout, string? path = null)
    {
        lock (Gate)
        {
            Save(Load(path) with { AppLock = enabled, AppLockTimeout = timeout }, path);
        }
    }

    /// <summary>Updates Appearance while preserving App Lock, selected server, and window bounds.</summary>
    /// <param name="appearance">The chosen theme.</param>
    /// <param name="path">Optional preferences file path.</param>
    public static void SaveAppearance(AppearancePreference appearance, string? path = null)
    {
        lock (Gate)
        {
            Save(Load(path) with { Appearance = appearance }, path);
        }
    }

    /// <summary>Updates SelectedGuildId while preserving App Lock, appearance, and window bounds.</summary>
    /// <param name="guildId">The selected Discord server ID.</param>
    /// <param name="path">Optional preferences file path.</param>
    public static void SaveSelectedGuild(string? guildId, string? path = null)
    {
        lock (Gate)
        {
            Save(Load(path) with { SelectedGuildId = guildId }, path);
        }
    }

    /// <summary>Updates WindowBounds while preserving App Lock, appearance, and selected server.</summary>
    /// <param name="bounds">The window size and maximized state.</param>
    /// <param name="path">Optional preferences file path.</param>
    public static void SaveWindowBounds(WindowBounds bounds, string? path = null)
    {
        lock (Gate)
        {
            Save(Load(path) with { WindowBounds = bounds }, path);
        }
    }

    private static UserPreferences LoadFromDisk(string target)
    {
        try
        {
            if (!File.Exists(target))
            {
                return Defaults;
            }

            var json = File.ReadAllText(target);
            var stored = JsonSerializer.Deserialize<StoredPreferences>(json, JsonOptions);
            if (stored is null)
            {
                return Defaults;
            }

            var timeout = stored.AppLockTimeout is { } rawTimeout && Enum.IsDefined(rawTimeout)
                ? rawTimeout
                : AppLockTimeout.Immediately;
            var appearance = stored.Appearance is { } rawAppearance && Enum.IsDefined(rawAppearance)
                ? rawAppearance
                : AppearancePreference.System;
            var bounds = stored.WindowBounds ?? DefaultWindowBounds;
            return Normalize(new UserPreferences(stored.AppLock, timeout, appearance, stored.SelectedGuildId, bounds));
        }
        catch (Exception exception) when (exception is IOException or UnauthorizedAccessException or JsonException)
        {
            return Defaults;
        }
    }

    private static UserPreferences Normalize(UserPreferences preferences) =>
        preferences with
        {
            SelectedGuildId = string.IsNullOrWhiteSpace(preferences.SelectedGuildId)
                ? null
                : preferences.SelectedGuildId.Trim(),
            WindowBounds = NormalizeWindowBounds(preferences.WindowBounds),
        };

    private static WindowBounds NormalizeWindowBounds(WindowBounds bounds) =>
        bounds.Width is >= MinWindowWidth and <= MaxWindowSize
        && bounds.Height is >= MinWindowHeight and <= MaxWindowSize
            ? bounds
            : DefaultWindowBounds with { IsMaximized = bounds.IsMaximized };

    private static bool IsDefaultPath(string target) =>
        string.Equals(target, DefaultPath, StringComparison.OrdinalIgnoreCase);

    private sealed record StoredPreferences(
        bool AppLock,
        AppLockTimeout? AppLockTimeout,
        AppearancePreference? Appearance,
        string? SelectedGuildId,
        WindowBounds? WindowBounds = null);
}
