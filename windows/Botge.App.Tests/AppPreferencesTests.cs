using Xunit;

namespace Botge.App.Tests;

public sealed class AppPreferencesTests
{
    [Fact]
    public void DefaultsWhenMissingCorruptOrInvalidAndRoundTripsHelpers()
    {
        var root = Path.Join(Path.GetTempPath(), $"botge-prefs-{Guid.NewGuid():N}");
        var path = Path.Join(root, "preferences.json");
        try
        {
            var initial = AppPreferences.Load(path);
            Assert.False(initial.AppLock);
            Assert.Equal(AppLockTimeout.Immediately, initial.AppLockTimeout);
            Assert.Equal(AppearancePreference.System, initial.Appearance);
            Assert.Null(initial.SelectedGuildId);
            Assert.Equal(AppPreferences.DefaultWindowBounds, initial.WindowBounds);

            AppPreferences.SaveAppLock(enabled: true, AppLockTimeout.FifteenMinutes, path);
            AppPreferences.SaveAppearance(AppearancePreference.Dark, path);
            AppPreferences.SaveSelectedGuild("12345", path);
            AppPreferences.SaveWindowBounds(new WindowBounds(1400, 900, IsMaximized: true), path);

            var saved = AppPreferences.Load(path);
            Assert.True(saved.AppLock);
            Assert.Equal(AppLockTimeout.FifteenMinutes, saved.AppLockTimeout);
            Assert.Equal(AppearancePreference.Dark, saved.Appearance);
            Assert.Equal("12345", saved.SelectedGuildId);
            Assert.Equal(new WindowBounds(1400, 900, IsMaximized: true), saved.WindowBounds);

            // Legacy preferences JSON without Appearance/SelectedGuildId/WindowBounds defaults cleanly.
            File.WriteAllText(path, """{"appLock":true,"appLockTimeout":"OneMinute"}""");
            var legacy = AppPreferences.Load(path);
            Assert.True(legacy.AppLock);
            Assert.Equal(AppLockTimeout.OneMinute, legacy.AppLockTimeout);
            Assert.Equal(AppearancePreference.System, legacy.Appearance);
            Assert.Null(legacy.SelectedGuildId);
            Assert.Equal(AppPreferences.DefaultWindowBounds, legacy.WindowBounds);

            // Out-of-range numeric enum and whitespace guild ID fall back to defaults.
            File.WriteAllText(path, """{"appLock":false,"appLockTimeout":99,"appearance":99,"selectedGuildId":"   "}""");
            var invalidEnums = AppPreferences.Load(path);
            Assert.Equal(AppLockTimeout.Immediately, invalidEnums.AppLockTimeout);
            Assert.Equal(AppearancePreference.System, invalidEnums.Appearance);
            Assert.Null(invalidEnums.SelectedGuildId);

            // Out-of-range window dimensions fall back to DefaultWindowBounds while preserving IsMaximized.
            AppPreferences.SaveWindowBounds(new WindowBounds(200, 900, IsMaximized: true), path);
            Assert.Equal(AppPreferences.DefaultWindowBounds with { IsMaximized = true }, AppPreferences.Load(path).WindowBounds);

            AppPreferences.SaveWindowBounds(new WindowBounds(1000, 200, IsMaximized: false), path);
            Assert.Equal(AppPreferences.DefaultWindowBounds, AppPreferences.Load(path).WindowBounds);

            AppPreferences.SaveWindowBounds(new WindowBounds(AppPreferences.MaxWindowSize + 1, 900, IsMaximized: false), path);
            Assert.Equal(AppPreferences.DefaultWindowBounds, AppPreferences.Load(path).WindowBounds);

            AppPreferences.SaveWindowBounds(new WindowBounds(1000, AppPreferences.MaxWindowSize + 1, IsMaximized: false), path);
            Assert.Equal(AppPreferences.DefaultWindowBounds, AppPreferences.Load(path).WindowBounds);

            File.WriteAllText(path, "null");
            Assert.Equal(
                new UserPreferences(false, AppLockTimeout.Immediately, AppearancePreference.System, null, AppPreferences.DefaultWindowBounds),
                AppPreferences.Load(path));

            File.WriteAllText(path, "{bad json");
            Assert.Equal(
                new UserPreferences(false, AppLockTimeout.Immediately, AppearancePreference.System, null, AppPreferences.DefaultWindowBounds),
                AppPreferences.Load(path));

            AppPreferences.Save(
                new UserPreferences(false, AppLockTimeout.OneHour, AppearancePreference.Light, "   ", new WindowBounds(900, 700, IsMaximized: false)),
                path);
            var trimmed = AppPreferences.Load(path);
            Assert.Null(trimmed.SelectedGuildId);
            Assert.Equal(AppLockTimeout.OneHour, trimmed.AppLockTimeout);
            Assert.Equal(new WindowBounds(900, 700, IsMaximized: false), trimmed.WindowBounds);

            Assert.False(string.IsNullOrWhiteSpace(AppPreferences.DefaultPath));
            var current = AppPreferences.Load();
            Assert.Equal(current.AppLock, AppPreferences.IsAppLockEnabled);
            Assert.Equal(current.AppLockTimeout, AppPreferences.AppLockTimeout);
            Assert.Equal(current.Appearance, AppPreferences.Appearance);
            Assert.Equal(current.SelectedGuildId, AppPreferences.SelectedGuildId);
            Assert.Equal(current.WindowBounds, AppPreferences.WindowBounds);
        }
        finally
        {
            if (Directory.Exists(root))
            {
                Directory.Delete(root, recursive: true);
            }
        }
    }
}
