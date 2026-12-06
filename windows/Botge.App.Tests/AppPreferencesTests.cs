using Xunit;

namespace Botge.App.Tests;

public sealed class AppPreferencesTests
{
    [Fact]
    public void DefaultsWhenMissingCorruptOrInvalidAndRoundTripsHelpers()
    {
        var root = Path.Combine(Path.GetTempPath(), $"botge-prefs-{Guid.NewGuid():N}");
        var path = Path.Combine(root, "preferences.json");
        try
        {
            var initial = AppPreferences.Load(path);
            Assert.False(initial.AppLock);
            Assert.Equal(AppLockTimeout.Immediately, initial.AppLockTimeout);
            Assert.Equal(AppearancePreference.System, initial.Appearance);
            Assert.Null(initial.SelectedGuildId);

            AppPreferences.SaveAppLock(enabled: true, AppLockTimeout.FifteenMinutes, path);
            AppPreferences.SaveAppearance(AppearancePreference.Dark, path);
            AppPreferences.SaveSelectedGuild("12345", path);

            var saved = AppPreferences.Load(path);
            Assert.True(saved.AppLock);
            Assert.Equal(AppLockTimeout.FifteenMinutes, saved.AppLockTimeout);
            Assert.Equal(AppearancePreference.Dark, saved.Appearance);
            Assert.Equal("12345", saved.SelectedGuildId);

            // Legacy preferences JSON without Appearance/SelectedGuildId defaults cleanly.
            File.WriteAllText(path, """{"appLock":true,"appLockTimeout":"OneMinute"}""");
            var legacy = AppPreferences.Load(path);
            Assert.True(legacy.AppLock);
            Assert.Equal(AppLockTimeout.OneMinute, legacy.AppLockTimeout);
            Assert.Equal(AppearancePreference.System, legacy.Appearance);
            Assert.Null(legacy.SelectedGuildId);

            // Out-of-range numeric enum and whitespace guild ID fall back to defaults.
            File.WriteAllText(path, """{"appLock":false,"appLockTimeout":99,"appearance":99,"selectedGuildId":"   "}""");
            var invalidEnums = AppPreferences.Load(path);
            Assert.Equal(AppLockTimeout.Immediately, invalidEnums.AppLockTimeout);
            Assert.Equal(AppearancePreference.System, invalidEnums.Appearance);
            Assert.Null(invalidEnums.SelectedGuildId);

            File.WriteAllText(path, "null");
            Assert.Equal(new UserPreferences(false, AppLockTimeout.Immediately, AppearancePreference.System, null), AppPreferences.Load(path));

            File.WriteAllText(path, "{bad json");
            Assert.Equal(new UserPreferences(false, AppLockTimeout.Immediately, AppearancePreference.System, null), AppPreferences.Load(path));

            Assert.False(string.IsNullOrWhiteSpace(AppPreferences.DefaultPath));
            _ = AppPreferences.IsAppLockEnabled;
            _ = AppPreferences.AppLockTimeout;
            _ = AppPreferences.Appearance;
            _ = AppPreferences.SelectedGuildId;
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
