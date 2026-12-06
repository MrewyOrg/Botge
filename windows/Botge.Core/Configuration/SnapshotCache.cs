using System.Text.Json;

namespace Botge.Configuration;

/// <summary>Keeps the last loaded guild and catalog snapshots on disk for instant startup.</summary>
public sealed class SnapshotCache
{
    private readonly string _directory;

    /// <summary>Default snapshot cache folder under local application data.</summary>
    public static string DefaultDirectory => Path.Combine(
        Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData),
        "Botge",
        "cache",
        "snapshots");

    /// <summary>Creates a snapshot cache stored in <paramref name="directory"/>.</summary>
    /// <param name="directory">Optional target folder. Defaults to <see cref="DefaultDirectory"/>.</param>
    public SnapshotCache(string? directory = null) =>
        _directory = directory ?? DefaultDirectory;

    /// <summary>Reads a cached JSON snapshot for <paramref name="key"/>, or returns <see langword="default"/>.</summary>
    /// <typeparam name="T">The snapshot value type.</typeparam>
    /// <param name="key">Alphanumeric-and-dash snapshot key.</param>
    /// <returns>The decoded value, or <see langword="default"/> when missing or unreadable.</returns>
    public T? Read<T>(string key)
    {
        if (FilePath(key) is not { } path)
        {
            return default;
        }

        try
        {
            return File.Exists(path)
                ? JsonSerializer.Deserialize<T>(File.ReadAllText(path), BotgeJson.Options)
                : default;
        }
        catch (Exception exception) when (IsIoOrUnauthorized(exception) || exception is JsonException)
        {
            return default;
        }
    }

    /// <summary>Writes a JSON snapshot atomically for <paramref name="key"/>.</summary>
    /// <typeparam name="T">The snapshot value type.</typeparam>
    /// <param name="key">Alphanumeric-and-dash snapshot key.</param>
    /// <param name="value">The value to store.</param>
    public void Write<T>(string key, T value)
    {
        if (FilePath(key) is not { } path)
        {
            return;
        }

        var json = JsonSerializer.Serialize(value, BotgeJson.Options);
        var temp = $"{path}.{Guid.NewGuid():N}.tmp";
        try
        {
            Directory.CreateDirectory(_directory);
            File.WriteAllText(temp, json);
            File.Move(temp, path, overwrite: true);
        }
        catch (Exception exception) when (IsIoOrUnauthorized(exception))
        {
            if (File.Exists(temp))
            {
                File.Delete(temp);
            }
        }
    }

    /// <summary>Deletes every cached snapshot, used on sign-out and cache clearing.</summary>
    public void Clear()
    {
        try
        {
            if (Directory.Exists(_directory))
            {
                Directory.Delete(_directory, recursive: true);
            }
        }
        catch (Exception exception) when (IsIoOrUnauthorized(exception))
        {
            // Ignore cache cleanup errors.
        }
    }

    private static bool IsIoOrUnauthorized(Exception exception) =>
        exception is IOException or UnauthorizedAccessException;

    private string? FilePath(string key) =>
        key.Length > 0 && key.All(static character => char.IsAsciiLetterOrDigit(character) || character == '-')
            ? Path.Combine(_directory, $"{key}.json")
            : null;
}
