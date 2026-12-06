using System.Runtime.InteropServices;
using Windows.Security.Cryptography;
using Windows.Security.Cryptography.DataProtection;

namespace Botge.Services;

/// <summary>Stores encrypted Discord tokens under <c>%LOCALAPPDATA%\Botge\secrets</c> using Windows DPAPI.</summary>
public sealed class DpapiSecretStore : ISecretStore
{
    private const string Descriptor = "LOCAL=user";
    private readonly string _directory;

    /// <summary>Creates a secret store backed by <paramref name="directory"/>.</summary>
    /// <param name="directory">Optional folder path. Defaults to <c>%LOCALAPPDATA%\Botge\secrets</c>.</param>
    public DpapiSecretStore(string? directory = null) =>
        _directory = directory ?? Path.Combine(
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

            return Task.Run(async () =>
            {
                var provider = new DataProtectionProvider();
                var buffer = await provider.UnprotectAsync(
                    CryptographicBuffer.CreateFromByteArray(protectedBytes));
                CryptographicBuffer.CopyToByteArray(buffer, out var clearBytes);
                return clearBytes;
            }).GetAwaiter().GetResult();
        }
        catch (Exception exception) when (exception is IOException or UnauthorizedAccessException or COMException)
        {
            return null;
        }
    }

    /// <inheritdoc />
    public void Write(string key, byte[] value)
    {
        var path = FilePath(key) ?? throw new ArgumentException("Secret key is invalid.", nameof(key));
        var protectedBytes = Task.Run(async () =>
        {
            var provider = new DataProtectionProvider(Descriptor);
            var buffer = await provider.ProtectAsync(
                CryptographicBuffer.CreateFromByteArray(value));
            CryptographicBuffer.CopyToByteArray(buffer, out var cipherBytes);
            return cipherBytes;
        }).GetAwaiter().GetResult();

        Directory.CreateDirectory(_directory);
        var temp = $"{path}.{Guid.NewGuid():N}.tmp";
        try
        {
            File.WriteAllBytes(temp, protectedBytes);
            File.Move(temp, path, overwrite: true);
        }
        finally
        {
            if (File.Exists(temp))
            {
                File.Delete(temp);
            }
        }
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
            if (File.Exists(path))
            {
                File.Delete(path);
            }
        }
        catch (Exception exception) when (exception is IOException or UnauthorizedAccessException)
        {
            // Ignore cleanup errors when the secret file is absent or locked.
        }
    }

    private string? FilePath(string key)
    {
        if (key.Length == 0
            || key.Contains("..", StringComparison.Ordinal)
            || !key.All(static c => char.IsAsciiLetterOrDigit(c) || c is '-' or '_' or '.'))
        {
            return null;
        }

        return Path.Combine(_directory, $"{key}.dpapi");
    }
}
