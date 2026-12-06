using System.Runtime.InteropServices;
using Windows.Security.Credentials;

namespace Botge.Services;

/// <summary>Stores Discord tokens in Credential Locker for the signed-in Windows user.</summary>
public sealed class PasswordVaultStore : ISecretStore
{
    private const string Resource = "Botge";

    /// <inheritdoc />
    public byte[]? Read(string key)
    {
        try
        {
            var credential = new PasswordVault().Retrieve(Resource, key);
            credential.RetrievePassword();
            return Convert.FromBase64String(credential.Password);
        }
        catch (Exception exception) when (IsMissing(exception))
        {
            return null;
        }
    }

    /// <inheritdoc />
    public void Write(string key, byte[] value)
    {
        var vault = new PasswordVault();
        Delete(vault, key);
        vault.Add(new PasswordCredential(Resource, key, Convert.ToBase64String(value)));
    }

    /// <inheritdoc />
    public void Delete(string key) => Delete(new PasswordVault(), key);

    private static void Delete(PasswordVault vault, string key)
    {
        try
        {
            vault.Remove(vault.Retrieve(Resource, key));
        }
        catch (Exception exception) when (IsMissing(exception))
        {
            // Nothing was stored.
        }
    }

    // PasswordVault reports a missing credential as a failure HRESULT, not a dedicated exception type.
    private static bool IsMissing(Exception exception) =>
        exception is COMException or ArgumentException
        || exception.HResult is unchecked((int)0x80070002) or unchecked((int)0x80070490);
}
