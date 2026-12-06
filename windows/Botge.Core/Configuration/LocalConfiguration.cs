using System.Text.Json;

namespace Botge.Configuration;

/// <summary>Reads <c>botge.local.json</c> from the app directory.</summary>
public static class LocalConfiguration
{
    /// <summary>The file name operators copy from <c>botge.local.example.json</c>.</summary>
    public const string FileName = "botge.local.json";

    /// <summary>Loads and validates the local file.</summary>
    /// <param name="directory">The directory that contains the file, usually the app folder.</param>
    /// <param name="allowsLocalHttp">Whether a debug build may use plain HTTP on a local host.</param>
    /// <returns>The deployment this build talks to.</returns>
    /// <exception cref="ConfigurationException">The file is missing or a value is invalid.</exception>
    public static AppConfiguration Load(string directory, bool allowsLocalHttp)
    {
        var path = Path.Combine(directory, FileName);
        if (!File.Exists(path))
        {
            throw new ConfigurationException(ConfigurationFailure.MissingApiBaseUrl);
        }

        try
        {
            using var document = JsonDocument.Parse(File.ReadAllText(path));
            var root = document.RootElement;
            if (root.ValueKind != JsonValueKind.Object)
            {
                throw new ConfigurationException(ConfigurationFailure.InvalidApiBaseUrl);
            }

            var url = Text(root, "apiBaseUrl");
            var applicationId = Text(root, "discordApplicationId");
            string? port = null;
            if (root.TryGetProperty("redirectPort", out var portValue) && portValue.ValueKind is not JsonValueKind.Null)
            {
                port = portValue.ValueKind == JsonValueKind.String ? portValue.GetString() : portValue.ToString();
            }

            return AppConfiguration.Parse(url, applicationId, allowsLocalHttp, port);
        }
        catch (Exception exception) when (exception is JsonException or IOException or UnauthorizedAccessException)
        {
            throw new ConfigurationException(ConfigurationFailure.InvalidApiBaseUrl);
        }
    }

    private static string? Text(JsonElement root, string name) =>
        root.TryGetProperty(name, out var value) && value.ValueKind == JsonValueKind.String ? value.GetString() : null;
}
