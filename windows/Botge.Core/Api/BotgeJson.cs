using System.Buffers;
using System.Text.Json;
using System.Text.Json.Serialization;

namespace Botge.Api;

/// <summary>JSON options used by the app API.</summary>
public static class BotgeJson
{
    /// <summary>Camel-case JSON that omits nulls.</summary>
    public static JsonSerializerOptions Options { get; } = CreateOptions();

    private static JsonSerializerOptions CreateOptions()
    {
        var options = new JsonSerializerOptions(JsonSerializerDefaults.Web)
        {
            DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull,
            Converters = { new JsonStringEnumConverter(JsonNamingPolicy.CamelCase) },
        };
        options.MakeReadOnly(populateMissingResolver: true);
        return options;
    }
}

internal static class CharSets
{
    public static readonly SearchValues<char> AsciiAlphanumeric =
        SearchValues.Create("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz");

    public static readonly SearchValues<char> HexDigits = SearchValues.Create("0123456789ABCDEFabcdef");
}

internal sealed record GuildList(
    [property: JsonPropertyName("guilds")] IReadOnlyList<SharedGuild> Guilds);

internal sealed record GuildBody([property: JsonPropertyName("guildId")] string GuildId);

internal sealed record EmoteBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    [property: JsonPropertyName("emoteId")] string EmoteId);

internal sealed record BatchBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    [property: JsonPropertyName("action")] EmoteAction Action,
    [property: JsonPropertyName("emoteIds")] IReadOnlyList<string> EmoteIds);

internal sealed record MessageBody(string Message);

internal sealed record ErrorBody(string? Code, string? Message);

internal sealed record TicketBody(string Ticket);

internal sealed record JoinBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    [property: JsonPropertyName("instanceId")] string InstanceId);

internal sealed record BorderBody(string Color);

internal sealed record BorderSaveBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    string Color);

internal sealed record VoiceBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    VoiceSettings Voice);

internal sealed record EmotePolicyBody(
    [property: JsonPropertyName("guildId")] string GuildId,
    EmotePolicy Emotes);
