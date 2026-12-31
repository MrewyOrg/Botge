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

internal sealed record GuildList(
    [property: JsonPropertyName("guilds")] IReadOnlyList<SharedGuild> Guilds);

internal sealed record TicketBody(string Ticket);

internal sealed record BorderBody(string Color);
