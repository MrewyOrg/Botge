using System.Text.Json;
using System.Text.Json.Serialization;

namespace Botge.Api;

/// <summary>Saved voice settings.</summary>
public sealed record VoiceSettings
{
    /// <summary>Most UTF-8 bytes the status text may use.</summary>
    public const int MaxStatusBytes = 128;

    /// <summary>The voice channel Botge stays in, or <see langword="null"/> to stay disconnected.</summary>
    [JsonPropertyName("channelId")]
    public string? ChannelId { get; init; }

    /// <summary>Whether Botge sets the status text.</summary>
    [JsonPropertyName("statusEnabled")]
    public bool IsStatusEnabled { get; init; }

    /// <summary>The status text, kept while the status is off.</summary>
    [JsonPropertyName("statusEmoji")]
    public string? Status { get; init; }

    /// <summary>The settings with blank status text removed.</summary>
    /// <returns>The normalized settings.</returns>
    public VoiceSettings Normalized()
    {
        var text = Status?.Trim() ?? "";
        var channel = ChannelId?.Trim() ?? "";
        return this with
        {
            ChannelId = channel.Length == 0 ? null : channel,
            Status = text.Length == 0 ? null : text,
        };
    }

    /// <summary>Whether the status text is short enough and has no control characters.</summary>
    public bool IsStatusValid
    {
        get
        {
            var text = Normalized().Status;
            return text is null
                || (EncodingUtf8Length(text) <= MaxStatusBytes && text.All(static character => !char.IsControl(character)));
        }
    }

    private static int EncodingUtf8Length(string text) => System.Text.Encoding.UTF8.GetByteCount(text);
}

/// <summary>A voice channel Botge can join.</summary>
/// <param name="Id">The Discord channel ID.</param>
/// <param name="Name">The channel name.</param>
public sealed record VoiceChannel(string Id, string Name);

/// <summary>Saved voice settings and the channels Botge can join.</summary>
public sealed record VoiceOptions
{
    /// <summary>The saved preference.</summary>
    [JsonPropertyName("voice")]
    public required VoiceSettings Settings { get; init; }

    /// <summary>Channels Botge can join.</summary>
    public required IReadOnlyList<VoiceChannel> Channels { get; init; }

    /// <summary>The picker entries, including a saved channel the server no longer lists.</summary>
    public IReadOnlyList<VoiceChannel> Choices =>
        Settings.ChannelId is { } saved && Channels.All(channel => channel.Id != saved)
            ? [.. Channels, new VoiceChannel(saved, "Unavailable Channel")]
            : Channels;
}

/// <summary>Who may manage individual 7TV additions, and which set feeds the catalog.</summary>
public sealed record EmotePolicy
{
    /// <summary>Most roles the policy may allow.</summary>
    public const int MaxRoles = 25;

    /// <summary>The 7TV emote set ID.</summary>
    [JsonPropertyName("sevenTvSet")]
    public string? SevenTvSet { get; init; }

    /// <summary>Whether every member may manage emotes.</summary>
    [JsonPropertyName("allowEveryone")]
    public bool AllowsEveryone { get; init; }

    /// <summary>Roles whose members may manage emotes.</summary>
    [JsonPropertyName("allowedRoles")]
    public IReadOnlyList<string> AllowedRoleIds { get; init; } = [];

    /// <summary>The policy with a blank set ID removed.</summary>
    /// <returns>The normalized policy.</returns>
    public EmotePolicy Normalized()
    {
        var set = SevenTvSet?.Trim() ?? "";
        return this with { SevenTvSet = set.Length == 0 ? null : set };
    }

    /// <summary>Whether the set is empty or a valid 7TV ID, and the role list is within the limit.</summary>
    public bool IsValid =>
        (Normalized().SevenTvSet is not { } set || SevenTvId.IsValid(set))
        && AllowedRoleIds.Count <= MaxRoles;
}

/// <summary>A server role that can be allowed to manage emotes.</summary>
/// <param name="Id">The Discord role ID.</param>
/// <param name="Name">The role name.</param>
public sealed record GuildRole(string Id, string Name);

/// <summary>A saved emote policy and the roles the picker can offer.</summary>
[JsonConverter(typeof(EmotePolicyOptionsConverter))]
public sealed class EmotePolicyOptions
{
    /// <summary>Creates policy options.</summary>
    /// <param name="policy">The saved policy.</param>
    /// <param name="roles">The server's roles.</param>
    public EmotePolicyOptions(EmotePolicy policy, IReadOnlyList<GuildRole> roles)
    {
        Policy = policy;
        Roles = roles;
    }

    /// <summary>The saved policy.</summary>
    public EmotePolicy Policy { get; }

    /// <summary>Roles the administrator can allow.</summary>
    public IReadOnlyList<GuildRole> Roles { get; }

    /// <summary>The picker entries, including saved roles the server no longer lists.</summary>
    public IReadOnlyList<GuildRole> Choices
    {
        get
        {
            var known = Roles.Select(static role => role.Id).ToHashSet(StringComparer.Ordinal);
            var missing = Policy.AllowedRoleIds
                .Where(id => !known.Contains(id))
                .Select(id => new GuildRole(id, "Unavailable Role"));
            return [.. Roles, .. missing];
        }
    }
}

/// <summary>Reads a flattened emote-policy response.</summary>
public sealed class EmotePolicyOptionsConverter : JsonConverter<EmotePolicyOptions>
{
    /// <inheritdoc />
    public override EmotePolicyOptions Read(ref Utf8JsonReader reader, Type typeToConvert, JsonSerializerOptions options)
    {
        using var document = JsonDocument.ParseValue(ref reader);
        var policy = document.RootElement.Deserialize<EmotePolicy>(options) ?? throw new JsonException();
        var roles = document.RootElement.TryGetProperty("roles", out var roleElement)
            ? roleElement.Deserialize<IReadOnlyList<GuildRole>>(options) ?? []
            : [];
        return new EmotePolicyOptions(policy, roles);
    }

    /// <inheritdoc />
    public override void Write(Utf8JsonWriter writer, EmotePolicyOptions value, JsonSerializerOptions options) =>
        throw new NotSupportedException();
}

/// <summary>A personal emote border color stored as six hexadecimal digits.</summary>
public sealed class BorderColor
{
    private BorderColor(int rgb) => Rgb = rgb;

    /// <summary>Plain white, the border offered before the user picks one.</summary>
    public static BorderColor White { get; } = new(0xFFFFFF);

    /// <summary>The 24-bit RGB value.</summary>
    public int Rgb { get; }

    /// <summary>Six uppercase hexadecimal digits.</summary>
    public string Hex => Rgb.ToString("X6", System.Globalization.CultureInfo.InvariantCulture);

    /// <summary>Parses six hexadecimal digits, with or without a leading #.</summary>
    /// <param name="hex">The color text.</param>
    /// <returns>The color, or <see langword="null"/> when the text is not six hex digits.</returns>
    public static BorderColor? Parse(string hex)
    {
        var text = hex.StartsWith('#', StringComparison.Ordinal) ? hex[1..] : hex;
        if (text.Length != 6 || text.AsSpan().ContainsAnyExcept(CharSets.HexDigits))
        {
            return null;
        }

        return new BorderColor(Convert.ToInt32(text, 16));
    }
}
