namespace Botge.Api;

/// <summary>The change that created one catalog revision.</summary>
/// <param name="Type">An addition, removal, settings save, baseline, or restore.</param>
/// <param name="Revision">The source revision of a restore.</param>
/// <param name="Name">The emote name saved with an addition or removal.</param>
public sealed record CatalogEdit(string Type, ulong? Revision, string? Name);

/// <summary>One retained catalog revision.</summary>
/// <param name="Revision">The revision number within the server.</param>
/// <param name="RecordedAt">Unix seconds when it was recorded.</param>
/// <param name="ActorId">The Discord account ID, when a person made the change.</param>
/// <param name="Edit">What changed.</param>
public sealed record CatalogRevisionEntry(
    ulong Revision,
    [property: System.Text.Json.Serialization.JsonPropertyName("recordedAt")] ulong RecordedAt,
    [property: System.Text.Json.Serialization.JsonPropertyName("actorId")] string? ActorId,
    CatalogEdit Edit);

/// <summary>The current revision and the retained history, newest first.</summary>
/// <param name="CurrentRevision">The revision a restore must still see.</param>
/// <param name="Revisions">Revisions inside the retention window.</param>
public sealed record CatalogHistory(
    [property: System.Text.Json.Serialization.JsonPropertyName("currentRevision")] ulong CurrentRevision,
    IReadOnlyList<CatalogRevisionEntry> Revisions);

/// <summary>What restoring one revision would change.</summary>
public sealed record CatalogPreview
{
    /// <summary>The revision that must still be current when the restore is confirmed.</summary>
    [property: System.Text.Json.Serialization.JsonPropertyName("currentRevision")]
    public required ulong CurrentRevision { get; init; }

    /// <summary>The revision selected for restoration.</summary>
    [property: System.Text.Json.Serialization.JsonPropertyName("targetRevision")]
    public required ulong TargetRevision { get; init; }

    /// <summary>Names of emotes to add.</summary>
    public IReadOnlyList<string> Added { get; init; } = [];

    /// <summary>Names of emotes to remove.</summary>
    public IReadOnlyList<string> Removed { get; init; } = [];

    /// <summary>Names of emotes whose details would change.</summary>
    public IReadOnlyList<string> Updated { get; init; } = [];

    /// <summary>Whether the catalog order would change.</summary>
    [property: System.Text.Json.Serialization.JsonPropertyName("orderChanged")]
    public bool OrderChanged { get; init; }

    /// <summary>The policy saved now.</summary>
    [property: System.Text.Json.Serialization.JsonPropertyName("currentSettings")]
    public required EmotePolicy CurrentSettings { get; init; }

    /// <summary>The policy the restore would write.</summary>
    [property: System.Text.Json.Serialization.JsonPropertyName("restoredSettings")]
    public required EmotePolicy RestoredSettings { get; init; }

    /// <summary>Whether confirming this preview would change the catalog.</summary>
    public bool HasChanges =>
        Added.Count > 0
        || Removed.Count > 0
        || Updated.Count > 0
        || OrderChanged
        || CurrentSettings.SevenTvSet != RestoredSettings.SevenTvSet
        || CurrentSettings.AllowsEveryone != RestoredSettings.AllowsEveryone
        || !CurrentSettings.AllowedRoleIds.SequenceEqual(RestoredSettings.AllowedRoleIds);
}

/// <summary>The revision number after a restore.</summary>
/// <param name="CurrentRevision">The new current revision.</param>
internal sealed record RestoredRevision(
    [property: System.Text.Json.Serialization.JsonPropertyName("currentRevision")] ulong CurrentRevision);

internal sealed record RevisionBody(
    [property: System.Text.Json.Serialization.JsonPropertyName("guildId")] string GuildId,
    ulong Revision);

internal sealed record ConfirmRestoreBody(
    [property: System.Text.Json.Serialization.JsonPropertyName("guildId")] string GuildId,
    ulong Revision,
    [property: System.Text.Json.Serialization.JsonPropertyName("expectedRevision")] ulong ExpectedRevision);
