namespace Botge.ViewModels;

/// <summary>Signed-in shell state: section, servers, and sign-out.</summary>
/// <param name="api">The app API.</param>
/// <param name="cache">Optional snapshot cache for startup hydration.</param>
public sealed class ShellModel(BotgeApi api, SnapshotCache? cache = null) : ObservableModel
{
    private const string GuildsCacheKey = "guilds";

    /// <summary>The selected section.</summary>
    public AppSection Section
    {
        get;
        set
        {
            if (field == value)
            {
                return;
            }

            field = value;
            Notify();
        }
    } = AppSection.Emotes;

    /// <summary>Servers the user shares with Botge.</summary>
    public IReadOnlyList<SharedGuild> Guilds { get; private set; } = [];

    /// <summary>The selected server ID.</summary>
    public string? GuildId { get; private set; }

    /// <summary>The selected server.</summary>
    public SharedGuild? Guild
    {
        get
        {
            for (var index = 0; index < Guilds.Count; index++)
            {
                if (Guilds[index].Id == GuildId)
                {
                    return Guilds[index];
                }
            }

            return null;
        }
    }

    /// <summary>The last load error, when the server list failed.</summary>
    public string? Error { get; private set; }

    /// <summary>Hydrates servers from the local snapshot cache when nothing is loaded yet.</summary>
    /// <param name="preferredGuildId">Optional saved guild ID to restore when still present.</param>
    /// <returns><see langword="true"/> when cached guilds were applied.</returns>
    public bool LoadCached(string? preferredGuildId = null)
    {
        if (Guilds.Count > 0 || cache?.Read<IReadOnlyList<SharedGuild>>(GuildsCacheKey) is not { Count: > 0 } cached)
        {
            return false;
        }

        Guilds = cached;
        var preferred = preferredGuildId is not null && cached.Any(guild => guild.Id == preferredGuildId)
            ? preferredGuildId
            : null;
        if (preferred is not null)
        {
            GuildId = preferred;
        }
        else if (GuildId is null || Guilds.All(guild => guild.Id != GuildId))
        {
            GuildId = Guilds[0].Id;
        }

        Notify(nameof(Guilds));
        Notify(nameof(GuildId));
        Notify(nameof(Guild));
        return true;
    }

    /// <summary>Loads servers and selects the first one.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the list is stored.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        try
        {
            Guilds = await api.GuildsAsync(cancellationToken).ConfigureAwait(false);
            if (GuildId is null || Guilds.All(guild => guild.Id != GuildId))
            {
                GuildId = Guilds.Count == 0 ? null : Guilds[0].Id;
            }

            Error = null;
            cache?.Write(GuildsCacheKey, Guilds);
        }
        catch (ApiException exception)
        {
            Error = string.IsNullOrEmpty(exception.Detail) ? exception.Failure.ToString() : exception.Detail;
        }

        Notify(nameof(Guilds));
        Notify(nameof(GuildId));
        Notify(nameof(Guild));
        Notify(nameof(Error));
    }

    /// <summary>Selects a server.</summary>
    /// <param name="guildId">The Discord server ID.</param>
    public void SelectGuild(string guildId)
    {
        if (GuildId == guildId)
        {
            return;
        }

        GuildId = guildId;
        Notify(nameof(GuildId));
        Notify(nameof(Guild));
    }

    /// <summary>Clears loaded servers and the active selection on sign-out.</summary>
    public void Clear()
    {
        Guilds = [];
        GuildId = null;
        Error = null;
        Notify(nameof(Guilds));
        Notify(nameof(GuildId));
        Notify(nameof(Guild));
        Notify(nameof(Error));
    }
}
