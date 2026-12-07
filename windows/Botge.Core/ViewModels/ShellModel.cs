namespace Botge.ViewModels;

/// <summary>Signed-in shell state: section, servers, and sign-out.</summary>
public sealed class ShellModel : ObservableModel
{
    private const string GuildsCacheKey = "guilds";

    private readonly BotgeApi _api;
    private readonly SnapshotCache? _cache;
    private IReadOnlyList<SharedGuild> _guilds = [];
    private string? _guildId;
    private string? _error;

    /// <summary>Creates a shell for a signed-in API client.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="cache">Optional snapshot cache for startup hydration.</param>
    public ShellModel(BotgeApi api, SnapshotCache? cache = null)
    {
        _api = api;
        _cache = cache;
    }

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
    public IReadOnlyList<SharedGuild> Guilds => _guilds;

    /// <summary>The selected server ID.</summary>
    public string? GuildId => _guildId;

    /// <summary>The selected server.</summary>
    public SharedGuild? Guild
    {
        get
        {
            for (var index = 0; index < _guilds.Count; index++)
            {
                if (_guilds[index].Id == _guildId)
                {
                    return _guilds[index];
                }
            }

            return null;
        }
    }

    /// <summary>The last load error, when the server list failed.</summary>
    public string? Error => _error;

    /// <summary>Hydrates servers from the local snapshot cache when nothing is loaded yet.</summary>
    /// <param name="preferredGuildId">Optional saved guild ID to restore when still present.</param>
    /// <returns><see langword="true"/> when cached guilds were applied.</returns>
    public bool LoadCached(string? preferredGuildId = null)
    {
        if (_guilds.Count > 0 || _cache?.Read<IReadOnlyList<SharedGuild>>(GuildsCacheKey) is not { Count: > 0 } cached)
        {
            return false;
        }

        _guilds = cached;
        var preferred = preferredGuildId is not null && cached.Any(guild => guild.Id == preferredGuildId)
            ? preferredGuildId
            : null;
        if (preferred is not null)
        {
            _guildId = preferred;
        }
        else if (_guildId is null || _guilds.All(guild => guild.Id != _guildId))
        {
            _guildId = _guilds[0].Id;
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
            _guilds = await _api.GuildsAsync(cancellationToken).ConfigureAwait(false);
            if (_guildId is null || _guilds.All(guild => guild.Id != _guildId))
            {
                _guildId = _guilds.Count == 0 ? null : _guilds[0].Id;
            }

            _error = null;
            _cache?.Write(GuildsCacheKey, _guilds);
        }
        catch (ApiException exception)
        {
            _error = string.IsNullOrEmpty(exception.Detail) ? exception.Failure.ToString() : exception.Detail;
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
        if (_guildId == guildId)
        {
            return;
        }

        _guildId = guildId;
        Notify(nameof(GuildId));
        Notify(nameof(Guild));
    }

    /// <summary>Clears loaded servers and the active selection on sign-out.</summary>
    public void Clear()
    {
        _guilds = [];
        _guildId = null;
        _error = null;
        Notify(nameof(Guilds));
        Notify(nameof(GuildId));
        Notify(nameof(Guild));
        Notify(nameof(Error));
    }
}
