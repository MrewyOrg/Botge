using System.ComponentModel;
using System.Runtime.CompilerServices;

namespace Botge.ViewModels;

/// <summary>A model the window re-reads after each change.</summary>
public abstract class ObservableModel : INotifyPropertyChanged
{
    /// <summary>Raised after a property changes.</summary>
    public event PropertyChangedEventHandler? PropertyChanged;

    /// <summary>Raises <see cref="PropertyChanged"/>.</summary>
    /// <param name="name">The property name.</param>
    protected void Notify([CallerMemberName] string? name = null) =>
        PropertyChanged?.Invoke(this, new PropertyChangedEventArgs(name));
}

/// <summary>The window's top-level sections.</summary>
public enum AppSection
{
    /// <summary>The emote catalog.</summary>
    Emotes,

    /// <summary>Guess rooms.</summary>
    Guess,

    /// <summary>Server settings.</summary>
    Server,
}

/// <summary>Signed-in shell state: section, servers, and sign-out.</summary>
public sealed class ShellModel : ObservableModel
{
    private const string GuildsCacheKey = "guilds";

    private readonly BotgeApi _api;
    private readonly SnapshotCache? _cache;
    private AppSection _section = AppSection.Emotes;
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
        get => _section;
        set
        {
            if (_section == value)
            {
                return;
            }

            _section = value;
            Notify();
        }
    }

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

/// <summary>Emote catalog, selection, and 7TV discovery for one server.</summary>
public sealed class EmotesModel : ObservableModel
{
    private readonly BotgeApi _api;
    private readonly SevenTvDiscovery _discovery;
    private readonly string _guildId;
    private readonly SnapshotCache? _cache;
    private Catalog? _catalog;
    private readonly EmoteFilter _filter = new();
    private readonly HashSet<string> _selected = new(StringComparer.Ordinal);
    private IReadOnlyList<CatalogEmote> _trending = [];
    private DiscoveryMode _ranking = DiscoveryMode.Trending;
    private int _discoveryPage;
    private int _discoveryPageCount;
    private int _discoveryTicket;
    private string? _status;

    /// <summary>Creates an emote model.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="discovery">The 7TV client.</param>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="cache">Optional snapshot cache for startup hydration.</param>
    public EmotesModel(BotgeApi api, SevenTvDiscovery discovery, string guildId, SnapshotCache? cache = null)
    {
        _api = api;
        _discovery = discovery;
        _guildId = guildId;
        _cache = cache;
    }

    /// <summary>The loaded catalog.</summary>
    public Catalog? Catalog => _catalog;

    /// <summary>The search and filters.</summary>
    public EmoteFilter Filter => _filter;

    /// <summary>Emotes that pass the filter.</summary>
    public IReadOnlyList<CatalogEmote> Visible =>
        _catalog is null ? [] : _catalog.Emotes.Where(_filter.Matches).ToArray();

    /// <summary>Selected 7TV IDs, at most 12.</summary>
    public IReadOnlyList<string> Selected => _selected.ToArray();

    /// <summary>The latest discovery list resolved against the server catalog when loaded.</summary>
    public IReadOnlyList<CatalogEmote> Trending =>
        _catalog is null ? _trending : _catalog.Resolve(_trending);

    /// <summary>The 7TV ranking the discovery list is showing.</summary>
    public DiscoveryMode Discovery => _ranking;

    /// <summary>The last discovery page that was stored. Pages start at 1.</summary>
    public int DiscoveryPage => _discoveryPage;

    /// <summary>Whether 7TV has another discovery page after <see cref="DiscoveryPage"/>.</summary>
    public bool HasMoreDiscovery => _discoveryPage < _discoveryPageCount;

    /// <summary>The last confirmation or error.</summary>
    public string? Status => _status;

    /// <summary>Hydrates the catalog from the local snapshot cache when not yet loaded.</summary>
    /// <returns><see langword="true"/> when a cached catalog was applied.</returns>
    public bool LoadCached()
    {
        if (_catalog is not null || _cache?.Read<Catalog>($"catalog-{_guildId}") is not { } cached)
        {
            return false;
        }

        _catalog = cached;
        Notify(nameof(Catalog));
        Notify(nameof(Visible));
        Notify(nameof(Trending));
        return true;
    }

    /// <summary>Loads the catalog.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the catalog is stored.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        _catalog = await _api.CatalogAsync(_guildId, cancellationToken).ConfigureAwait(false);
        _cache?.Write($"catalog-{_guildId}", _catalog);
        Notify(nameof(Catalog));
        Notify(nameof(Visible));
        Notify(nameof(Trending));
    }

    /// <summary>Toggles selection of one emote, up to 12.</summary>
    /// <param name="emoteId">The 7TV emote ID.</param>
    /// <returns><see langword="true"/> when the selection changed.</returns>
    public bool Toggle(string emoteId)
    {
        if (_selected.Remove(emoteId))
        {
            Notify(nameof(Selected));
            return true;
        }

        if (_selected.Count >= BotgeApi.MaxBatch)
        {
            return false;
        }
        else
        {
            _selected.Add(emoteId);
        }

        Notify(nameof(Selected));
        return true;
    }

    /// <summary>Adds or removes the selection in one batch. Failed IDs stay selected.</summary>
    /// <param name="action">Add or remove.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the catalog is reloaded.</returns>
    public Task ApplySelectionAsync(EmoteAction action, CancellationToken cancellationToken = default) =>
        ApplyAsync(action, Selected, cancellationToken);

    /// <summary>Adds or removes the given emotes in one batch. Failed IDs stay selected.</summary>
    /// <param name="action">Add or remove.</param>
    /// <param name="emoteIds">Distinct 7TV emote IDs, at most 12.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the catalog is reloaded.</returns>
    public async Task ApplyAsync(
        EmoteAction action,
        IReadOnlyList<string> emoteIds,
        CancellationToken cancellationToken = default)
    {
        var results = await _api.ChangeEmotesAsync(_guildId, action, emoteIds, cancellationToken).ConfigureAwait(false);
        foreach (var result in results.Where(static result => result.Succeeded))
        {
            _selected.Remove(result.EmoteId);
        }

        _status = string.Join(" ", results.Select(static result => result.Message));
        try
        {
            await LoadAsync(cancellationToken).ConfigureAwait(false);
        }
        finally
        {
            Notify(nameof(Selected));
            Notify(nameof(Status));
        }
    }

    /// <summary>Loads one trending page from 7TV.</summary>
    /// <param name="page">The one-based page number.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the page is stored.</returns>
    public Task LoadTrendingAsync(int page, CancellationToken cancellationToken = default) =>
        LoadDiscoveryAsync(DiscoveryMode.Trending, page, cancellationToken);

    /// <summary>Loads one 7TV discovery page. Page 1 replaces the list. A later page appends.</summary>
    /// <param name="mode">Trending or top.</param>
    /// <param name="page">The one-based page number.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the page is stored.</returns>
    public async Task LoadDiscoveryAsync(
        DiscoveryMode mode,
        int page,
        CancellationToken cancellationToken = default)
    {
        var ticket = Interlocked.Increment(ref _discoveryTicket);
        var loaded = await _discovery.PageAsync(mode, page, _filter, cancellationToken).ConfigureAwait(false);
        if (ticket != _discoveryTicket)
        {
            return;
        }

        var replace = page == 1 || mode != _ranking;
        _ranking = mode;
        _discoveryPage = page;
        _discoveryPageCount = loaded.PageCount;
        _trending = replace ? loaded.Emotes : [.. _trending, .. loaded.Emotes];
        Notify(nameof(Discovery));
        Notify(nameof(DiscoveryPage));
        Notify(nameof(Trending));
        Notify(nameof(HasMoreDiscovery));
    }
}

/// <summary>A Guess room for one server.</summary>
public sealed class GuessModel : ObservableModel, IAsyncDisposable
{
    private readonly BotgeApi _api;
    private readonly ISocketConnector _sockets;
    private readonly string _guildId;
    private GameRoomCode? _room;
    private GameState? _state;
    private string _playerId = "";
    private string _draft = "";
    private bool _wrong;
    private string? _notice;
    private IMessageSocket? _socket;
    private CancellationTokenSource? _readCts;

    /// <summary>Creates a Guess model.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="sockets">Opens the room socket.</param>
    /// <param name="guildId">The Discord server ID.</param>
    public GuessModel(BotgeApi api, ISocketConnector sockets, string guildId)
    {
        _api = api;
        _sockets = sockets;
        _guildId = guildId;
    }

    /// <summary>Leaves the room and releases socket and read resources.</summary>
    /// <returns>A task that completes when cleanup finishes.</returns>
    public ValueTask DisposeAsync() => new(LeaveAsync());

    /// <summary>The Discord server this room belongs to.</summary>
    public string GuildId => _guildId;

    /// <summary>The joined room.</summary>
    public GameRoomCode? Room => _room;

    /// <summary>The latest room state.</summary>
    public GameState? State => _state;

    /// <summary>The signed-in player's Discord account ID.</summary>
    public string PlayerId => _playerId;

    /// <summary>The guess being typed.</summary>
    public string Draft
    {
        get => _draft;
        set
        {
            var next = _state?.LimitedGuess(value) ?? value;
            if (_draft == next)
            {
                return;
            }

            _draft = next;
            Notify();
        }
    }

    /// <summary>Whether the last guess was wrong.</summary>
    public bool WasWrong => _wrong;

    /// <summary>Why the room closed the connection, when it did.</summary>
    public string? Notice => _notice;

    /// <summary>Whether leaving would abandon a running match.</summary>
    public bool NeedsLeaveConfirmation => _state?.IsPlaying == true;

    /// <summary>Creates a room and joins it.</summary>
    /// <param name="cancellationToken">Cancels the join.</param>
    /// <returns>A task that completes when the socket is open.</returns>
    public Task CreateAsync(CancellationToken cancellationToken = default) =>
        JoinAsync(GameRoomCode.Random(), cancellationToken);

    /// <summary>Joins a room.</summary>
    /// <param name="room">The room code.</param>
    /// <param name="cancellationToken">Cancels the join.</param>
    /// <returns>A task that completes when the socket is open.</returns>
    public async Task JoinAsync(GameRoomCode room, CancellationToken cancellationToken = default)
    {
        await LeaveAsync().ConfigureAwait(false);
        var ticket = await _api.GameTicketAsync(_guildId, room.InstanceId, cancellationToken).ConfigureAwait(false);
        var socket = _sockets.Connect(_api.SocketUrl("game/ws"));
        try
        {
            await socket.SendAsync(
                System.Text.Json.JsonSerializer.Serialize(new { type = "join", ticket = ticket.Ticket }),
                cancellationToken).ConfigureAwait(false);
        }
        catch
        {
            await socket.DisposeAsync().ConfigureAwait(false);
            throw;
        }

        _readCts = new CancellationTokenSource();
        _socket = socket;
        _room = room;
        _playerId = ticket.UserId;
        _notice = null;
        _wrong = false;
        _draft = "";
        Notify(nameof(Room));
        Notify(nameof(PlayerId));
        Notify(nameof(Notice));
        Notify(nameof(WasWrong));
        Notify(nameof(Draft));
        _ = ReadAsync(socket, _readCts.Token);
    }

    /// <summary>Asks the room to start a match.</summary>
    /// <param name="cancellationToken">Cancels the send.</param>
    /// <returns>A task that completes when the command is sent.</returns>
    public async Task StartAsync(CancellationToken cancellationToken = default)
    {
        if (_socket is null)
        {
            return;
        }

        await _socket.SendAsync(GameCommand.Start(), cancellationToken).ConfigureAwait(false);
    }

    /// <summary>Sends the current draft.</summary>
    /// <param name="cancellationToken">Cancels the send.</param>
    /// <returns>A task that completes when the guess is sent.</returns>
    public async Task SubmitAsync(CancellationToken cancellationToken = default)
    {
        if (_socket is null || _draft.Length == 0)
        {
            return;
        }

        var bytes = System.Text.Encoding.UTF8.GetByteCount(_draft);
        if (bytes > GameCommand.MaxGuessBytes)
        {
            return;
        }

        await _socket.SendAsync(GameCommand.Guess(_draft), cancellationToken).ConfigureAwait(false);
        Draft = "";
    }

    /// <summary>Closes the room socket.</summary>
    /// <returns>A task that completes when the socket is disposed.</returns>
    public async Task LeaveAsync()
    {
        if (_readCts is not null)
        {
            var cts = _readCts;
            _readCts = null;
            await cts.CancelAsync().ConfigureAwait(false);
            cts.Dispose();
        }

        if (_socket is not null)
        {
            var socket = _socket;
            _socket = null;
            await socket.DisposeAsync().ConfigureAwait(false);
        }

        _room = null;
        _state = null;
        _playerId = "";
        _draft = "";
        _wrong = false;
        _notice = null;
        Notify(nameof(Room));
        Notify(nameof(State));
        Notify(nameof(PlayerId));
        Notify(nameof(Draft));
        Notify(nameof(WasWrong));
        Notify(nameof(Notice));
        Notify(nameof(NeedsLeaveConfirmation));
    }

    private async Task ReadAsync(IMessageSocket socket, CancellationToken cancellationToken)
    {
        try
        {
            await foreach (var text in socket.ReceiveAsync(cancellationToken).ConfigureAwait(false))
            {
                if (!ReferenceEquals(_socket, socket))
                {
                    return;
                }

                GameMessage? message;
                try
                {
                    message = GameMessage.Parse(text);
                }
                catch (ApiException exception)
                {
                    await FailReadAsync(
                        socket,
                        string.IsNullOrEmpty(exception.Detail) ? exception.Message : exception.Detail).ConfigureAwait(false);
                    return;
                }

                if (message is null)
                {
                    continue;
                }

                switch (message)
                {
                    case GameMessage.RoomState state:
                        _state = state.Value;
                        _wrong = false;
                        Notify(nameof(State));
                        Notify(nameof(WasWrong));
                        Notify(nameof(NeedsLeaveConfirmation));
                        break;
                    case GameMessage.WrongGuess:
                        _wrong = true;
                        Notify(nameof(WasWrong));
                        break;
                    case GameMessage.RoomError error:
                        await FailReadAsync(socket, error.Reason).ConfigureAwait(false);
                        return;
                }
            }

            if (ReferenceEquals(_socket, socket) && !cancellationToken.IsCancellationRequested)
            {
                await FailReadAsync(socket, "The room connection closed.").ConfigureAwait(false);
            }
        }
        catch (OperationCanceledException) when (cancellationToken.IsCancellationRequested)
        {
            // LeaveAsync cancelled the read loop.
        }
        catch (System.Net.WebSockets.WebSocketException)
        {
            await FailReadAsync(socket, "The room connection closed.").ConfigureAwait(false);
        }
        catch (IOException)
        {
            await FailReadAsync(socket, "The room connection closed.").ConfigureAwait(false);
        }
        catch (ObjectDisposedException)
        {
            await FailReadAsync(socket, "The room connection closed.").ConfigureAwait(false);
        }
    }

    private async Task FailReadAsync(IMessageSocket socket, string notice)
    {
        if (!ReferenceEquals(_socket, socket))
        {
            return;
        }

        _socket = null;
        await socket.DisposeAsync().ConfigureAwait(false);
        _room = null;
        _state = null;
        _notice = notice;
        Notify(nameof(Room));
        Notify(nameof(State));
        Notify(nameof(Notice));
        Notify(nameof(NeedsLeaveConfirmation));
    }
}

/// <summary>Server setting drafts that apply only on save.</summary>
public sealed class ServerSettingsModel : ObservableModel
{
    private readonly BotgeApi _api;
    private readonly string _guildId;
    private readonly bool _isAdministrator;
    private VoiceSettings _voice = new();
    private VoiceSettings _savedVoice = new();
    private EmotePolicy _policy = new();
    private EmotePolicy _savedPolicy = new();
    private BorderColor? _border;
    private BorderColor? _savedBorder;
    private IReadOnlyList<VoiceChannel> _channels = [];
    private IReadOnlyList<GuildRole> _roles = [];

    /// <summary>Creates a settings model.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="isAdministrator">Whether the user administers the server and can edit voice/emote policy.</param>
    public ServerSettingsModel(BotgeApi api, string guildId, bool isAdministrator = true)
    {
        _api = api;
        _guildId = guildId;
        _isAdministrator = isAdministrator;
    }

    /// <summary>Whether the user administers this server.</summary>
    public bool IsAdministrator => _isAdministrator;

    /// <summary>The voice draft.</summary>
    public VoiceSettings Voice => _voice;

    /// <summary>The emote-policy draft.</summary>
    public EmotePolicy Policy => _policy;

    /// <summary>The border draft.</summary>
    public BorderColor? Border => _border;

    /// <summary>Voice channels, including an unavailable saved channel.</summary>
    public IReadOnlyList<VoiceChannel> Channels => _channels;

    /// <summary>Roles, including unavailable saved roles.</summary>
    public IReadOnlyList<GuildRole> Roles => _roles;

    /// <summary>Whether save would change something.</summary>
    public bool IsDirty =>
        (_isAdministrator && (_voice != _savedVoice || !PoliciesEqual(_policy, _savedPolicy)))
        || _border?.Hex != _savedBorder?.Hex;

    /// <summary>Loads the saved settings.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the drafts match the server.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        if (_isAdministrator)
        {
            var voice = await _api.VoiceOptionsAsync(_guildId, cancellationToken).ConfigureAwait(false);
            var policy = await _api.EmotePolicyAsync(_guildId, cancellationToken).ConfigureAwait(false);
            _savedVoice = voice.Settings.Normalized();
            _voice = _savedVoice;
            _channels = voice.Choices;
            _savedPolicy = policy.Policy.Normalized();
            _policy = _savedPolicy;
            _roles = policy.Choices;
        }
        else
        {
            _savedVoice = new VoiceSettings();
            _voice = _savedVoice;
            _channels = [];
            _savedPolicy = new EmotePolicy();
            _policy = _savedPolicy;
            _roles = [];
        }

        var border = await _api.BorderColorAsync(_guildId, cancellationToken).ConfigureAwait(false);
        _savedBorder = border;
        _border = border;
        Notify(nameof(Voice));
        Notify(nameof(Channels));
        Notify(nameof(Policy));
        Notify(nameof(Roles));
        Notify(nameof(Border));
        Notify(nameof(IsDirty));
    }

    /// <summary>Replaces the voice draft.</summary>
    /// <param name="settings">The new draft.</param>
    public void EditVoice(VoiceSettings settings)
    {
        _voice = settings.Normalized();
        Notify(nameof(Voice));
        Notify(nameof(IsDirty));
    }

    /// <summary>Replaces the policy draft.</summary>
    /// <param name="policy">The new draft.</param>
    public void EditPolicy(EmotePolicy policy)
    {
        _policy = policy.Normalized();
        Notify(nameof(Policy));
        Notify(nameof(IsDirty));
    }

    /// <summary>Replaces the border draft.</summary>
    /// <param name="color">The new color, or <see langword="null"/> to clear it.</param>
    public void EditBorder(BorderColor? color)
    {
        _border = color;
        Notify(nameof(Border));
        Notify(nameof(IsDirty));
    }

    /// <summary>Saves every dirty draft.</summary>
    /// <param name="cancellationToken">Cancels the save.</param>
    /// <returns>A task that completes when the server has the drafts.</returns>
    public async Task SaveAsync(CancellationToken cancellationToken = default)
    {
        if (_isAdministrator && _voice != _savedVoice)
        {
            var saved = await _api.SaveVoiceAsync(_guildId, _voice, cancellationToken).ConfigureAwait(false);
            _savedVoice = saved.Settings.Normalized();
            _voice = _savedVoice;
            _channels = saved.Choices;
        }

        if (_isAdministrator && !PoliciesEqual(_policy, _savedPolicy))
        {
            var saved = await _api.SaveEmotePolicyAsync(_guildId, _policy, cancellationToken).ConfigureAwait(false);
            _savedPolicy = saved.Policy.Normalized();
            _policy = _savedPolicy;
            _roles = saved.Choices;
        }

        if (_border?.Hex != _savedBorder?.Hex)
        {
            _savedBorder = await _api.SaveBorderAsync(_guildId, _border, cancellationToken).ConfigureAwait(false);
            _border = _savedBorder;
        }

        Notify(nameof(Voice));
        Notify(nameof(Channels));
        Notify(nameof(Policy));
        Notify(nameof(Roles));
        Notify(nameof(Border));
        Notify(nameof(IsDirty));
    }

    private static bool PoliciesEqual(EmotePolicy left, EmotePolicy right) =>
        left.SevenTvSet == right.SevenTvSet
        && left.AllowsEveryone == right.AllowsEveryone
        && left.AllowedRoleIds.ToHashSet(StringComparer.Ordinal).SetEquals(right.AllowedRoleIds);

    /// <summary>Drops unsaved edits.</summary>
    public void Discard()
    {
        _voice = _savedVoice;
        _policy = _savedPolicy;
        _border = _savedBorder;
        Notify(nameof(Voice));
        Notify(nameof(Policy));
        Notify(nameof(Border));
        Notify(nameof(IsDirty));
    }
}
