namespace Botge.ViewModels;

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
