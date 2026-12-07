namespace Botge.ViewModels;

/// <summary>Server setting drafts that apply only on save.</summary>
/// <param name="api">The app API.</param>
/// <param name="guildId">The Discord server ID.</param>
/// <param name="isAdministrator">Whether the user administers the server and can edit voice/emote policy.</param>
public sealed class ServerSettingsModel(BotgeApi api, string guildId, bool isAdministrator = true) : ObservableModel
{
    private VoiceSettings _savedVoice = new();
    private EmotePolicy _savedPolicy = new();
    private BorderColor? _savedBorder;

    /// <summary>Whether the user administers this server.</summary>
    public bool IsAdministrator => isAdministrator;

    /// <summary>The voice draft.</summary>
    public VoiceSettings Voice { get; private set; } = new();

    /// <summary>The emote-policy draft.</summary>
    public EmotePolicy Policy { get; private set; } = new();

    /// <summary>The border draft.</summary>
    public BorderColor? Border { get; private set; }

    /// <summary>Voice channels, including an unavailable saved channel.</summary>
    public IReadOnlyList<VoiceChannel> Channels { get; private set; } = [];

    /// <summary>Roles, including unavailable saved roles.</summary>
    public IReadOnlyList<GuildRole> Roles { get; private set; } = [];

    /// <summary>Whether save would change something.</summary>
    public bool IsDirty =>
        (isAdministrator && (Voice != _savedVoice || !PoliciesEqual(Policy, _savedPolicy)))
        || Border?.Hex != _savedBorder?.Hex;

    /// <summary>Loads the saved settings.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the drafts match the server.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        if (isAdministrator)
        {
            var voice = await api.VoiceOptionsAsync(guildId, cancellationToken).ConfigureAwait(false);
            var policy = await api.EmotePolicyAsync(guildId, cancellationToken).ConfigureAwait(false);
            _savedVoice = voice.Settings.Normalized();
            Voice = _savedVoice;
            Channels = voice.Choices;
            _savedPolicy = policy.Policy.Normalized();
            Policy = _savedPolicy;
            Roles = policy.Choices;
        }
        else
        {
            _savedVoice = new VoiceSettings();
            Voice = _savedVoice;
            Channels = [];
            _savedPolicy = new EmotePolicy();
            Policy = _savedPolicy;
            Roles = [];
        }

        var border = await api.BorderColorAsync(guildId, cancellationToken).ConfigureAwait(false);
        _savedBorder = border;
        Border = border;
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
        Voice = settings.Normalized();
        Notify(nameof(Voice));
        Notify(nameof(IsDirty));
    }

    /// <summary>Replaces the policy draft.</summary>
    /// <param name="policy">The new draft.</param>
    public void EditPolicy(EmotePolicy policy)
    {
        Policy = policy.Normalized();
        Notify(nameof(Policy));
        Notify(nameof(IsDirty));
    }

    /// <summary>Replaces the border draft.</summary>
    /// <param name="color">The new color, or <see langword="null"/> to clear it.</param>
    public void EditBorder(BorderColor? color)
    {
        Border = color;
        Notify(nameof(Border));
        Notify(nameof(IsDirty));
    }

    /// <summary>Saves every dirty draft.</summary>
    /// <param name="cancellationToken">Cancels the save.</param>
    /// <returns>A task that completes when the server has the drafts.</returns>
    public async Task SaveAsync(CancellationToken cancellationToken = default)
    {
        if (isAdministrator && Voice != _savedVoice)
        {
            var saved = await api.SaveVoiceAsync(guildId, Voice, cancellationToken).ConfigureAwait(false);
            _savedVoice = saved.Settings.Normalized();
            Voice = _savedVoice;
            Channels = saved.Choices;
        }

        if (isAdministrator && !PoliciesEqual(Policy, _savedPolicy))
        {
            var saved = await api.SaveEmotePolicyAsync(guildId, Policy, cancellationToken).ConfigureAwait(false);
            _savedPolicy = saved.Policy.Normalized();
            Policy = _savedPolicy;
            Roles = saved.Choices;
        }

        if (Border?.Hex != _savedBorder?.Hex)
        {
            _savedBorder = await api.SaveBorderAsync(guildId, Border, cancellationToken).ConfigureAwait(false);
            Border = _savedBorder;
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
        Voice = _savedVoice;
        Policy = _savedPolicy;
        Border = _savedBorder;
        Notify(nameof(Voice));
        Notify(nameof(Policy));
        Notify(nameof(Border));
        Notify(nameof(IsDirty));
    }
}
