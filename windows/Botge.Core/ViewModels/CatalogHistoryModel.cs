namespace Botge.ViewModels;

/// <summary>Catalog history for one server: the list, one preview, and a confirmed restore.</summary>
public sealed class CatalogHistoryModel : ObservableModel
{
    private readonly BotgeApi _api;
    private readonly string _guildId;
    private CatalogHistory? _history;
    private CatalogPreview? _preview;
    private string? _notice;

    /// <summary>Creates a history model.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="guildId">The Discord server ID.</param>
    public CatalogHistoryModel(BotgeApi api, string guildId)
    {
        _api = api;
        _guildId = guildId;
    }

    /// <summary>The loaded history.</summary>
    public CatalogHistory? History => _history;

    /// <summary>The selected restore preview.</summary>
    public CatalogPreview? Preview => _preview;

    /// <summary>The last result.</summary>
    public string? Notice => _notice;

    /// <summary>Loads the retained revisions.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the list is stored.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        _history = await _api.CatalogHistoryAsync(_guildId, cancellationToken).ConfigureAwait(false);
        _preview = null;
        Notify(nameof(History));
        Notify(nameof(Preview));
    }

    /// <summary>Loads the preview for one revision.</summary>
    /// <param name="revision">The revision number.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the preview is stored.</returns>
    public async Task OpenAsync(ulong revision, CancellationToken cancellationToken = default)
    {
        _preview = await _api.PreviewCatalogRestoreAsync(_guildId, revision, cancellationToken).ConfigureAwait(false);
        _notice = _preview.HasChanges ? null : "This revision already matches the saved catalog.";
        Notify(nameof(Preview));
        Notify(nameof(Notice));
    }

    /// <summary>Confirms the open preview and reloads the list.</summary>
    /// <param name="cancellationToken">Cancels the restore.</param>
    /// <returns>A task that completes when the new revision is current.</returns>
    public async Task RestoreAsync(CancellationToken cancellationToken = default)
    {
        if (_preview is not { HasChanges: true } preview)
        {
            return;
        }

        var current = await _api.RestoreCatalogAsync(_guildId, preview, cancellationToken).ConfigureAwait(false);
        _notice = $"Restored. Current revision #{current}.";
        Notify(nameof(Notice));
        await LoadAsync(cancellationToken).ConfigureAwait(false);
    }
}
