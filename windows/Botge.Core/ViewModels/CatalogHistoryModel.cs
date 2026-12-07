namespace Botge.ViewModels;

/// <summary>Catalog history for one server: the list, one preview, and a confirmed restore.</summary>
/// <param name="api">The app API.</param>
/// <param name="guildId">The Discord server ID.</param>
public sealed class CatalogHistoryModel(BotgeApi api, string guildId) : ObservableModel
{
    /// <summary>The loaded history.</summary>
    public CatalogHistory? History { get; private set; }

    /// <summary>The selected restore preview.</summary>
    public CatalogPreview? Preview { get; private set; }

    /// <summary>The last result.</summary>
    public string? Notice { get; private set; }

    /// <summary>Loads the retained revisions.</summary>
    /// <param name="cancellationToken">Cancels the load.</param>
    /// <returns>A task that completes when the list is stored.</returns>
    public async Task LoadAsync(CancellationToken cancellationToken = default)
    {
        History = await api.CatalogHistoryAsync(guildId, cancellationToken).ConfigureAwait(false);
        Preview = null;
        Notify(nameof(History));
        Notify(nameof(Preview));
    }

    /// <summary>Loads the preview for one revision.</summary>
    /// <param name="revision">The revision number.</param>
    /// <param name="cancellationToken">Cancels the request.</param>
    /// <returns>A task that completes when the preview is stored.</returns>
    public async Task OpenAsync(ulong revision, CancellationToken cancellationToken = default)
    {
        Preview = await api.PreviewCatalogRestoreAsync(guildId, revision, cancellationToken).ConfigureAwait(false);
        Notice = Preview.HasChanges ? null : "This revision already matches the saved catalog.";
        Notify(nameof(Preview));
        Notify(nameof(Notice));
    }

    /// <summary>Confirms the open preview and reloads the list.</summary>
    /// <param name="cancellationToken">Cancels the restore.</param>
    /// <returns>A task that completes when the new revision is current.</returns>
    public async Task RestoreAsync(CancellationToken cancellationToken = default)
    {
        if (Preview is not { HasChanges: true } preview)
        {
            return;
        }

        var current = await api.RestoreCatalogAsync(guildId, preview, cancellationToken).ConfigureAwait(false);
        Notice = $"Restored. Current revision #{current}.";
        Notify(nameof(Notice));
        await LoadAsync(cancellationToken).ConfigureAwait(false);
    }
}
