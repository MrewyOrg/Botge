using System.Globalization;
using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge.Pages;

/// <summary>Lists catalog revisions for a server and confirms restores inside the main shell.</summary>
public sealed partial class HistoryPage : Page
{
    private readonly CatalogHistoryModel _history;
    private readonly string _guildName;
    private bool _loaded;
    private bool _loading;
    private bool _dialogOpen;
    private int _selectionGeneration;

    /// <summary>Creates the catalog history page for one server.</summary>
    /// <param name="api">The bearer API client.</param>
    /// <param name="guildId">The Discord server ID.</param>
    /// <param name="guildName">The server display name.</param>
    public HistoryPage(BotgeApi api, string guildId, string guildName)
    {
        _history = new CatalogHistoryModel(api, guildId);
        _guildName = guildName;
        InitializeComponent();
        Heading.Text = string.IsNullOrEmpty(guildName) ? "Catalog history" : $"{guildName} catalog history";
        Loaded += async (_, _) =>
        {
            if (!_loaded && !_loading)
            {
                await ReloadAsync();
            }
        };
    }

    /// <summary>Reloads revisions from the server.</summary>
    /// <returns>A task that completes when revisions are loaded.</returns>
    public async Task ReloadAsync()
    {
        if (_loading)
        {
            return;
        }

        _loading = true;
        LoadingRing.IsActive = true;
        try
        {
            await _history.LoadAsync();
            _loaded = true;
            ShowList();
        }
        catch (ApiException exception)
        {
            ShowNotice(InfoBarSeverity.Error, exception.Message);
        }
        finally
        {
            _loading = false;
            LoadingRing.IsActive = false;
        }
    }

    private async void Revisions_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (Revisions.SelectedItem is not RevisionRow row)
        {
            RestoreButton.IsEnabled = false;
            return;
        }

        var generation = Interlocked.Increment(ref _selectionGeneration);
        LoadingRing.IsActive = true;
        try
        {
            await _history.OpenAsync(row.Revision);
            if (generation != _selectionGeneration)
            {
                return;
            }

            ShowPreview();
        }
        catch (ApiException exception)
        {
            if (generation == _selectionGeneration)
            {
                ShowNotice(InfoBarSeverity.Error, exception.Message);
                RestoreButton.IsEnabled = false;
            }
        }
        finally
        {
            if (generation == _selectionGeneration)
            {
                LoadingRing.IsActive = false;
            }
        }
    }

    private async void Restore_Click(object sender, RoutedEventArgs args)
    {
        if (_history.Preview is not { HasChanges: true } || _dialogOpen || _loading || XamlRoot is null)
        {
            return;
        }

        _dialogOpen = true;
        try
        {
            var dialog = new ContentDialog
            {
                Title = "Restore this catalog revision?",
                Content = "The changes shown here will be recorded as a new revision.",
                PrimaryButtonText = "Restore",
                CloseButtonText = "Cancel",
                XamlRoot = XamlRoot,
                DefaultButton = ContentDialogButton.Close,
            };
            if (await dialog.ShowAsync() != ContentDialogResult.Primary)
            {
                return;
            }
        }
        catch (COMException)
        {
            return;
        }
        finally
        {
            _dialogOpen = false;
        }

        RestoreButton.IsEnabled = false;
        LoadingRing.IsActive = true;
        try
        {
            await _history.RestoreAsync();
            ShowList();
            ShowNotice(InfoBarSeverity.Success, _history.Notice ?? "Revision restored.");
        }
        catch (ApiException exception)
        {
            ShowNotice(InfoBarSeverity.Error, exception.Message);
            RestoreButton.IsEnabled = _history.Preview is { HasChanges: true };
        }
        finally
        {
            LoadingRing.IsActive = false;
        }
    }

    private async void Refresh_Click(object sender, RoutedEventArgs args) => await ReloadAsync();

    private void ShowList()
    {
        var prefix = string.IsNullOrEmpty(_guildName) ? "Catalog history" : _guildName;
        Heading.Text = _history.History is null
            ? prefix
            : string.Create(CultureInfo.InvariantCulture, $"{prefix} — Revision #{_history.History.CurrentRevision}");
        Revisions.ItemsSource = _history.History?.Revisions
            .Select(static entry => new RevisionRow(
                entry.Revision,
                string.Create(CultureInfo.InvariantCulture, $"#{entry.Revision}  {entry.Edit.Type}  {entry.Edit.Name}")))
            .ToArray();
        if (!string.IsNullOrEmpty(_history.Notice))
        {
            ShowNotice(InfoBarSeverity.Informational, _history.Notice);
        }
        else
        {
            NoticeBar.IsOpen = false;
        }

        Preview.Text = "";
        RestoreButton.IsEnabled = false;
    }

    private void ShowPreview()
    {
        if (_history.Preview is not { } preview)
        {
            RestoreButton.IsEnabled = false;
            return;
        }

        List<string> lines = [];
        if (preview.Added.Count > 0)
        {
            lines.Add("Add: " + string.Join(", ", preview.Added));
        }

        if (preview.Removed.Count > 0)
        {
            lines.Add("Remove: " + string.Join(", ", preview.Removed));
        }

        if (preview.Updated.Count > 0)
        {
            lines.Add("Update: " + string.Join(", ", preview.Updated));
        }

        if (preview.OrderChanged)
        {
            lines.Add("Restore the previous catalog order.");
        }

        Preview.Text = preview.HasChanges
            ? string.Join("\n", lines)
            : "This revision already matches the saved catalog.";
        if (!string.IsNullOrEmpty(_history.Notice))
        {
            ShowNotice(InfoBarSeverity.Informational, _history.Notice);
        }
        else
        {
            NoticeBar.IsOpen = false;
        }

        RestoreButton.IsEnabled = preview.HasChanges;
    }

    private void ShowNotice(InfoBarSeverity severity, string message)
    {
        NoticeBar.Severity = severity;
        NoticeBar.Message = message;
        NoticeBar.IsOpen = !string.IsNullOrWhiteSpace(message);
    }

    private sealed record RevisionRow(ulong Revision, string Label);
}
