using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge;

/// <summary>Lists catalog revisions and confirms a restore.</summary>
public sealed partial class HistoryWindow : Window
{
    private readonly CatalogHistoryModel _history;

    /// <summary>Creates the window for one server.</summary>
    /// <param name="api">The app API.</param>
    /// <param name="guildId">The Discord server ID.</param>
    public HistoryWindow(BotgeApi api, string guildId)
    {
        _history = new CatalogHistoryModel(api, guildId);
        InitializeComponent();
        Activated += async (_, _) =>
        {
            if (_history.History is null)
            {
                await ReloadAsync();
            }
        };
    }

    private async void Revisions_SelectionChanged(object sender, SelectionChangedEventArgs args)
    {
        if (Revisions.SelectedItem is not string label)
        {
            return;
        }

        var split = label.Split(' ', 2)[0].TrimStart('#');
        if (!ulong.TryParse(split, out var revision))
        {
            return;
        }

        try
        {
            await _history.OpenAsync(revision);
            ShowPreview();
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
    }

    private async void Restore_Click(object sender, RoutedEventArgs args)
    {
        if (_history.Preview is not { HasChanges: true })
        {
            return;
        }

        var dialog = new ContentDialog
        {
            Title = "Restore this catalog revision?",
            Content = "The changes shown here will be recorded as a new revision.",
            PrimaryButtonText = "Restore",
            CloseButtonText = "Cancel",
            XamlRoot = Root.XamlRoot,
            DefaultButton = ContentDialogButton.Close,
        };
        if (await dialog.ShowAsync() != ContentDialogResult.Primary)
        {
            return;
        }

        try
        {
            await _history.RestoreAsync();
            ShowList();
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
    }

    private async void Refresh_Click(object sender, RoutedEventArgs args) => await ReloadAsync();

    private async Task ReloadAsync()
    {
        try
        {
            await _history.LoadAsync();
            ShowList();
        }
        catch (ApiException exception)
        {
            Notice.Text = exception.Message;
        }
    }

    private void ShowList()
    {
        Heading.Text = _history.History is null
            ? "Catalog history"
            : $"Current revision #{_history.History.CurrentRevision}";
        Revisions.ItemsSource = _history.History?.Revisions
            .Select(static entry => $"#{entry.Revision}  {entry.Edit.Type}  {entry.Edit.Name}")
            .ToArray();
        Notice.Text = _history.Notice ?? "";
        Preview.Text = "";
    }

    private void ShowPreview()
    {
        if (_history.Preview is not { } preview)
        {
            return;
        }

        var lines = new List<string>();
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
        Notice.Text = _history.Notice ?? "";
    }
}
