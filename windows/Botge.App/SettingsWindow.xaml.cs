using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge;

/// <summary>The settings window opened with Ctrl+,.</summary>
public sealed partial class SettingsWindow : Window
{
    /// <summary>Creates the window around the server settings page.</summary>
    /// <param name="page">The settings page.</param>
    public SettingsWindow(ServerPage page)
    {
        InitializeComponent();
        AppWindow.Resize(new Windows.Graphics.SizeInt32(720, 640));
        Host.Content = page;
    }
}
