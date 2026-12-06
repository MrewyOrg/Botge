using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Media;

namespace Botge;

/// <summary>Shown when <c>botge.local.json</c> is missing or invalid.</summary>
public sealed partial class ConfigurationWindow : Window
{
    /// <summary>Creates the window.</summary>
    /// <param name="message">The sentence that names the missing or invalid value.</param>
    public ConfigurationWindow(string message)
    {
        InitializeComponent();
        SystemBackdrop = new MicaBackdrop();
        AppHost.ApplyWindowIcon(this);
        if (Content is FrameworkElement root)
        {
            root.RequestedTheme = AppHost.ToElementTheme(AppPreferences.Appearance);
        }

        Message.Text = message;
    }
}
