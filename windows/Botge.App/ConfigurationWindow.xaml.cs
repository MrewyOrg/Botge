using Microsoft.UI.Xaml;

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
        Message.Text = message;
    }
}
