using Microsoft.UI.Xaml.Controls;

namespace Botge;

/// <summary>Version, terms, privacy, and license.</summary>
public sealed partial class AboutPage : Page
{
    /// <summary>Creates the page.</summary>
    public AboutPage()
    {
        InitializeComponent();
        var version = typeof(AboutPage).Assembly.GetName().Version;
        Version.Text = version is null ? "Botge" : $"Version {version}";
    }
}
