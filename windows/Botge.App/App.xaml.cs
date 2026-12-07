using System.Diagnostics;
using Microsoft.UI.Xaml;

namespace Botge;

/// <summary>The unpackaged WinUI process.</summary>
public partial class App : Application
{
    private Window? _window;

    /// <summary>Creates the application and loads WinUI resources.</summary>
    public App()
    {
        InitializeComponent();
        UnhandledException += (_, args) =>
        {
            Debug.WriteLine($"Unhandled UI exception: {args.Exception.GetType().Name}");
        };
    }

    /// <summary>Opens the configuration screen or the signed-in shell.</summary>
    /// <param name="args">Launch arguments. The app does not take a command line.</param>
    protected override void OnLaunched(LaunchActivatedEventArgs args)
    {
        _window = AppHost.Open();
        AppHost.RegisterWindow(_window);
        _window.Activate();
    }
}
