using System.ComponentModel;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge.Pages;

/// <summary>Dedicated Discord PKCE sign-in page shown before opening the signed-in shell.</summary>
public sealed partial class LoginPage : Page, IDisposable
{
    private readonly AppRuntime _runtime;
    private readonly Action _onSignedIn;
    private CancellationTokenSource? _loginCts;
    private bool _signingIn;

    /// <summary>Creates the login page.</summary>
    /// <param name="runtime">Shared application clients.</param>
    /// <param name="onSignedIn">Invoked when sign-in completes and tokens are stored.</param>
    public LoginPage(AppRuntime runtime, Action onSignedIn)
    {
        _runtime = runtime;
        _onSignedIn = onSignedIn;
        InitializeComponent();
        Unloaded += (_, _) => CancelLogin();
    }

    /// <summary>Cancels and disposes any active sign-in wait.</summary>
    public void Dispose()
    {
        _loginCts?.Cancel();
        _loginCts?.Dispose();
        _loginCts = null;
    }

    private async void SignIn_Click(object sender, RoutedEventArgs args)
    {
        if (_signingIn)
        {
            return;
        }

        _signingIn = true;
        CancelLogin();
        var cts = new CancellationTokenSource();
        _loginCts = cts;
        SetSigningInUi(active: true);
        StatusBar.IsOpen = false;

        try
        {
            await LoginCoordinator.SignInAsync(
                _runtime.Session,
                _runtime.Configuration.DiscordApplicationId,
                _runtime.Configuration.RedirectPort,
                _runtime.Browser,
                LoginCoordinator.DefaultTimeout,
                cts.Token);
            _onSignedIn();
        }
        catch (LoginException exception)
        {
            ShowError(exception.Message);
        }
        catch (Win32Exception)
        {
            ShowError("Could not open your web browser for Discord sign-in.");
        }
        finally
        {
            _signingIn = false;
            SetSigningInUi(active: false);
            if (ReferenceEquals(_loginCts, cts))
            {
                _loginCts = null;
            }

            cts.Dispose();
        }
    }

    private void Cancel_Click(object sender, RoutedEventArgs args) => CancelLogin();

    private void CancelLogin() => _loginCts?.Cancel();

    private void SetSigningInUi(bool active)
    {
        SignInButton.IsEnabled = !active;
        CancelButton.Visibility = active ? Visibility.Visible : Visibility.Collapsed;
        WaitingRing.IsActive = active;
    }

    private void ShowError(string message)
    {
        StatusBar.Severity = InfoBarSeverity.Error;
        StatusBar.Title = "Sign-in failed";
        StatusBar.Message = message;
        StatusBar.IsOpen = true;
    }
}
