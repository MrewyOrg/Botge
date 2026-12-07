using System.ComponentModel;
using Microsoft.UI.Xaml;
using Microsoft.UI.Xaml.Controls;

namespace Botge.Pages;

/// <summary>Dedicated Discord PKCE sign-in page shown before opening the signed-in shell.</summary>
public sealed partial class LoginPage : Page, IDisposable
{
    private readonly AppRuntime _runtime;
    private readonly Action _onSignedIn;
    private Action? _cancelLogin;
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
    public void Dispose() => Interlocked.Exchange(ref _cancelLogin, null)?.Invoke();

    private async void SignIn_Click(object sender, RoutedEventArgs args)
    {
        if (_signingIn)
        {
            return;
        }

        _signingIn = true;
        CancelLogin();
        using var cts = new CancellationTokenSource();
        Action cancelAction = cts.Cancel;
        _cancelLogin = cancelAction;
        SetSigningInUi(active: true);
        StatusBar.IsOpen = false;

        try
        {
            if (AppHost.IsPackaged && _runtime.Configuration.RedirectPort is null)
            {
                await LoginCoordinator.SignInWithProtocolAsync(
                    _runtime.Session,
                    _runtime.Configuration.DiscordApplicationId,
                    AppHost.ProtocolCallbacks,
                    _runtime.Browser,
                    LoginCoordinator.DefaultTimeout,
                    cts.Token);
            }
            else
            {
                await LoginCoordinator.SignInAsync(
                    _runtime.Session,
                    _runtime.Configuration.DiscordApplicationId,
                    _runtime.Configuration.RedirectPort,
                    _runtime.Browser,
                    LoginCoordinator.DefaultTimeout,
                    cts.Token);
            }

            AppHost.BringWindowToFront();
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
            _ = Interlocked.CompareExchange(ref _cancelLogin, null, cancelAction);
        }
    }

    private void Cancel_Click(object sender, RoutedEventArgs args) => CancelLogin();

    private void CancelLogin() => Interlocked.Exchange(ref _cancelLogin, null)?.Invoke();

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
