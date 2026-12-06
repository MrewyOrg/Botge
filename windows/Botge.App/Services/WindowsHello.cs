using System.Runtime.InteropServices;
using Microsoft.UI.Xaml;
using Windows.Security.Credentials.UI;
using WinRT.Interop;

namespace Botge.Services;

/// <summary>Outcome of a Windows Hello verification prompt.</summary>
/// <param name="Verified">Whether the user passed verification.</param>
/// <param name="Message">Optional status message when verification did not pass.</param>
public readonly record struct WindowsHelloResult(bool Verified, string? Message);

/// <summary>Requests Windows Hello verification anchored to a WinUI desktop window.</summary>
public static class WindowsHello
{
    /// <summary>Prompts the user with Windows Hello for <paramref name="window"/>.</summary>
    /// <param name="window">The owner window.</param>
    /// <param name="prompt">The message shown in the Windows Hello dialog.</param>
    /// <param name="failureMessage">The message returned when verification is declined or canceled.</param>
    /// <returns>Whether verification succeeded.</returns>
    public static async Task<WindowsHelloResult> VerifyAsync(
        Window window,
        string prompt,
        string failureMessage)
    {
        try
        {
            var availability = await UserConsentVerifier.CheckAvailabilityAsync();
            if (availability != UserConsentVerifierAvailability.Available)
            {
                return new WindowsHelloResult(Verified: false, "Windows Hello is not available on this PC.");
            }

            var hwnd = WindowNative.GetWindowHandle(window);
            var result = await UserConsentVerifierInterop.RequestVerificationForWindowAsync(hwnd, prompt);
            return result == UserConsentVerificationResult.Verified
                ? new WindowsHelloResult(Verified: true, Message: null)
                : new WindowsHelloResult(Verified: false, failureMessage);
        }
        catch (COMException)
        {
            return new WindowsHelloResult(Verified: false, "Windows Hello is not available on this PC.");
        }
        catch (UnauthorizedAccessException)
        {
            return new WindowsHelloResult(Verified: false, "Windows Hello is not available on this PC.");
        }
        catch (InvalidOperationException)
        {
            return new WindowsHelloResult(Verified: false, "Windows Hello is not available on this PC.");
        }
    }
}
