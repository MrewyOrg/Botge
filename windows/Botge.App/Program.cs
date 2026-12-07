using Microsoft.UI.Dispatching;
using Microsoft.UI.Xaml;
using Microsoft.Windows.AppLifecycle;
using Windows.ApplicationModel.Activation;
using WinRT;

namespace Botge;

internal static class Program
{
    [STAThread]
    private static void Main()
    {
        ComWrappersSupport.InitializeComWrappers();
        var activation = AppInstance.GetCurrent().GetActivatedEventArgs();
        var mainInstance = AppInstance.FindOrRegisterForKey("BotgeMain");
        if (!mainInstance.IsCurrent)
        {
            Task.Run(() => mainInstance.RedirectActivationToAsync(activation).AsTask()).GetAwaiter().GetResult();
            return;
        }

        mainInstance.Activated += OnActivated;
        if (activation.Kind == ExtendedActivationKind.Protocol
            && activation.Data is IProtocolActivatedEventArgs initialProtocol
            && initialProtocol.Uri is { } initialUri)
        {
            AppHost.DeliverProtocolCallback(initialUri);
        }

        Application.Start(args =>
        {
            _ = args;
            var context = new DispatcherQueueSynchronizationContext(DispatcherQueue.GetForCurrentThread());
            SynchronizationContext.SetSynchronizationContext(context);
            _ = new App();
        });
    }

    private static void OnActivated(object? sender, AppActivationArguments args)
    {
        if (args.Kind == ExtendedActivationKind.Protocol
            && args.Data is IProtocolActivatedEventArgs protocol
            && protocol.Uri is { } uri)
        {
            AppHost.DeliverProtocolCallback(uri);
        }
    }
}
