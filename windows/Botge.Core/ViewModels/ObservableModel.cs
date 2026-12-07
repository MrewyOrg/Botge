using System.ComponentModel;
using System.Runtime.CompilerServices;

namespace Botge.ViewModels;

/// <summary>A model the window re-reads after each change.</summary>
public abstract class ObservableModel : INotifyPropertyChanged
{
    /// <summary>Raised after a property changes.</summary>
    public event PropertyChangedEventHandler? PropertyChanged;

    /// <summary>Raises <see cref="PropertyChanged"/>.</summary>
    /// <param name="name">The property name.</param>
    protected void Notify([CallerMemberName] string? name = null) =>
        PropertyChanged?.Invoke(this, new PropertyChangedEventArgs(name));
}

/// <summary>The window's top-level sections.</summary>
public enum AppSection
{
    /// <summary>The emote catalog.</summary>
    Emotes,

    /// <summary>Guess rooms.</summary>
    Guess,

    /// <summary>Server settings.</summary>
    Server,
}
