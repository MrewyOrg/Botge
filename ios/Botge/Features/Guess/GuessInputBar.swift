#if os(macOS)
import BotgeKit
#endif
import SwiftUI

/// The guess field, kept on screen for the whole match so the keyboard stays up between rounds.
struct GuessInputBar: View {
  /// How far the field moves when it shakes after a wrong guess.
  private static let shakeDistance: CGFloat = 8
  /// How far the field moves on the shake's last swing.
  private static let shakeRebound: CGFloat = 4
  /// How long each shake step takes.
  private static let shakeStep: TimeInterval = 0.06

  /// The server's game state.
  @Bindable private var model: GuessModel
  /// Whether the field has focus.
  @FocusState private var isFocused: Bool
  /// The field's text. Kept apart from the model so that cutting a guess to the hint's length
  /// redraws the field; a Mac text field otherwise keeps showing the extra letters.
  @State private var text = ""

  var body: some View {
    HStack(spacing: Metrics.tightSpacing) {
      TextField("Guess the emote", text: $text)
        .textCapitalization(.never)
        // The glass capsule is the field's only border, as on iOS.
        .textFieldStyle(.plain)
        .autocorrectionDisabled()
        .submitLabel(.send)
        .focused($isFocused)
        .onSubmit(send)
        .padding(.horizontal)
        .padding(.vertical, Metrics.compactSpacing)
        .glassEffect()
        .accessibilityIdentifier("guess.field")
      Button("Send", systemImage: "arrow.up", action: send)
        .labelStyle(.iconOnly)
        .buttonStyle(.glassProminent)
        .buttonBorderShape(.circle)
        .controlSize(.large)
        .disabled(!model.isGuessing || model.guess.trimmingCharacters(in: .whitespaces).isEmpty)
        .accessibilityIdentifier("guess.send")
    }
    .keyframeAnimator(initialValue: CGFloat.zero, trigger: model.wrongGuesses) { content, offset in
      content.offset(x: offset)
    } keyframes: { _ in
      KeyframeTrack {
        LinearKeyframe(Self.shakeDistance, duration: Self.shakeStep)
        LinearKeyframe(-Self.shakeDistance, duration: Self.shakeStep)
        LinearKeyframe(Self.shakeRebound, duration: Self.shakeStep)
        LinearKeyframe(.zero, duration: Self.shakeStep)
      }
    }
    .padding(.horizontal)
    .padding(.bottom, Metrics.tightSpacing)
    #if os(macOS)
    // Each round, and each wrong guess, puts the cursor back in the field. An iPhone keeps
    // the keyboard down until the player taps the field, so it does not cover the round.
    .onChange(of: focus, initial: true) { _, focus in
      if focus.isGuessing {
        isFocused = true
      }
    }
    .onChange(of: model.wrongGuesses) {
      isFocused = true
    }
    #endif
    .onChange(of: text) { _, typed in
      model.guess = typed
      if model.guess != typed {
        text = model.guess
      }
    }
    .onChange(of: model.guess, initial: true) { _, guess in
      if text != guess {
        text = guess
      }
    }
  }

  #if os(macOS)
  /// The round and whether it accepts guesses, which decide when the field takes focus.
  private var focus: GuessFocus {
    GuessFocus(round: model.state?.round, isGuessing: model.isGuessing)
  }
  #endif

  /// Creates the guess field.
  ///
  /// - Parameter model: The server's game state.
  init(model: GuessModel) {
    self.model = model
  }

  /// Sends the guess and keeps the keyboard up for the next one.
  private func send() {
    isFocused = true
    Task { await model.submitGuess() }
  }
}
