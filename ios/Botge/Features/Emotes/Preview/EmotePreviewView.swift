import BotgeKit
import SwiftUI

/// A large animated preview with the emote's actions and its tags: a sheet on iOS that opens at
/// half height and drags to full height, and a popover at the tile on macOS.
struct EmotePreviewView: View {
  /// Side length of the preview image.
  private static let imageSize: CGFloat = 128
  /// Space above and below the preview image.
  private static let imagePadding: CGFloat = 4

  /// Closes the sheet.
  @Environment(\.dismiss) private var dismiss
  /// Whether the removal confirmation is showing.
  @State private var isConfirmingRemoval = false

  /// The emote as the sheet opened.
  let opened: CatalogEmote
  /// The server's catalog state.
  let model: EmotesModel

  /// The emote with the server's current state, so adding or removing it updates the actions.
  private var emote: CatalogEmote {
    model.catalog?.resolving(opened) ?? opened
  }

  var body: some View {
    #if os(macOS)
    // A popover has no toolbar, so the name and Close button sit above the list.
    VStack(spacing: 0) {
      HStack {
        Text(emote.name)
          .font(.headline)
          .lineLimit(1)
        Spacer()
        closeButton
      }
      .padding()
      Divider()
      content
    }
    .frame(width: Metrics.previewWidth, height: Metrics.previewHeight)
    #else
    NavigationStack {
      content
        .navigationTitle(emote.name)
        .listSectionSpacing(.compact)
        .navigationBarTitleDisplayMode(.inline)
        .toolbar {
          ToolbarItem(placement: .topBarTrailing) {
            closeButton
          }
        }
    }
    .presentationDetents([.medium, .large])
    // Scrolling the list, or a tap that drifts, scrolls it instead of growing the sheet; the
    // grabber still drags it to full height.
    .presentationContentInteraction(.scrolls)
    #endif
  }

  /// The image, actions and details.
  private var content: some View {
    List {
      image
      Section {
        EmoteActions(emote: emote, model: model) { _ in
          isConfirmingRemoval = true
        }
        .listRowButtons()
      }
      detailsSection
    }
    .contentMargins(.top, 0, for: .scrollContent)
    .confirmationDialog(
      "Remove \(emote.name) from the server?",
      isPresented: $isConfirmingRemoval,
      titleVisibility: .visible,
      actions: removalActions,
      message: removalMessage
    )
  }

  /// Closes the preview; Escape does too with a keyboard.
  private var closeButton: some View {
    Button(role: .close) { dismiss() }
      .keyboardShortcut(.cancelAction)
      .accessibilityIdentifier("preview.close")
  }

  /// The large preview, centred without a row background.
  private var image: some View {
    EmoteImageView(
      path: emote.preview ?? emote.image,
      isAnimated: emote.isAnimated,
      fallbackPath: emote.image,
      priority: .userInitiated
    )
    .frame(width: Self.imageSize, height: Self.imageSize)
    .frame(maxWidth: .infinity)
    .padding(.vertical, Self.imagePadding)
    .listRowBackground(Color.clear)
    .accessibilityLabel(emote.name)
  }

  /// Whether to name the provider: discovery results always come from 7TV.
  private var showsSource: Bool {
    model.source == .server
  }

  /// The provider and tags, when there are any to show.
  @ViewBuilder private var detailsSection: some View {
    if showsSource || !emote.tags.isEmpty {
      Section {
        if showsSource {
          LabeledContent("Source", value: emote.source.rawValue)
        }
        if !emote.tags.isEmpty {
          LabeledContent("Tags", value: emote.tags.joined(separator: ", "))
        }
      }
    }
  }

  /// Confirms the removal, closing the sheet first.
  ///
  /// - Returns: The destructive button.
  func removalActions() -> some View {
    Button("Remove", role: .destructive) {
      dismiss()
      Task { await model.remove(emote) }
    }
  }

  /// Explains who the removal affects.
  ///
  /// - Returns: The message text.
  func removalMessage() -> some View {
    Text("Everyone in \(model.guild.name) loses this emote.")
  }
}
