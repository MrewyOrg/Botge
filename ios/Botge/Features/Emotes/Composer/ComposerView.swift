import BotgeKit
import SwiftUI

/// Edits the composition and copies its `/emote-compose` text.
struct ComposerView: View {
  /// Explains where the copied text goes.
  private static let footer: LocalizedStringResource = """
  Paste into the emotes option of /emote-compose. \
  Overlays draw over the emote before them.
  """

  /// Closes the sheet.
  @Environment(\.dismiss) private var dismiss
  /// Counts copies, so each copy triggers feedback.
  @State private var copies = 0
  /// Whether the clear confirmation is showing.
  @State private var isConfirmingClear = false

  /// The composition being edited.
  @Binding var composition: Composition

  var body: some View {
    NavigationStack {
      List {
        Section("Preview") {
          ComposerPreview(columns: composition.columns)
        }
        layersSection
        Section("Command Text") {
          Text(composition.commandText)
            .font(.body.monospaced())
            .textSelection(.enabled)
            .accessibilityIdentifier("composer.text")
        }
      }
      .navigationTitle("Composition")
      #if os(iOS)
      .navigationBarTitleDisplayMode(.inline)
      #endif
      .toolbar { toolbar }
      .sensoryFeedback(.success, trigger: copies)
    }
    .sheetFrame()
  }

  /// The layers in order, deletable and movable while editing.
  private var layersSection: some View {
    Section {
      ForEach(Array(composition.layers.enumerated()), id: \.offset) { index, layer in
        layerRow(layer, at: index)
      }
      .onDelete { offsets in
        offsets.sorted(by: >).forEach { composition.remove(at: $0) }
      }
      .onMove { composition.move(fromOffsets: $0, toOffset: $1) }
      #if os(macOS)
      // A Mac list cuts section footers to one line, so the explanation is a row.
      Text(Self.footer)
        .font(.footnote)
        .foregroundStyle(.secondary)
      #endif
    } header: {
      Text("Layers (\(composition.layers.count)/\(Composition.maxLayers))")
    } footer: {
      #if os(iOS)
      Text(Self.footer)
      #endif
    }
  }

  /// Copy, clear, edit and done controls.
  @ToolbarContentBuilder private var toolbar: some ToolbarContent {
    ToolbarItem(placement: .confirmationAction) {
      Button("Done") { dismiss() }
    }
    #if os(iOS)
    ToolbarItem(placement: .topBarLeading) {
      EditButton()
    }
    ToolbarItemGroup(placement: .bottomBar) {
      clearButton
      Spacer()
      copyButton
    }
    #else
    ToolbarItemGroup(placement: .automatic) {
      clearButton
      copyButton
    }
    #endif
  }

  /// Empties the composition after confirming.
  private var clearButton: some View {
    Button("Clear", systemImage: "trash", role: .destructive) { isConfirmingClear = true }
      .disabled(composition.layers.isEmpty)
      .accessibilityIdentifier("composer.clear")
      .confirmationDialog("Clear the composition?", isPresented: $isConfirmingClear) {
        Button("Clear All Emotes", role: .destructive) {
          composition.clear()
        }
      } message: {
        Text("This removes every emote from the composition.")
      }
  }

  /// Copies the command text.
  private var copyButton: some View {
    Button("Copy", systemImage: "doc.on.doc") {
      TextPasteboard.general.copy(composition.commandText)
      copies += 1
    }
    .disabled(composition.layers.isEmpty)
    .accessibilityIdentifier("composer.copy")
  }

  /// Creates the editor.
  ///
  /// - Parameter composition: The composition being edited.
  init(composition: Binding<Composition>) {
    _composition = composition
  }

  /// One layer, removable from its context menu on macOS.
  ///
  /// - Parameters:
  ///   - layer: The layer.
  ///   - index: Its position in the composition.
  /// - Returns: The row.
  private func layerRow(_ layer: CatalogEmote, at index: Int) -> some View {
    Label(layer.name, systemImage: layer.isOverlay ? "square.on.square" : "square")
      #if os(macOS)
      // A Mac list has no swipe to delete or Edit button.
      .contextMenu {
        Button("Remove", systemImage: "trash", role: .destructive) {
          composition.remove(at: index)
        }
      }
      #endif
  }
}
