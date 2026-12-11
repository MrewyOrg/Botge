import BotgeKit
import SwiftUI

/// App settings: account, appearance, App Lock, shortcuts, storage, and legal.
struct SettingsView: View {
  /// Performs logout.
  @Environment(AppModel.self) private var model
  /// Whether the logout confirmation is showing.
  @State private var isConfirmingSignOut = false

  var body: some View {
    @Bindable var model = model
    NavigationStack {
      Form {
        AppearanceSection()
        SecuritySection()
        #if os(iOS)
        ShortcutsSection()
        #endif
        LinksSection()
        Section {
          Button(role: .destructive) {
            isConfirmingSignOut = true
          } label: {
            Label("Log Out of Discord", systemImage: "rectangle.portrait.and.arrow.right")
          }
          .accessibilityIdentifier("settings.logout")
          .confirmationDialog("Log out of Discord?", isPresented: $isConfirmingSignOut) {
            Button("Log Out", role: .destructive) {
              Task { await model.signOut() }
            }
          } message: {
            Text("Botge forgets your Discord login on this device.")
          }
        }
      }
      .navigationTitle("Settings")
      .alert("Couldn’t Log Out", isPresented: $model.signOutFailed) {
        Button("OK", role: .cancel) {
          // Dismissing the alert is the only action; the user can try again from Settings.
        }
      } message: {
        Text("Botge couldn’t remove your login from this device, so you’re still logged in.")
      }
    }
  }
}
