/// Botge's top-level features: tabs on iOS and sidebar rows on macOS.
///
/// App Intents and app links change ``AppModel/selectedTab`` to open a specific one.
enum AppSection: String, Hashable {
  case emotes
  case guess
  case server
  case settings
}
