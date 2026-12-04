import BotgeKit
import SwiftUI

/// The Server settings feature for the selected server.
struct ServerSection: View {
  /// Provides the API.
  @Environment(AppModel.self) private var model

  var body: some View {
    ServerScope { guild in
      ServerView(guild: guild, app: model)
        .id(guild.id)
    }
  }
}
