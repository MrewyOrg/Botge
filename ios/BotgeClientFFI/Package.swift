// swift-tools-version: 5.9

import PackageDescription

let package = Package(
  name: "BotgeClientFFI",
  platforms: [
    .iOS(.v17),
    .macOS(.v14)
  ],
  products: [
    .library(
      name: "BotgeClientFFI",
      targets: ["BotgeClientFFI"]
    )
  ],
  targets: [
    .binaryTarget(
      name: "botge_client_uniffiFFI",
      path: "Binaries/BotgeClientFFI.xcframework"
    ),
    .target(
      name: "BotgeClientFFI",
      dependencies: ["botge_client_uniffiFFI"],
      path: "Sources/BotgeClientFFI"
    )
  ]
)
