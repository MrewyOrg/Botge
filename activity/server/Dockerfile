# check=error=true
FROM --platform=$BUILDPLATFORM dhi.io/node:26.15.1-debian13-dev@sha256:ccd41e196d97e7240b33b7c1cb99ffa239da64172c71170637927d558893725f AS site
WORKDIR /workspace
COPY .nvmrc .npmrc package.json package-lock.json ./
COPY activity/package.json activity/
RUN test "$(node --version)" = "$(cat .nvmrc)" \
  && CI=true npm ci --no-audit

COPY tsconfig.base.json ./
COPY activity/index.html activity/tsconfig*.json activity/vite.config.ts activity/
COPY activity/public/ activity/public/
COPY activity/src/ activity/src/
COPY assets/botge-emoji-christmas.png assets/botge-icon-christmas.jpeg assets/
COPY activity/scripts/stage-server-site.ts activity/scripts/
RUN --network=none VITE_ENABLE_ACTIVITY_CATALOG=true \
  VITE_ENABLE_ACTIVITY_ADDS=true \
  VITE_ENABLE_ACTIVITY_SETTINGS=true \
  VITE_ENABLE_ACTIVITY_GAME=true \
  VITE_ENABLE_7TV_DISCOVERY=true \
  npm run build -w activity -- --manifest \
  && node activity/scripts/stage-server-site.ts

FROM --platform=$BUILDPLATFORM dhi.io/golang:1.27.5-debian13-dev@sha256:ce2101c7fba0ea14acfb058fb71429d0116d1b9ea847c5cec7dacc356584685f AS build
ARG TARGETOS
ARG TARGETARCH
ENV CGO_ENABLED=0 GOTOOLCHAIN=local GOWORK=off
WORKDIR /src
COPY activity/server/go.mod ./
COPY activity/server/cmd/ cmd/
COPY activity/server/internal/ internal/
COPY --from=site /workspace/activity/server/internal/site/dist/ internal/site/dist/
RUN --network=none test "$(go env GOVERSION)" = "go$(sed -n 's/^go //p' go.mod)" \
  && test "${TARGETOS}/${TARGETARCH}" = linux/amd64 \
  && GOOS="${TARGETOS}" GOARCH="${TARGETARCH}" \
    go build -trimpath -mod=readonly -o /out/activity-server ./cmd/activity-server

FROM dhi.io/static:20250419-debian13@sha256:a8b4393a4c9022a9cd165ccb713bb5bb9cd6c847e5e93015c9b37c82cd6ef83c
LABEL org.opencontainers.image.source="https://github.com/MrewyOrg/Botge" \
  org.opencontainers.image.title="Botge Activity Origin" \
  org.opencontainers.image.licenses="MIT"
COPY LICENSE.txt /LICENSE.txt
COPY --from=build --chmod=0555 /out/activity-server /activity-server
USER 65532:65532
ENV PORT=8080
EXPOSE 8080
STOPSIGNAL SIGTERM
ENTRYPOINT ["/activity-server"]
