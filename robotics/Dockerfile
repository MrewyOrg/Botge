# check=error=true

FROM dhi.io/uv:0.13.12@sha256:b8aabb7e47fff089e3089e93af98397db6f159228ffeda7a6e2f6973619356ae AS uv-tool

FROM dhi.io/python:3.15.2-debian13-dev@sha256:f1e7def2527bba3205749c11b13b401c5ec2e0bd3ef91f71be380c0e64a95ae0 AS builder
USER 0:0
WORKDIR /app
COPY --from=uv-tool /usr/local/bin/uv /usr/local/bin/uv
COPY .python-version pyproject.toml uv.lock ./
RUN test "$(python3 --version)" = "Python $(cat .python-version)" \
  && UV_PROJECT_ENVIRONMENT=/app/.venv UV_COMPILE_BYTECODE=1 UV_LINK_MODE=copy \
    uv sync --locked --no-dev --no-install-project --no-python-downloads --extra robotics

FROM dhi.io/python:3.15.2-debian13@sha256:e8b42dfa624fca10140536ae2244c711c772f8fd03ee2f860bfb482299a05f1d AS robotics
WORKDIR /app
LABEL org.opencontainers.image.authors="Mrewy" \
  org.opencontainers.image.description="CPU-only 3D MuJoCo emote-compose sidecar for Botge." \
  org.opencontainers.image.documentation="https://github.com/MrewyOrg/Botge/tree/main/docs" \
  org.opencontainers.image.licenses="MIT" \
  org.opencontainers.image.source="https://github.com/MrewyOrg/Botge" \
  org.opencontainers.image.title="Botge Robotics Sidecar" \
  org.opencontainers.image.url="https://github.com/MrewyOrg/Botge" \
  org.opencontainers.image.vendor="MrewyOrg"

ENV PATH="/app/.venv/bin:${PATH}" \
  PYTHONDONTWRITEBYTECODE=1 \
  PYTHONUNBUFFERED=1 \
  HOME=/tmp

COPY --from=builder /app/.venv /app/.venv
COPY LICENSE.txt /app/LICENSE.txt
COPY robotics/controller.py /app/robotics/controller.py
COPY robotics/depict.py /app/robotics/depict.py
COPY robotics/kinematics.py /app/robotics/kinematics.py
COPY robotics/layout.py /app/robotics/layout.py
COPY robotics/server.py /app/robotics/server.py
COPY robotics/simulator.py /app/robotics/simulator.py
COPY robotics/spec_builder.py /app/robotics/spec_builder.py
COPY sidecars/sidecar_app.py /app/robotics/sidecar_app.py
COPY sidecars/sidecar_auth.py /app/robotics/sidecar_auth.py
COPY sidecars/sprites/sidecar_sprites.py /app/robotics/sidecar_sprites.py

USER 65532:65532
EXPOSE 3093
STOPSIGNAL SIGTERM
HEALTHCHECK --interval=10s --timeout=3s --start-period=15s --retries=3 \
  CMD ["/app/.venv/bin/python", "-c", "import urllib.request; urllib.request.urlopen('http://127.0.0.1:3093/healthz', timeout=2)"]
CMD ["/app/.venv/bin/uvicorn", "server:app", "--app-dir", "/app/robotics", "--host", "0.0.0.0", "--port", "3093", "--workers", "1"]
