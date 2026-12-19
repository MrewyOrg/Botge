# check=error=true

FROM dhi.io/uv:0.13.12@sha256:b8aabb7e47fff089e3089e93af98397db6f159228ffeda7a6e2f6973619356ae AS uv-tool
FROM dhi.io/alpine-base:3.24-dev@sha256:bddc9927bca43868e2e22f8e459f98d8bd3bd5ba8320d2975681f17985efaa9a AS stage
COPY profile.sh /tmp/botge-core.sh
RUN chmod 0644 /tmp/botge-core.sh

# Omit --chmod on the scratch COPY so BuildKit creates /etc and /etc/profile.d as 0755.
FROM scratch
COPY --from=uv-tool --chmod=0755 /usr/local/bin/uv /usr/local/bin/uv
COPY --chmod=0755 install.sh /usr/local/libexec/botge-sandbox/install-core.sh
COPY --from=stage /tmp/botge-core.sh /etc/profile.d/botge-core.sh
