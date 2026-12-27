# check=error=true

FROM dhi.io/alpine-base:3.24-dev@sha256:997640aa063978bb275e6343b4b1c5bf6bb50a74abdc4cd3f2201c0588bc13db AS stage
COPY profile.sh /tmp/botge-security.sh
RUN chmod 0644 /tmp/botge-security.sh

# Omit --chmod on the scratch COPY so BuildKit creates /etc and /etc/profile.d as 0755.
FROM scratch
COPY --chmod=0755 install.sh /usr/local/libexec/botge-sandbox/install-security.sh
COPY --from=stage /tmp/botge-security.sh /etc/profile.d/botge-security.sh
