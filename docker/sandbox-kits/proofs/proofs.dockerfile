# check=error=true

FROM dhi.io/alpine-base:3.24-dev@sha256:bddc9927bca43868e2e22f8e459f98d8bd3bd5ba8320d2975681f17985efaa9a AS stage
COPY profile.sh /tmp/botge-proofs.sh
RUN chmod 0644 /tmp/botge-proofs.sh

# Omit --chmod on the scratch COPY so BuildKit creates /etc and /etc/profile.d as 0755.
FROM scratch
COPY --chmod=0755 install.sh /usr/local/libexec/botge-sandbox/install-proofs.sh
COPY --from=stage /tmp/botge-proofs.sh /etc/profile.d/botge-proofs.sh
