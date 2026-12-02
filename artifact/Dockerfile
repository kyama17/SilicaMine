# Pinned Lean 4 artifact for SilicaMine.
#
# Build:  docker build -f artifact/Dockerfile -t silicamine .
# Quick:  docker run --rm silicamine
# Full:   docker run --rm silicamine bash artifact/full.sh
#
# The image builds the quick tier at build time, so `docker run` does not pay
# the toolchain and cache cost again.

FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      ca-certificates curl git python3 build-essential \
 && rm -rf /var/lib/apt/lists/*

# elan installs the toolchain pinned by lean-toolchain on first use.
RUN curl -sSf https://elan.lean-lang.org/elan-init.sh \
      | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH

WORKDIR /artifact
COPY . .

# Warm the quick tier so the image is immediately runnable.
RUN bash artifact/quick.sh

CMD ["bash", "artifact/quick.sh"]
