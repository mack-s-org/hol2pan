FROM ubuntu:24.04@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
      build-essential ca-certificates git libffi-dev libgmp-dev pkg-config python3 time \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /opt/hol2pan-src
COPY scripts/bootstrap.sh scripts/bootstrap.sh
COPY third_party/upstream.lock third_party/upstream.lock
ARG JOBS=2
RUN JOBS="$JOBS" sh scripts/bootstrap.sh /opt/toolchain
ENV HOLDIR=/opt/toolchain/HOL CAKEMLDIR=/opt/toolchain/cakeml
ENV PATH=/opt/toolchain/HOL/bin:/opt/toolchain/poly/bin:$PATH
ENV LD_LIBRARY_PATH=/opt/toolchain/poly/lib
RUN cd "$CAKEMLDIR/pancake" && Holmake --qof -j "$JOBS" pan_to_wordTheory.uo
COPY . .
CMD ["make", "verify"]
