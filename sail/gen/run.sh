#!/usr/bin/env bash
# usage: run.sh ; EXTRA="..." adds options for sail
cd "$(dirname "$0")/.."
podman run --rm --network none --cpus 6 --userns=keep-id:uid=1000,gid=1000 --security-opt label=disable -v "$PWD:/work" -e EXTRA="${EXTRA:-}" \
  localhost/sail-lean-sc bash -c 'eval $(opam env); export PATH=/home/opam/inst/bin:$PATH; sail --version; bash /work/gen/generate.sh'
