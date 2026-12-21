#!/usr/bin/env bash
# Machine-wide Lean compile gate: at most SLOTS concurrent Lean jobs (each ~3.4 GB RSS).
# Usage: tools/lean-gate.sh check FILE.lean   |   tools/lean-gate.sh build MODULE [MODULE...]
set -u
SLOTS=${LEAN_GATE_SLOTS:-3}
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p /tmp/lean-gate
cmd=$1; shift
echo "[lean-gate] waiting for a slot ($SLOTS max)..." >&2
while :; do
  for i in $(seq 1 "$SLOTS"); do
    exec {fd}>/tmp/lean-gate/slot$i.lock
    if flock -n "$fd"; then
      echo "[lean-gate] slot $i acquired" >&2
      cd "$ROOT"
      case "$cmd" in
        check) timeout 1200 nice -n 10 lake env lean "$@"; rc=$? ;;
        build) timeout 2400 nice -n 10 lake build "$@"; rc=$? ;;
        *) echo "usage: check FILE | build MODULE..." >&2; rc=2 ;;
      esac
      flock -u "$fd"; exit $rc
    fi
    exec {fd}>&-
  done
  sleep 3
done
