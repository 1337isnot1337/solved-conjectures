#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -lt 1 ]; then
  echo "Usage: $0 <command> [args...]" >&2
  exit 1
fi

BASE="/srv/backup-usb2/work/neon-erdos-swarm2"
LOCKFILE="$BASE/.compute.lock"
MAX_LOAD="${RUN_HEAVY_MAX_LOAD:-36}"
MAX_ROOT_PCT="${RUN_HEAVY_MAX_ROOT_PCT:-80}"
MAX_WAIT_SEC="${RUN_HEAVY_MAX_WAIT:-600}"
POLL_SEC="${RUN_HEAVY_POLL_SEC:-15}"
NO_WAIT="${RUN_HEAVY_NO_WAIT:-0}"

check_root_disk() {
  local pct
  pct=$(df -P / | awk 'NR==2 {gsub(/%/, "", $5); print $5}')
  if [ -z "$pct" ] || [ "$pct" -ge "$MAX_ROOT_PCT" ]; then
    echo "run-heavy.sh: ABORT: root disk '/' is ${pct:-unknown}% used (limit < ${MAX_ROOT_PCT}%)" >&2
    return 2
  fi
  return 0
}

get_load1() {
  awk '{print $1}' /proc/loadavg
}

load_ok() {
  local l1="$1"
  awk -v l="$l1" -v m="$MAX_LOAD" 'BEGIN { exit (l + 0 < m + 0 ? 0 : 1) }'
}

# Acquire exclusive lock (fd 9 stays open across exec so lock holds until child exits)
exec 9>"$LOCKFILE"
flock 9

check_root_disk

waited=0
while true; do
  l1=$(get_load1)
  if load_ok "$l1"; then
    break
  fi
  if [ "$NO_WAIT" = "1" ] || [ "$waited" -ge "$MAX_WAIT_SEC" ]; then
    echo "run-heavy.sh: ABORT: homelab 1-min load is ${l1} (limit < ${MAX_LOAD}) after waiting ${waited}s" >&2
    exit 3
  fi
  echo "run-heavy.sh: waiting ${POLL_SEC}s (load=${l1} >= ${MAX_LOAD}, waited=${waited}s/${MAX_WAIT_SEC}s)" >&2
  sleep "$POLL_SEC"
  waited=$((waited + POLL_SEC))
  check_root_disk
done

mkdir -p /srv/backup-usb2/tmp
export TMPDIR="/srv/backup-usb2/tmp"
for extra in "$HOME/.elan/bin" "/srv/backup-usb2/work/sc-ranks-1219/markdown-tools"; do
  if [ -d "$extra" ]; then
    case ":$PATH:" in
      *":$extra:"*) ;;
      *) PATH="$extra:$PATH" ;;
    esac
  fi
done
export PATH

exec nice -n 19 ionice -c3 "$@"
