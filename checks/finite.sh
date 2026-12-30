#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONHASHSEED=0

for name in blocks support tits; do
  echo "Checking $name"
  cp "finite/$name/verify.py" "$tmp/verify.py"
  status=0
  python3 "$tmp/verify.py" --self-test > "$tmp/control" || status=$?
  test "$status" = 10
  grep '^VIOLATION:' "$tmp/control"
  python3 "$tmp/verify.py" --self-test --control | grep '^CONTROL_OK$'
  python3 "$tmp/verify.py"
  cmp "$tmp/constants.json" "finite/$name/constants.json"
done

for name in geometry ramsey; do
  if [[ "$name" = geometry ]]; then
    script=verify_567_compute.py
    flag=--write-constants
  else
    script=verify_567_packet.py
    flag=--emit-constants
  fi
  echo "Checking $name"
  python3 "finite/$name/$script" --self-test | grep '^CONTROL_OK$'
  python3 "finite/$name/$script" "$flag" "$tmp/$name.json"
  cmp "$tmp/$name.json" "finite/$name/constants.json"
done
echo 'Gate 0 passed for all five suites'
