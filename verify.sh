#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check SHA256SUMS
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b' reductions/*.lean blocks/*.lean; then
  echo 'Forbidden Lean declaration or proof token' >&2
  exit 1
else
  test "$?" = 1
fi

verify_project() (
  cd "$1"
  shift
  lean --version
  mapfile -t imports < <(awk '/^public import Mathlib\./ {print $3}' ./*.lean | sort -u)
  for dep in "${imports[@]}"; do
    if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/${dep//.//}.olean" ]]; then
      lake exe cache get "${imports[@]}"
      break
    fi
  done
  lake build
  python3 -c '
import json, subprocess
for package in json.load(open("lake-manifest.json"))["packages"]:
    path = ".lake/packages/" + package["name"]
    actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if actual != package["rev"]:
        raise SystemExit("Package revision differs from manifest in " + path)
'
  for module in "$@"; do
    echo "Replaying $module"
    lake env leanchecker "$module"
  done
)

verify_project reductions Reduction567
verify_project blocks Core567 Blocks Fiber
python3 checks/upstream.py
python3 checks/audit.py
./checks/finite.sh
sha256sum --check --quiet SHA256SUMS
echo 'Verification passed'
