#!/usr/bin/env bash
# All checks run locally. Extra evidence is opt-in.
set -euo pipefail
onnx=0
quantization=
while (( $# )); do
  case "$1" in
    --onnx) onnx=1; shift ;;
    --quantization)
      [[ $# -ge 2 ]] || { echo "missing checkout path" >&2; exit 2; }
      quantization=$(cd "$2" && pwd)
      shift 2 ;;
    *) echo "usage: scripts/check.sh [--onnx] [--quantization PATH]" >&2; exit 2 ;;
  esac
done
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
py="${PYTHON:-python3}"
lake --wfail build
for file in tests/Examples.lean tests/Audit.lean examples/Report.lean examples/Counterexample.lean; do
  lake env lean -DwarningAsError=true "$file"
done
lake env leanchecker DeploymentAudit Main
"$py" tests/test_core.py
if (( onnx )); then
  "$py" tests/test_onnx.py
fi
if [[ -n "$quantization" ]]; then
  "$py" scripts/replay_quantization.py "$quantization"
fi
