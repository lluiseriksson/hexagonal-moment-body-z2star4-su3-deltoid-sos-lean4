#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
lake build --wfail

echo "=== Running Axiom Audit ==="
OUT=$(lake env lean Audit.lean 2>&1)
echo "$OUT"

if echo "$OUT" | grep -Eq "sorryAx|ofReduceBool|trustCompiler|error:"; then
  echo "AXIOM AUDIT FAILED!"
  exit 1
fi

echo "=== Checking zero sorry and zero native_decide in Lean code ==="
python3 - << 'PY'
import re, sys
from pathlib import Path

bad = []
for p in sorted(list(Path("Envelope8").glob("*.lean")) + [Path("Envelope8.lean")]):
    s = p.read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ...
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    for tok in ("sorry", "native_decide"):
        if re.search(rf"\b{tok}\b", s):
            bad.append((str(p), tok))
if bad:
    print("FOUND forbidden tokens in Lean code:", bad)
    sys.exit(1)
print("Code scan clean: 0 sorry, 0 native_decide.")
PY

echo "ALL LEAN CHECKS AND AXIOM AUDIT PASSED!"
