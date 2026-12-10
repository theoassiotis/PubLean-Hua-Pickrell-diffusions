#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/build.XXXXXX)
mapfile -t modules < <(python3 - <<'PY'
import json
from pathlib import Path
for config in sorted(Path('comparators/config').glob('*.json')):
    print(json.loads(config.read_text())['solution_module'])
PY
)
lake build HuaPickrell HuaPickrell.ImportCheck "${modules[@]}" > "$logs/build.log" 2>&1
lake env lean --trust=0 verification/Check.lean > "$logs/axioms.log" 2>&1
python3 verification/check.py --axiom-log "$logs/axioms.log"
printf 'Build and axiom evidence saved to %s\n' "$logs"
