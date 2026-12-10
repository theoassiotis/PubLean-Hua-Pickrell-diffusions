#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
[[ $(uname -s) == Linux ]] || { echo 'Linux is required.' >&2; exit 2; }
command -v bwrap >/dev/null
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
if [[ ${HP_CLOUD_SANDBOX:-0} == 1 ]]; then
  export COMPARATOR_BWRAP="$PWD/scripts/cloud-bwrap"
fi
mode=${HP_COMPARATOR_KERNELS:-all}
extra=()
case "$mode" in all) extra=(--paranoid) ;; default) ;; *) exit 2 ;; esac
suites=("$@")
if (( ${#suites[@]} == 0 )); then suites=(core appendix boundary multilevel matrix); fi
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/comparator.XXXXXX)
rc=0
for suite in "${suites[@]}"; do
  case "$suite" in core|appendix|boundary|multilevel|matrix) ;; *) exit 2 ;; esac
  status=0
  timeout "${HP_COMPARATOR_TIMEOUT:-35m}" lake comparator \
    --config "comparators/config/$suite.json" "${extra[@]}" > "$logs/$suite.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$suite" "$status" | tee -a "$logs/status.tsv"
  if (( status != 0 )); then rc=1; fi
done
printf 'Comparator evidence saved to %s\n' "$logs"
exit "$rc"
