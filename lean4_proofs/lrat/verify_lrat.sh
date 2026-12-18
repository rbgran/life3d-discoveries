#!/usr/bin/env bash
# Regenerate the CNFs, check them against the saved ones, and verify both LRAT certificates
# with the standard lrat-check and with the independent Python checker.
set -u
cd "$(dirname "$0")"
C="${CADICAL:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/cadical}"
fail=0
[ -x tools/lrat-check ] || gcc -O2 -o tools/lrat-check tools/lrat-check.c
if python3 -c "import pysat" 2>/dev/null; then REGEN=1; else REGEN=0; echo "python-sat not installed: skipping CNF regeneration (saved CNFs are checked as-is)"; fi
for h in bot top; do
  if [ $REGEN -eq 1 ]; then
  python3 gen_reflector_cnf.py $h 2 7 /tmp/regen_${h}.cnf >/dev/null
  if diff <(grep -v '^c' /tmp/regen_${h}.cnf) <(grep -v '^c' reflector_${h}_pad2_le7.cnf) >/dev/null; then
    echo "[$h] regenerated CNF identical to saved CNF"
  else echo "[$h] CNF MISMATCH"; fail=1; fi
  else echo "[$h] using saved CNF"; fi
  echo "[$h] $(head -1 <(grep '^p cnf' reflector_${h}_pad2_le7.cnf))  lrat: $(wc -l < reflector_${h}_pad2_le7.lrat) lines, $(wc -c < reflector_${h}_pad2_le7.lrat) bytes"
  tools/lrat-check reflector_${h}_pad2_le7.cnf reflector_${h}_pad2_le7.lrat | grep -E "VERIFIED"; rc=${PIPESTATUS[0]}
  echo "[$h] lrat-check exit=$rc"; [ $rc -eq 0 ] || fail=1
  python3 check_lrat.py reflector_${h}_pad2_le7.cnf reflector_${h}_pad2_le7.lrat | grep -E "VERIFIED|additions"; rc=${PIPESTATUS[0]}
  echo "[$h] check_lrat.py exit=$rc"; [ $rc -eq 0 ] || fail=1
done
# Tightness: pop <= 8 per half is SAT (an 8-cell still-life completion exists).
for h in bot top; do
  if [ $REGEN -eq 1 ] && [ -x "$C" ]; then
    python3 gen_reflector_cnf.py $h 2 8 /tmp/k8_${h}.cnf >/dev/null
    $C -q /tmp/k8_${h}.cnf >/dev/null; rc=$?
    echo "[$h] pop<=8 CaDiCaL exit=$rc ($( [ $rc -eq 10 ] && echo SATISFIABLE || echo other ))"
  else
    echo "[$h] pop<=8 tightness check skipped (needs python-sat and CaDiCaL)"
  fi
done
sha256sum reflector_*_pad2_le7.cnf reflector_*_pad2_le7.lrat
exit $fail
