#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mode=${1:---standard}
case "$mode" in
    --standard|--batch) ;;
    *) echo "Usage: ./verify.sh [--standard|--batch]" >&2; exit 2 ;;
esac
lake env lean --version
lake build B26
report=$(lake env lean Audit.lean) || { printf '%s\n' "$report"; exit 1; }
printf '%s\n' "$report"
printf '%s\n' "$report" | python3 -c '
import re, sys
from pathlib import Path
targets=re.findall(r"^#print axioms (\S+)",Path("Audit.lean").read_text(),re.M)
allowed={"propext","Classical.choice","Quot.sound"}
reports=sys.stdin.read().splitlines()
if not targets: sys.exit("No audited theorems")
for name in targets:
    prefix=repr(name)+" depends on axioms: ["
    if repr(name)+" does not depend on any axioms" in reports: continue
    matches=[s[len(prefix):-1] for s in reports if s.startswith(prefix) and s.endswith("]")]
    if len(matches)!=1 or set(matches[0].split(", "))-allowed:
        sys.exit("Unexpected axioms report for "+name)
print(f"{len(targets)} theorems passed the axiom audit.")
'
if [ "$mode" = --batch ]; then
    order=$(python3 scripts/replay_order.py)
    replay=$(lake env lean --run scripts/BatchReplay.lean $order 2>&1) || {
        printf '%s\n' "$replay"; exit 1;
    }
    case "$replay" in
        *'Transitive axiom audit passed for all '*'Kernel replay finished for '*) ;;
        *) printf '%s\n' "$replay"; exit 1 ;;
    esac
else
    replay=$(lake env leanchecker -v B26 2>&1) || { printf '%s\n' "$replay"; exit 1; }
fi
printf '%s\n' "$replay"
printf '%s\n' "$replay" | python3 -c '
import re, sys
from pathlib import Path
seen=set(re.findall(r"^replaying (\S+)",sys.stdin.read(),re.M))
want={"B26"} | {"B26."+p.stem for p in Path("B26").glob("*.lean")}
if seen != want: sys.exit(f"Replay mismatch {seen ^ want}")
print(f"Replayed all {len(seen)} modules.")
'
