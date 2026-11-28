#!/usr/bin/env bash
# Generate the suite's exports:  gen.sh OUTDIR [JOBS] [FILE.lean ...]
# Every Tests/X.lean is run with `lake env lean` (never `lake build`, whose cache would skip
# writing the exports) and writes OUTDIR/X/{good,bad,either}/<test>.ndjson.  A file that says
# `-- shards: K` near its top is run by K processes, each writing its share of the tests.
set -u
cd "$(dirname "$0")"
OUTDIR=$(realpath -m "${1:?usage: gen.sh OUTDIR [JOBS] [FILE.lean ...]}"); JOBS=${2:-4}; shift; shift || true
FILES=("$@"); [ ${#FILES[@]} -eq 0 ] && FILES=(Tests/*.lean)
mkdir -p "$OUTDIR"
lake build Suite || { echo "gen.sh: building the Suite library failed"; exit 1; }
export OUTDIR
for f in "${FILES[@]}"; do
  n=$(basename "$f" .lean); rm -rf "$OUTDIR/$n" "$OUTDIR/$n".*genfail "$OUTDIR/$n".*log
  k=$(sed -n 's/^-- shards: \([0-9]*\).*/\1/p' "$f" | head -1); k=${k:-1}
  for i in $(seq 0 $((k - 1))); do echo "$f $i $k"; done
done | xargs -P "$JOBS" -L1 sh -c '
  f=$0; i=$1; k=$2; n=$(basename "$f" .lean); log="$OUTDIR/$n.$i.log"
  if OUT="$OUTDIR/$n" SUITE_FILE="$n" SUITE_SHARD="$i/$k" lake env lean "$f" > "$log" 2>&1 && ! grep -v "assertion violation: ctorVals.size == 0" "$log" | grep -q "PANIC\|sorryAx"; then
    echo "generated $n ($i/$k)"
  else
    echo "GEN-FAIL $n ($i/$k) (see $log)"; grep -v "^Writing\|libleanshared\|^backtrace" "$log" | cut -c1-500 | head -40; touch "$OUTDIR/$n.$i.genfail"
  fi'
echo "gen.sh: $(find "$OUTDIR" -name '*.ndjson' | wc -l) tests in $OUTDIR"
! ls "$OUTDIR"/*.genfail > /dev/null 2>&1
