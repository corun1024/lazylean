#!/usr/bin/env bash
# The whole correctness suite, on a machine with elan and a Lean Kernel Arena checkout:
#
#   run_all.sh [ARENA_DIR] [JOBS]
#
# 1. generates the suite's exports (gen.sh) into $SUITE_OUT (default /tmp/lazylean-suite-out);
# 2. runs them through lazylean and through Lean's own kernel and compares (run.py);
# 3. if ARENA_DIR is given (a checkout in which `lka.py build-test` has run), runs every arena
#    test through lazylean against the outcome the arena expects (run_arena.py).
# lazylean is ../../build/lazylean unless $LAZYLEAN names another.  Exit status 0: nothing to report.
set -u
cd "$(dirname "$0")"
ARENA=${1:-}; JOBS=${2:-8}
OUT=${SUITE_OUT:-/tmp/lazylean-suite-out}
LL=${LAZYLEAN:-$(realpath ../../build/lazylean)}
rc=0
./gen.sh "$OUT" "$JOBS" || rc=1
python3 run.py "$OUT" --lazylean "$LL" --jobs "$JOBS" || rc=1
if [ -n "$ARENA" ]; then python3 run_arena.py "$ARENA" --lazylean "$LL" --jobs "$JOBS" || rc=1; fi
exit $rc
