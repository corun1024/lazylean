#!/usr/bin/env python3
"""Run lazylean on every built test of a Lean Kernel Arena checkout and compare with the outcome
the arena expects.

    run_arena.py ARENA_DIR [--lazylean PATH] [--jobs N] [--timeout S] [--skip-large]

ARENA_DIR is a checkout in which `lka.py build-test` has run: tests/**/*.yaml give each test's
`outcome` (accept, reject, either), and _build/tests holds the exports -- NAME.ndjson, or for a
test that generates several, NAME/good/*.ndjson and NAME/bad/*.ndjson.  A test whose outcome is
`either` may be accepted or rejected; nothing may crash, time out or be declined.  Exit status 0
means every verdict was the expected one.
"""
import argparse, concurrent.futures, os, pathlib, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from checkers import verdict, DEFAULT_LAZYLEAN

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("arena")
    ap.add_argument("--lazylean", default=DEFAULT_LAZYLEAN)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--skip-large", action="store_true", help="skip exports over 100 MB")
    a = ap.parse_args()
    arena = pathlib.Path(a.arena); built = arena / "_build" / "tests"
    tests = []   # (name, expected, path)
    for y in sorted((arena / "tests").rglob("*.yaml")):
        name = str(y.relative_to(arena / "tests"))[:-5]
        m = re.search(r"^outcome:\s*(\w+)", y.read_text(), re.M)
        outcome = m.group(1) if m else None
        single = built / (name + ".ndjson")
        if single.exists():
            tests.append((name, outcome, single))
        elif (built / name).is_dir():
            for kind, want in (("good", "accept"), ("bad", "reject")):
                for f in sorted((built / name / kind).glob("*.ndjson")):
                    tests.append((f"{name}/{kind}/{f.stem}", want, f))
        else:
            print(f"NOT-BUILT   {name}")
    if a.skip_large:
        tests = [t for t in tests if t[2].stat().st_size < 100 << 20]
    def one(t):
        name, want, f = t
        v, secs, msg = verdict([a.lazylean], f, a.timeout)
        return name, want, v, secs, msg
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(one, tests))
    wrong = 0
    for name, want, v, secs, msg in res:
        ok = v in ("accept", "reject") if want == "either" else v == want
        if not ok:
            wrong += 1; print(f"WRONG       {name}: expected {want}, lazylean {v} ({secs:.1f}s): {msg}")
        elif secs > 30:
            print(f"slow        {name}: {secs:.1f}s")
    print(f"{len(res)} arena tests, {wrong} wrong")
    sys.exit(0 if wrong == 0 else 1)

if __name__ == "__main__":
    main()
