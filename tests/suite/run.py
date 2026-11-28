#!/usr/bin/env python3
"""Run every generated test through lazylean and through Lean's own kernel, and compare.

    run.py OUTDIR [--lazylean PATH] [--official CMD] [--official2 CMD] [--jobs N] [--timeout S]

OUTDIR is what `gen.sh OUTDIR` wrote: OUTDIR/<File>/{good,bad,either}/<test>.ndjson.  The official
checker is the Lean Kernel Arena's (`leanchecker --from-export`, Lean's own kernel replaying the
export); its verdict is the ground truth:

* a `good`/`bad` test whose intended verdict Lean does not confirm is a broken test (TEST-VS-LEAN);
* lazylean must then give Lean's verdict (LAZYLEAN-VS-LEAN);
* on an `either` test lazylean may accept or reject, but must not crash, time out or decline.

`--official2` names a second reference (say, a newer toolchain's leanchecker); where the two
references differ the test is reported (ORACLES-DIFFER), since its verdict depends on the Lean
version.  Exit status 0 means there was nothing to report.
"""
import argparse, concurrent.futures, json, os, pathlib, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from checkers import verdict, Cache, DEFAULT_LAZYLEAN, DEFAULT_OFFICIAL

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("outdir")
    ap.add_argument("--lazylean", default=DEFAULT_LAZYLEAN)
    ap.add_argument("--official", default=DEFAULT_OFFICIAL)
    ap.add_argument("--official2", default=os.environ.get("SUITE_OFFICIAL2"))
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--json", default=None, help="write per-test results here")
    ap.add_argument("--cache", default=None, help="cache of the reference verdicts (default OUTDIR/.official-cache.json)")
    ap.add_argument("--only", default=None, help="only tests whose path contains this")
    ap.add_argument("--known", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "known_differences.txt"),
                    help="tests on which lazylean is known, and meant, to differ from Lean's replay (File/test per line)")
    a = ap.parse_args()
    out = pathlib.Path(a.outdir)
    cache = Cache(a.cache or str(out / ".official-cache.json"))
    tests = []
    for kind in ("good", "bad", "either"):
        for f in sorted(out.glob(f"*/{kind}/*.ndjson")):
            if a.only is None or a.only in str(f):
                tests.append((kind, f))
    def one(t):
        kind, f = t
        name = f"{f.parent.parent.name}/{kind}/{f.stem}"
        want = {"good": "accept", "bad": "reject", "either": "either"}[kind]
        # an export that mentions sorryAx was planted after an elaboration error
        if b'"sorryAx"' in f.read_bytes():
            return dict(test=name, path=str(f), intended="invalid", official="-", lazylean="-",
                        official_msg="export contains sorryAx", lazylean_msg="")
        off = cache.get(a.official, f, a.timeout)
        off2 = cache.get(a.official2, f, a.timeout) if a.official2 else None
        ll = verdict([a.lazylean], f, a.timeout)
        return dict(test=name, path=str(f), intended=want, official=off[0], lazylean=ll[0],
                    official2=off2[0] if off2 else None,
                    official_s=round(off[1], 3), lazylean_s=round(ll[1], 3),
                    official_msg=off[2], lazylean_msg=ll[2])
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        res = list(ex.map(one, tests))
    cache.save()
    known = set()
    if a.known and os.path.exists(a.known):
        for line in open(a.known):
            line = line.split("#")[0].strip()
            if line: known.add(line)
    seen_known = 0
    problems = 0
    for r in res:
        if r["test"].split("/")[0] + "/" + r["test"].split("/", 2)[2] in known and r["lazylean"] in ("accept", "reject", "-"):
            seen_known += 1; continue
        if r["intended"] == "invalid":
            problems += 1; print(f"INVALID-TEST     {r['test']}: its export contains sorryAx"); continue
        o, l, w = r["official"], r["lazylean"], r["intended"]
        if o not in ("accept", "reject"):
            problems += 1; print(f"LEAN-NO-VERDICT  {r['test']}: Lean {o}: {r['official_msg']}")
        elif w != "either" and o != w:
            problems += 1; print(f"TEST-VS-LEAN     {r['test']}: intended {w}, Lean {o}: {r['official_msg']}")
        if r.get("official2") and r["official2"] != o:
            problems += 1; print(f"ORACLES-DIFFER   {r['test']}: {a.official.split('/')[-3] if '/' in a.official else 'official'} {o}, second reference {r['official2']}")
        if w == "either":
            if l not in ("accept", "reject"):
                problems += 1; print(f"LAZYLEAN-EITHER  {r['test']}: Lean {o}, lazylean {l}: {r['lazylean_msg']}")
        elif l != o and o in ("accept", "reject"):
            problems += 1; print(f"LAZYLEAN-VS-LEAN {r['test']}: Lean {o} ({r['official_msg']}), lazylean {l}: {r['lazylean_msg']}")
    n = lambda k: sum(r["intended"] == k for r in res)
    print(f"{len(res)} tests: {n('accept')} good, {n('reject')} bad, {n('either')} either; {problems} problems"
          + (f" ({seen_known} known differences from Lean's replay not counted)" if seen_known else ""))
    by = {}
    for r in res:
        k = r["test"].split("/")[0]; by[k] = by.get(k, 0) + 1
    print("  per file: " + ", ".join(f"{k} {v}" for k, v in sorted(by.items())))
    slow = sorted((r for r in res if r.get("lazylean_s", 0) > 10), key=lambda r: -r["lazylean_s"])[:10]
    for r in slow:
        print(f"  slow: {r['test']} lazylean {r['lazylean_s']}s (Lean {r['official_s']}s)")
    if a.json:
        json.dump(res, open(a.json, "w"), indent=1)
    sys.exit(0 if problems == 0 else 1)

if __name__ == "__main__":
    main()
