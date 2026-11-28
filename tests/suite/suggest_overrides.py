#!/usr/bin/env python3
"""Print `overrides.txt` lines for the generated tests whose intended verdict Lean's kernel did
not confirm:   suggest_overrides.py RESULTS.json [...]   (the files `run.py --json` writes).

Only tests generated through `Gen.emit` can be overridden (the others are edited in their
source).  Review each line before adding it: it records that Lean's verdict is the one stated,
contrary to what the generator assumed, and the reason belongs next to it.
"""
import json, sys
for path in sys.argv[1:]:
    for r in json.load(open(path)):
        f, kind, name = r["test"].split("/", 2)
        o = r["official"]
        if r["intended"] in ("accept", "reject") and o in ("accept", "reject") and o != r["intended"]:
            print(f"{f}/{name} {'good' if o == 'accept' else 'bad'}")
        elif r["intended"] != "invalid" and o not in ("accept", "reject"):
            print(f"{f}/{name} drop   # Lean: {o}")
