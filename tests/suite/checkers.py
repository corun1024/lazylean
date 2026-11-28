"""Shared by run.py and run_arena.py: run a checker on an export."""
import hashlib, json, os, subprocess, time

HOME = os.path.expanduser("~")
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_LAZYLEAN = os.path.join(HERE, "..", "..", "build", "lazylean")
# The arena's `official` checker is `leanchecker --from-export` of a pinned toolchain
# (checkers/official.yaml); calling the toolchain's binary directly avoids elan's start-up.
DEFAULT_OFFICIAL = os.environ.get(
    "SUITE_OFFICIAL", f"{HOME}/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker --from-export")

VERDICTS = {0: "accept", 1: "reject", 2: "decline"}

def verdict(cmd, path, timeout):
    """(verdict, seconds, message).  verdict is accept/reject/decline, or timeout / rc=N (a crash)."""
    if isinstance(cmd, str):
        cmd = cmd.split()
    t = time.time()
    try:
        r = subprocess.run(cmd + [str(path)], capture_output=True, text=True, errors="replace",
                           timeout=timeout, stdin=subprocess.DEVNULL)
        rc = r.returncode
        out = (r.stdout + "\n" + r.stderr).strip().splitlines()
        msg = next((l for l in out if "FAIL" in l or "error" in l.lower() or "reject" in l.lower()),
                   out[-1] if out else "")
    except subprocess.TimeoutExpired:
        return "timeout", time.time() - t, ""
    return VERDICTS.get(rc, f"rc={rc}"), time.time() - t, msg.strip()[:240]

class Cache:
    """Verdicts of the reference checkers, keyed by checker command and export contents: they
    never change, and asking again is most of the cost of a re-run."""
    def __init__(self, path):
        self.path, self.d, self.dirty = path, {}, False
        if path and os.path.exists(path):
            try: self.d = json.load(open(path))
            except Exception: self.d = {}
    def get(self, cmd, path, timeout):
        key = None
        if self.path:
            h = hashlib.sha256(open(path, "rb").read()).hexdigest()
            key = f"{cmd}|{h}"
            if key in self.d:
                return tuple(self.d[key])
        v = verdict(cmd, path, timeout)
        if key and v[0] in ("accept", "reject"):
            self.d[key] = [v[0], round(v[1], 3), v[2]]; self.dirty = True
        return v
    def save(self):
        if self.path and self.dirty:
            tmp = self.path + ".tmp"
            json.dump(self.d, open(tmp, "w")); os.replace(tmp, self.path)
