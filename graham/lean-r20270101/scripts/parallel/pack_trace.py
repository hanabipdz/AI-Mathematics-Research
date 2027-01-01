#!/usr/bin/env python3
"""Pack a consecutive, RUP-only LRAT trace into Lean source fragments.

The input must be trimmed and renumbered: initial clauses 1..3545,
then additions starting at 3546. No deletions or RAT steps are accepted.
The Lean LRAT checker, rather than this script, validates the certificate.
"""
import argparse
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("trace", type=Path)
p.add_argument("project", type=Path)
args = p.parse_args()
alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
def put(n):
    if n < 0:
        raise ValueError(n)
    out = []
    while n >= 32:
        out.append(alphabet[(n & 31) + 32])
        n >>= 5
    out.append(alphabet[n])
    return "".join(out)

parts, buf, size, count = [], [], 0, 0
with args.trace.open() as f:
    for line in f:
        vals = list(map(int, line.split()))
        ident = 3546 + count
        if vals[0] != ident:
            raise ValueError("Nonconsecutive LRAT additions")
        sep = vals.index(0)
        lits, hints = vals[1:sep], vals[sep+1:-1]
        if vals[-1] != 0 or any(h <= 0 or h >= ident for h in hints):
            raise ValueError("Expected positive RUP hints")
        data = (put(len(lits)) +
                "".join(put(2*abs(v) + (v < 0)) for v in lits) +
                put(len(hints)) + "".join(put(ident-h) for h in hints))
        buf.append(data)
        size += len(data)
        count += 1
        if size >= 2_000_000:
            parts.append("".join(buf))
            buf, size = [], 0
if buf:
    parts.append("".join(buf))
dest = args.project / "GrahamR/ParallelTrace"
dest.mkdir(parents=True, exist_ok=True)
for i, part in enumerate(parts):
    (dest / f"Part{i:02}.lean").write_text(
        f'namespace GrahamR.ParallelFinite\ndef tracePart{i:02} : String := "{part}"\n'
        "end GrahamR.ParallelFinite\n")
with (dest.parent / "ParallelTraceData.lean").open("w") as f:
    for i in range(len(parts)):
        f.write(f"import GrahamR.ParallelTrace.Part{i:02}\n")
    f.write("namespace GrahamR.ParallelFinite\n")
    f.write("def packedTrace : String := String.join [" +
            ",".join(f"tracePart{i:02}" for i in range(len(parts))) + "]\n")
    f.write(f"def traceCount : Nat := {count}\nend GrahamR.ParallelFinite\n")
print(f"Packed {count} additions in {len(parts)} files")
