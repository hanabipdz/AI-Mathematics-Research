#!/usr/bin/env python3
"""Generate Q6 direction clauses, witnesses and DIMACS from binary vertices.

Outputs go to a directory supplied on the command line. Lean independently
checks the witness geometry and its correspondence with the clauses.
"""
from itertools import combinations, product
from pathlib import Path
import argparse

p = argparse.ArgumentParser()
p.add_argument("output", type=Path)
out = p.parse_args().output
out.mkdir(parents=True, exist_ok=True)
vertices = list(product((0, 1), repeat=6))

def index(v):
    return sum(b << (5-i) for i, b in enumerate(v))

def code(a, b):
    v = 0
    for x, y in zip(a, b):
        v = 3*v + (1 if x == y else 0 if x else 2)
    return v

def edge_id(a, b):
    return min(code(a, b), code(b, a)) + 1

groups = {}
for a, b in combinations(vertices, 2):
    key = tuple(x+y for x, y in zip(a, b))
    groups.setdefault(key, []).append((a, b))
witnesses = {}
for pairs in groups.values():
    for (a, b), (c, d) in combinations(pairs, 2):
        if len({a, b, c, d}) != 4:
            continue
        key = tuple(sorted({edge_id(x, y) for x, y in combinations((a,b,c,d), 2)}))
        witnesses.setdefault(key, tuple(map(index, (a,b,c,d))))
keys = sorted(witnesses)

with (out / "ParallelFiniteData.lean").open("w") as f:
    f.write("import Graham.LRATSupport\nnamespace GrahamR.ParallelFinite\n")
    f.write("def codes : List (List ℕ) := [\n")
    f.write(",\n".join("  [" + ",".join(map(str, k)) + "]" for k in keys))
    f.write("\n]\nend GrahamR.ParallelFinite\n")
with (out / "ParallelWitnessData.lean").open("w") as f:
    f.write("import GrahamR.ParallelFiniteData\nnamespace GrahamR.ParallelFinite\n")
    f.write("def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [\n")
    f.write(",\n".join("  (" + ",".join(map(str,witnesses[k])) + ")" for k in keys))
    f.write("\n]\nend GrahamR.ParallelFinite\n")
with (out / "parallel-q6.cnf").open("w") as f:
    f.write(f"p cnf 364 {2*len(keys)+3}\n")
    for k in keys:
        for sign in (1, -1):
            f.write(" ".join(str(sign*v) for v in k) + " 0\n")
    for i in range(3):
        axis = tuple(int(j == i) for j in range(6))
        f.write(f"-{edge_id(vertices[0], axis)} 0\n")
print(f"{len(keys)} rectangle clauses, {len(keys)} witnesses")
