#!/usr/bin/env python3
"""Build the parallel-edge proof and its local imports in dependency order.

Run from the project root after `lake update` and `lake exe cache get`.
Use --rebuild to ignore existing local .olean files.
"""
from pathlib import Path
import argparse
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--rebuild", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
out = root / ".lake/build/lib/lean"
seen = set()
active = set()

def build(module):
    if module in seen:
        return
    if module in active:
        raise RuntimeError(f"Import cycle at {module}")
    active.add(module)
    src = root / (module.replace(".", "/") + ".lean")
    deps = []
    for line in src.read_text().splitlines():
        if line.startswith("import "):
            deps.extend(x for x in line[7:].split()
                        if x.startswith(("Graham.", "GrahamR.")))
    for dep in deps:
        build(dep)
    target = out / (module.replace(".", "/") + ".olean")
    dep_times = [src.stat().st_mtime]
    dep_times += [(out / (d.replace(".", "/") + ".olean")).stat().st_mtime for d in deps]
    if args.rebuild or not target.exists() or target.stat().st_mtime < max(dep_times):
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"Building {module}", flush=True)
        subprocess.run(["lake", "env", "lean", "-s", "65536", "-j", "1",
                        "-o", str(target), str(src.relative_to(root))],
                       cwd=root, check=True)
    active.remove(module)
    seen.add(module)

build("GrahamR.ParallelUpperBound")
print(f"Checked {len(seen)} local modules.", flush=True)
