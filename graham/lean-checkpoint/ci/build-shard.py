#!/usr/bin/env python3
"""Compile a shard of the R155 Lean dependency graph using Lean itself."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os, re, subprocess, sys, tarfile, time

root = Path.cwd()
out = root / ".lake/build/lib/lean"
out.mkdir(parents=True, exist_ok=True)
mode = sys.argv[1]
shards = 13
root_module = "Graham/MainAudit.lean"
deps = {}
def visit(p):
    if p in deps:
        return
    with (root / p).open("rb") as f:
        source = f.read(65536).decode("utf-8", errors="replace")
    imports = set()
    for line in re.findall(r"^import (.+)$", source, re.M):
        imports.update(x.replace(".", "/") + ".lean" for x in line.split()
                       if x == "Graham" or x.startswith("Graham."))
    deps[p] = imports
    for dep in imports:
        visit(dep)
visit(root_module)

if mode == "shard":
    index = int(sys.argv[2])
    if not 0 <= index < shards:
        raise ValueError("invalid shard")
    groups = ("StatsFastData", "CoverFastData", "LRATFastData",
              "PolicyCertData", "SemanticBatch")
    targets = []
    for group in groups:
        members = sorted(p for p in deps if p.startswith("Graham/" + group + "/"))
        targets.extend(p for i, p in enumerate(members) if i % shards == index)
    wanted = set()
    def include(p):
        if p not in wanted:
            wanted.add(p)
            for dep in deps[p]:
                include(dep)
    for p in targets:
        include(p)
elif mode == "final":
    wanted = set(deps) - {root_module}
else:
    raise ValueError("invalid mode")

def olean(p):
    return out / Path(p).with_suffix(".olean")
done = {p for p in wanted if olean(p).is_file()}
running = {}
start = time.monotonic()
def compile_one(p):
    dest = olean(p)
    dest.parent.mkdir(parents=True, exist_ok=True)
    log = root / ".shard-logs" / (p.replace("/", "_") + ".log")
    log.parent.mkdir(exist_ok=True)
    with log.open("w") as f:
        rc = subprocess.run(["lean", "-j", "1", "-s", "65536", "-o", str(dest), p],
                            stdout=f, stderr=subprocess.STDOUT).returncode
    if rc:
        dest.unlink(missing_ok=True)
        print(log.read_text()[-5000:], flush=True)
        raise RuntimeError("Lean failed: " + p)
    return p
print(f"{mode}: {len(wanted)} modules, {len(done)} reused", flush=True)
with ThreadPoolExecutor(max_workers=2) as pool:
    while done != wanted:
        busy = set(running.values())
        ready = sorted((p for p in wanted - done - busy if deps[p] <= done),
                       key=lambda p: (root.joinpath(p).stat().st_size > 8000000,
                                      root.joinpath(p).stat().st_size))
        for p in ready:
            if len(running) >= 2:
                break
            if root.joinpath(p).stat().st_size > 8000000 and any(
                    root.joinpath(q).stat().st_size > 8000000 for q in running.values()):
                continue
            running[pool.submit(compile_one, p)] = p
        if not running:
            raise RuntimeError("dependency graph is incomplete")
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in finished:
            p = future.result()
            del running[future]
            done.add(p)
            print(f"{len(done)}/{len(wanted)} {time.monotonic()-start:.0f}s {p}", flush=True)
if mode == "shard":
    with tarfile.open(f"part-{index}.tar", "w") as archive:
        for p in sorted(wanted):
            f = olean(p)
            archive.add(f, arcname=str(f.relative_to(root)), recursive=False)
else:
    result = subprocess.run(["lean", "-j", "1", "-s", "65536", root_module],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    (root / "final-audit.log").write_text(result.stdout)
    if result.returncode or "sorryAx" in result.stdout or "error:" in result.stdout:
        raise SystemExit(1)
    if "nstar_real_tower_bound" not in result.stdout:
        raise RuntimeError("missing theorem audit")
