#!/usr/bin/env python3
"""Restore the checked LRAT certificate and the Lean sources into GrahamLean."""
from pathlib import Path
import gzip, hashlib, shutil, sys
root = Path(__file__).resolve().parent
project = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else None
if project is None or not (project / "Graham" / "Geometry.lean").exists():
    raise SystemExit("Usage: python3 restore-seed.py /path/to/restored/GrahamLean")
parts = sorted((root / "cert-parts").glob("seed.gz.part*"))
if len(parts) != 30:
    raise SystemExit("Missing certificate parts")
compressed = b"".join(p.read_bytes() for p in parts)
if hashlib.sha256(compressed).hexdigest() != "ecf4c682408509811df3de40cc6ff9b338c7e5dfbcab5091da8b6e374302f182":
    raise SystemExit("Compressed certificate checksum mismatch")
trace = gzip.decompress(compressed)
if hashlib.sha256(trace).hexdigest() != "5000f66806aa562e224724a2949118a040e200c8ef3b12e28d75a6e84fe3f316":
    raise SystemExit("Certificate checksum mismatch")
for src in root.glob("Furukawa*.lean"):
    shutil.copy2(src, project / "Graham" / src.name)
(project / "Graham" / "SeedSorted.lrat").write_bytes(trace)
print("Restored the Furukawa seed proof to", project)
