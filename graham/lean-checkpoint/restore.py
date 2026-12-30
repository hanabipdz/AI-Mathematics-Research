#!/usr/bin/env python3
"""Verify and restore the complete Lean source archive."""
from pathlib import Path
import hashlib
import zipfile
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
parts = sorted((root / "source-parts").glob("GrahamLean-source.zip.part*"))
if not parts:
    raise SystemExit("No archive parts found")
expected = {}
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    expected[name.strip()] = digest
archive = root / "GrahamLean-source.zip"
digest = hashlib.sha256()
with archive.open("wb") as out:
    for part in parts:
        data = part.read_bytes()
        name = part.relative_to(root).as_posix()
        if hashlib.sha256(data).hexdigest() != expected.get(name):
            raise SystemExit(f"Checksum mismatch: {name}")
        digest.update(data)
        out.write(data)
if digest.hexdigest() != (root / "ARCHIVE_SHA256").read_text().strip():
    raise SystemExit("Archive checksum mismatch")
destination = root / "restored"
if destination.exists():
    raise SystemExit("restored already exists; move it before restoring")
with zipfile.ZipFile(archive) as z:
    for entry in z.infolist():
        path = (destination / entry.filename).resolve()
        if not path.is_relative_to(destination.resolve()):
            raise SystemExit("Unsafe archive path")
    z.extractall(destination)
project = destination / "GrahamLean"
for name in ("PhysicalSlices.lean", "PhysicalAudit.lean"):
    shutil.copy2(root / "Graham" / name, project / "Graham" / name)
for name in ("README.md", "PROGRESS-20261229-R152.md", "AXIOMS-PHYSICAL-R152.log"):
    shutil.copy2(root / name, project / name)
overlay = root / "continuation-r155.zip"
if hashlib.sha256(overlay.read_bytes()).hexdigest() != (root / "R155_SHA256").read_text().strip():
    raise SystemExit("R155 overlay checksum mismatch")
with zipfile.ZipFile(overlay) as z:
    for entry in z.infolist():
        if not (project / entry.filename).resolve().is_relative_to(project.resolve()):
            raise SystemExit("Unsafe overlay path")
    z.extractall(project)
subprocess.run([sys.executable, str(project / "generate_lrat_fast.py")], check=True)
for src, dest in (("TowerFacts.lean", "Graham/TowerFacts.lean"),
                  ("FinalR156.lean", "Graham/FinalR156.lean"),
                  ("Graham.lean", "Graham.lean"),
                  ("MainAudit.lean", "Graham/MainAudit.lean"),
                  ("README.md", "README-R156.md")):
    shutil.copy2(root / "R156" / src, project / dest)
print(f"Restored R156 project to {project}")
