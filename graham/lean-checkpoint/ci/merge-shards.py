#!/usr/bin/env python3
from pathlib import Path
import tarfile

parts = sorted(Path("parts").rglob("part-*.tar"))
if len(parts) != 13:
    raise SystemExit(f"Expected 13 shards, found {len(parts)}")
for part in parts:
    with tarfile.open(part) as archive:
        for item in archive:
            path = Path(item.name)
            if (path.is_absolute() or ".." in path.parts or not item.isfile()
                    or not item.name.startswith(".lake/build/lib/lean/Graham")
                    or path.suffix != ".olean"):
                raise SystemExit(f"Invalid shard member {item.name}")
            # Each shard was compiled from the same checkout and toolchain.
            if not path.exists():
                archive.extract(item, path=".", filter="data")
    print("Merged", part, flush=True)
