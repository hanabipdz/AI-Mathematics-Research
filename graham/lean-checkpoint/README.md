# Graham's problem — Lean research checkpoint

This project formalizes the upper bound for a monochromatic coplanar quadruple
of vertices of the hypercube. The target in `Graham.nstar_real_tower_bound` is
N* < E3(34952) < E4(15.1), with E0(x) = x and E(k+1)(x) = 2^Ek(x).

**Status: incomplete.** The main theorem still depends on `sorryAx`.
The source is a research checkpoint and must not be cited as a completed Lean
proof. See `PROGRESS-20261229-R152.md` for the remaining obligations.

## Build

The project pins Lean 4.19.0 and mathlib v4.19.0. With elan and git installed,
run the following from the project directory.

    lake update
    lake exe cache get
    lake build Graham.AllCover
    lake build Graham
    lake build Graham.CellAssembly Graham.GeometricProfiles Graham.ProjectionEvaluation Graham.IncidentEdges Graham.PolicyProof
    lake env lean Graham/Audit.lean
    lake env lean Graham/ProgressAudit.lean

The R152 overlay adds the physical slice construction. After restoration run

    lake build Graham.PhysicalSlices
    lake env lean Graham/PhysicalAudit.lean

The generated certificate modules are large and require substantial disk
space and memory. Some proofs use `native_decide`, so `Lean.ofReduceBool`
may appear in the axiom audit. The main theorem's audit currently also
contains `sorryAx`.

## Sources

The generated Lean data are included. The original research bundle and
transcription scripts are in `Source/` and `tools/`. Rebuilding the data
is unnecessary for a normal Lean build. Some transcription tools require
a C++ compiler.

This repository checkpoint includes a browsable copy of the smaller Lean
modules. The split source archive contains the complete project, including
the large certificate modules. Run `python3 restore.py` in the checkpoint
directory to reconstruct the project under `restored/GrahamLean/`.

The split archive is the R151 base. The restoration script also installs the
R152 source and documentation from this directory.
