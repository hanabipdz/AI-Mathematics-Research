# Graham upper bound — Lean R155

The default entry `Graham.lean` imports the complete proof of
`Graham.nstar_real_tower_bound`.

```lean
(Nstar : ℝ) < realTower 4 (151/10)
```

Here `realTower 0 x = x` and each successor exponentiates 2.
The final axiom audit is in `R155-AUDIT.log`.

## Restore and verify

Run `python3 restore.py` in this directory. The script verifies the base
archive and R155 overlay, restores the source project, and regenerates the
grouped LRAT modules from the included original certificate data.

Then enter `restored/GrahamLean` and run

```sh
lake update
lake exe cache get
lake build Graham
lake env lean Graham/MainAudit.lean
```

The build requires Lean 4.19.0 and mathlib v4.19.0. The finite certificate
checks are computationally intensive. The proof uses `native_decide` and its
axiom audit includes `Lean.ofReduceBool`.
