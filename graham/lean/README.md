# Graham geometric Ramsey audit: partial Lean 4 formalization

**AI research attribution:** OpenAI (ChatGPT), DeepSeek, and Kimi.
**Tools:** Lean `4.37.1`, Mathlib `v4.37.1` (pinned in `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).

This directory contains a partial Lean 4 formalization of the independently
audited material in [`../upper-bound.md`](../upper-bound.md). It is deliberately
scoped to the statements that can be machine-checked without the unreleased
RUP/certificate package:

- `GrahamDefs.lean`: the binary cube `Q n = Fin n → Bool`, Euclidean
  coordinate embedding, an affine-dependence definition of `Coplanar4`,
  symmetric edge colourings, monochromatic coplanar `K₄`, and the predicate
  `ForcesMono n`.
- `GrahamGeometry.lean`: `rectangle_coplanar`, proving that toggling two
  disjoint-coordinate subsets of a cube vertex gives four coplanar vertices
  (the parallelogram/rectangle core of the direction-colouring reduction).
- `GrahamArithmetic.lean`:
  - iterated exponentiation `E k x` and power tower `tower2`;
  - exact identities/inequalities `E 4 65536 = tower2 8`,
    `tower2 7 < E 4 126 < E 4 65536`;
  - exact audited integer constants and inequalities `M`, `A2`, `A3`,
    `Urecord < 2^154`, `dmax * Hmax > Kbound`, `pThree`, and
    `2*pThree+6 < 2^126`;
  - the tail-block recurrence `recS`/`Zval`, proved bounds
    `Zval 179 4 4 ≤ E 4 364` (four-tail arithmetic) and
    `Zval pThree 3 3 < E 4 126` (three-tail arithmetic).
- `GrahamFinite.lean`: finite-model variable/clause count identities
  `121 + 16·27 = 553`, `121 + 13·27 = 472`, `121 + 64·9 = 697`,
  `4728 + 162 + 5 = 4895`, `5484 + 126 + 5 = 5615`, plus the combined
  audited arithmetic theorem.
- `GrahamModelData.lean`, `GrahamTwoTail.lean`: the reconstructed
  `5615`-clause two-tail-block CNF and an explicit `697`-variable satisfying
  assignment, machine-checked in Lean by `twoTailModelSat_true : ... = true`,
  `twoTailClauseCount`, and `twoTailVariableCount`.
- `GrahamAudit.lean`: prints the axioms of the main formalized results.

## What is not formalized

The full implication from the finite SAT/enumeration obligations to
`Graham.ForcesMono (Graham.E 4 126)` is **not** formalized here. In particular:

- the reported RUP step counts are not checked;
- the 4D/5D extension counts `d_G`, `H_G`, `K`, `A_3` and the certificate
  package are not available in this repository;
- the multi-block grid-selection/compatibility proof is not yet formalized in
  Lean.

Accordingly, the proposed bound `N* < E_4(126)` remains conditional on the
unreleased package and on future completion of the Lean proof of the
combinatorial reduction. No `sorry`, `admit`, or project axioms are used in
the Lean files here. The audit reports only `propext`, `Classical.choice`,
`Quot.sound` and Lean's standard `native_decide` auxiliary axioms for the
exact numerical checks and the explicit two-tail CNF witness.

## Build and audit

From a compatible Mathlib Lake project:

```bash
bash build.sh
```

or

```bash
lake env lean GrahamAudit.lean
```

The independent Python audit (requiring `python-sat`) is in
[`../audit_checks.py`](../audit_checks.py) with output in
[`../audit_checks.log`](../audit_checks.log). It checks the exact integer
arithmetic and reconstructs the finite SAT models: the 5D `3:2` exclusion,
the three unsatisfiable unit-pattern instances of the six-dimensional
two-slice model, and the satisfiable `5615`-clause two-tail-block model.
