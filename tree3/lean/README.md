# Weak tree(3) Lean formalization

**AI research attribution:** OpenAI (ChatGPT), DeepSeek, and Kimi.  
**Formalized theorem:** `WeakTree3.weak_tree3_exact : WeakTree3.ClaimedValue 844424930131960`.  
**Target value:** `3 * 2^48 - 8 = 844424930131960`.

This directory contains a complete Lean 4 formalization of the exact value of
the weak unlabelled tree function `tree(3)`. The lower bound is the symbolic
construction from Mark Giroux's lower-bound argument; the upper bound combines
all V11 case reductions with complete proofs of the four formerly open opening
bounds:

- `WeakTree3.Path3Case.firstBound_path3 : FirstBound (.path 3)`
- `WeakTree3.F111Case.firstBound_f111 : FirstBound (.fork 1 1 1)`
- `WeakTree3.starPairBound_f022 : StarPairBound (.fork 0 2 2)`
- `WeakTree3.starForkThirdBound_f122 : StarForkThirdBound .f122`

The unconditional theorem is in `Tree3Final.lean`:

```lean
theorem weak_tree3_exact : ClaimedValue 844424930131960
```

It uses the existing reduced-opening theorem `exact_of_v11_four_remaining`,
the four proofs above, and the symbolic lower construction `weakTree3_lower`.
The definitions of `RootedTree`, `Ancestor`, `IsLCA`, `Embeds`,
`BadSequence`, `HasBadSequence`, and `ClaimedValue` in `Tree3Target.lean` are
preserved unchanged.

## Toolchain and dependencies

- Lean: `leanprover/lean4:v4.37.1` (`lean-toolchain`)
- Mathlib: `v4.37.1` (`lakefile.toml`, `lake-manifest.json`)

The verification was performed with Lean 4.37.1 and the matching Mathlib
revision pinned in `lake-manifest.json`. The source has no `sorry`, `admit`,
or project-specific axioms. The only non-standard axioms reported by the audit
are Lean's standard `native_decide` auxiliary axioms for the finite numerical
certificate checks; `propext`, `Classical.choice`, and `Quot.sound` are the
other reported axioms. See `verification.log` for the exact audit output.

## Build and audit

From a compatible Mathlib Lake project containing these sources, either run

```bash
bash build.sh
```

or use Lake with the included configuration:

```bash
lake build Tree3Final
lake env lean Tree3Audit.lean
```

`build.sh` compiles the 95 modules in dependency order and then checks
`Tree3Audit.lean`. `Tree3Audit.lean` prints the axioms of
`WeakTree3.weak_tree3_exact`, the four opening bounds, and
`WeakTree3.weakTree3_lower`.

The finite certificates `row_I` through `row_IV` and the terminal
certificates are checked by `native_decide` in `Tree3Certificates.lean` and
`Tree3TerminalCertificates.lean`. The certificate generator
`generate_terminal_certificates.py` (with `check.py`) is included for
reproducibility of the terminal certificates.

## New modules for the four openings

- `Tree3Path3Bound.lean`: `FirstBound (.path 3)`.
- `Tree3F111Bound.lean`: `FirstBound (.fork 1 1 1)`.
- `Tree3F022*.lean`: `StarPairBound (.fork 0 2 2)`, using the comb-word
  reduction, tag/level reflection for the `101`, `110`, `011` patterns, and
  the existing Mixed certificates.
- `Tree3F122Norm.lean`, `Tree3F122Embed.lean`, `Tree3F122Cross.lean`,
  `Tree3F122Controlled.lean`, `Tree3F122Bound.lean`: `StarForkThirdBound
  .f122`. The normalization maps `Thin122.Code` to normal `Terminal.Code`
  with exact cost and embedding-reflecting order. The controlled-code
  arithmetic bound for budget baseline 7 is proved by a mixture of a
  colored-descent bound for the plain case, shifted Mixed-certificate
  encodings for the one-cherry cases (rows III-4a and III-4b), and the
  two-cherry case reducing to the normal `y = 0` tail bound.
- `Tree3Final.lean`: unconditional `weak_tree3_exact`.
- `Tree3Audit.lean`: axiom audit including the four bounds and the final
  theorem.

## Attribution

OpenAI (ChatGPT) produced the initial research notes and the V11 candidate
formalization. DeepSeek and Kimi contributed to the Lean 4 formalization,
proof repair, completion of the four remaining opening bounds, and final
verification. These attributions identify AI systems used to assist the work;
they do not imply endorsement or institutional affiliation.

The weak unlabelled `tree(3)` formalized here is distinct from the
three-label `TREE(3)` function. The lower bound is due to Mark Giroux; the
matching upper bound was the research objective of the accompanying notes.
