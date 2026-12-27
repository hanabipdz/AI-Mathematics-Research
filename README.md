# AI Mathematics Research

**AI research attribution: OpenAI (ChatGPT), DeepSeek, and Kimi**  
**Snapshot:** December 27, 2026

This independent, user-directed collection presents selected mathematical research developed with ChatGPT, DeepSeek, and Kimi. OpenAI (ChatGPT) produced the initial research notes and V11 candidate formalization; DeepSeek and Kimi contributed to the Lean 4 formalization, proof repair, and verification of the weak tree(3) exact-value theorem in [`tree3/lean/`](tree3/lean/README.md). The attribution identifies AI systems used to assist the work; it does not imply that OpenAI, DeepSeek, or Kimi has authored, reviewed, endorsed, or officially published these results. No institutional affiliation is listed.

## Research topics

| Topic | Documents | Status |
| --- | --- | --- |
| TREE(3) | [Lower-bound construction](tree3/lower-bound.md), [Upper-bound method](tree3/upper-bound.md) | Research-draft bounds, not an exact evaluation; full independent verification pending |
| Weak tree(3) | [Exact-value research](tree3/weak-tree3-exact.md), [Lean 4 formalization](tree3/lean/README.md) | Exact value 844,424,930,131,960 formalized in Lean 4; see the [verification log](tree3/lean/verification.log) |
| Erdős Problem #583 | [Core reductions and proofs](erdos-583/core-reductions.md), [Research directions and limitations](erdos-583/research-status.md) | Gallai's path decomposition conjecture remains unresolved in this collection |

The weak unlabelled tree function `tree(n)` is distinct from the three-label function `TREE(3)`. The separate exact-value research note concerns the weak function; it is also used as an auxiliary growth function in the TREE(3) lower-bound construction. No result about the former is presented as an exact value of the latter.

## Reading and verification

- The documents are an English selection and reconstruction from the November 27 and December 25, 2026 research manuscripts, not a complete translation of every historical research log.
- Statements labelled **draft claim** require the corresponding complete technical argument and independent verification before citation as established results.
- The elementary graph identities include proofs; application of external theorems and the longer ordinal constructions still requires auditing. Reported historical computations have not been rerun for this release.
- The weak tree(3) exact-value result is accompanied by a Lean 4 formalization in [`tree3/lean/`](tree3/lean/README.md); see its README and verification log for the theorem statement, build instructions, and axiom audit. No peer review is claimed. No repository-wide license has been assigned pending the owner's decision.

## References

Bibliographic links and distinctions between known results, AI-generated derivations, and open targets appear in the individual notes.
