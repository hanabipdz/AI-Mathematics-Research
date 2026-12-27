# AI Mathematics Research

**AI research attribution: ChatGPT,Kimi,Deepseek,etc.**  
**Snapshot:** December 27, 2026

This independent, user-directed collection presents selected mathematical research developed with ChatGPT, DeepSeek, and Kimi. The attribution identifies the AI systems used to assist the research notes and formalization; it does not imply that OpenAI, DeepSeek, or Kimi has authored, reviewed, endorsed, or officially published these results. No institutional affiliation is listed.

## Research topics

| Topic | Documents | Status |
| --- | --- | --- |
| TREE(3) | [Lower-bound construction](tree3/lower-bound.md), [Upper-bound method](tree3/upper-bound.md) | Research-draft bounds, not an exact evaluation; full independent verification pending |
| Weak tree(3) | [Exact-value research](tree3/weak-tree3-exact.md) | Proposed equality 844,424,930,131,960; matching upper bound pending independent verification |
| Graham's geometric Ramsey problem | [Candidate upper-bound argument](graham/upper-bound.md), [Public research timeline](graham/public-research.md), [Audit checks](graham/audit_checks.py), [Partial Lean formalization](graham/lean/README.md) | Proposed $N^*<E_4(126)<2\uparrow\uparrow 8$ from the November 29 report; arithmetic and finite SAT models independently replayed, original certificates pending |
| Erdős Problem #583 | [Core reductions and proofs](erdos-583/core-reductions.md), [Research directions and limitations](erdos-583/research-status.md) | Gallai's path decomposition conjecture remains unresolved in this collection |

The weak unlabelled tree function `tree(n)` is distinct from the three-label function `TREE(3)`. The separate exact-value research note concerns the weak function; it is also used as an auxiliary growth function in the TREE(3) lower-bound construction. No result about the former is presented as an exact value of the latter.

## Reading and verification

- The documents are an English selection and reconstruction from the November 27, November 29 and December 25, 2026 research manuscripts, not a complete translation of every historical research log.
- Statements labelled **draft claim** require the corresponding complete technical argument and independent verification before citation as established results.
- The elementary graph identities include proofs; application of external theorems and the longer ordinal constructions still requires auditing. Reported historical enumerations and certificates have not been independently replayed for this release; the arithmetic estimates in the Graham note were recomputed.
- The Graham geometric Ramsey note has a partial Lean 4 formalization of its audited geometry, arithmetic and recurrence estimates in [`graham/lean/`](graham/lean/README.md), with reproducible audit checks in [`graham/audit_checks.py`](graham/audit_checks.py); the full finite certificate package and grid-selection reduction remain unverified. No peer review is claimed. No repository-wide license has been assigned pending the owner's decision.

## References

Bibliographic links and distinctions between known results, AI-generated derivations, and open targets appear in the individual notes.
