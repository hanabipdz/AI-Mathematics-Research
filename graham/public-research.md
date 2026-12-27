# Public research on Graham's geometric Ramsey problem

**AI research attribution:** OpenAI (ChatGPT), DeepSeek, and Kimi  
**Literature and repository check:** December 27, 2026  
**Independent audit of the companion note:** December 27, 2026

This note concerns the least dimension $N^*$ of a binary hypercube in which every red-blue colouring of all pairs of cube vertices contains a monochromatic coplanar $K_4$. It distinguishes bounds for $N^*$, counts of avoiding colourings, related Ramsey problems, and definitions of the fixed large number $g_{64}$.

## 1. Direct published results and preprints

| Date | Work | Result |
| --- | --- | --- |
| 1971 | Graham and Rothschild, [Ramsey's theorem for n-parameter sets](https://doi.org/10.1090/S0002-9947-1971-0284352-8) | Original upper bound given by seven iterations of $F(m)=2\uparrow^m3$ starting at 12; lower bound 6. |
| 2003 | Exoo, [A Euclidean Ramsey problem](https://doi.org/10.1007/s00454-002-0780-5) | $N^*\ge11$. |
| November 6, 2008 | Barkley, [Improved lower bound on an Euclidean Ramsey problem](https://arxiv.org/abs/0811.1055) | $N^*\ge13$. |
| April 25, 2013 (arXiv submission); November 2014 (journal publication) | Lavrov, Lee and Mackey, [arXiv:1304.6910](https://arxiv.org/abs/1304.6910), [European Journal of Combinatorics](https://doi.org/10.1016/j.ejc.2014.06.003) | $N^*<2\uparrow\uparrow\uparrow6$, via a tic-tac-toe / Hales–Jewett reduction. |
| May 14, 2019 (initial submission); April 12, 2020 (revision) | Lipka, [Further improving of upper bound on a geometric Ramsey problem](https://arxiv.org/abs/1905.05617) | $N^*<2\uparrow\uparrow\uparrow5$, improving the previous estimates. |
| December 8, 2026 (initial submission); December 12, 2026 (revision) | Furukawa, [On the geometric Ramsey problem of Graham and Rothschild](https://arxiv.org/abs/2612.14694) | $N^*<2\uparrow\uparrow16$ in the introduction and Appendix estimate; the stated theorem guarantees a monochromatic planar clique at dimension $2\uparrow\uparrow16$. |

The Furukawa preprint uses the 6-cube parallel-edge lemma of Lavrov–Lee–Mackey. Each 12-element set of coordinates defines an affine copy of the six-dimensional cube; its induced complete-graph edge colouring is one of $2^{2016}$ possibilities. A homogeneous set of 13 coordinates, supplied by a 12-uniform multicolour Ramsey bound, forces consistency for parallel edges. The Appendix bounds $r_{12}(13,2^{2016})$ by a power tower of height 16. This is the smallest external publicly accessible upper bound located in the December 27 search. Its peer-review status was not established.

Dates for arXiv are the original submission and revision dates shown by the archive, not an assertion of the exact public-indexing time.

## 2. Relevant GitHub projects and public records

Dates below use UTC as recorded by the sources; for Beijing time add eight hours. A Git commit date establishes a recorded repository history, not necessarily the exact moment a previously private repository became public.

### Local-Graham

- [Repository](https://github.com/armandofln/Local-Graham); [initial commit](https://github.com/armandofln/Local-Graham/commit/8608a9d6aeea67c85599bf63fbcdf514b48d7106): June 11, 2019, 06:34:50 UTC.
- [Most recent commit located](https://github.com/armandofln/Local-Graham/commit/28e4512ae55e53caa04a4decc6b2ecbf626e8c02): November 15, 2026, 21:26:47 UTC (November 16 in Beijing).
- A C program uses local search to construct avoiding colourings for dimensions 2 through 7. The README explicitly presents it as educational reproduction, not a new extremal bound. It does not establish a stronger upper bound on $N^*$.

### OEIS A324018 and Open Math Agents

- [OEIS A324018](https://oeis.org/A324018), Davis Smith, August 20, 2019, counts the red-blue edge colourings $a(n)$ of the complete graph on $Q_n$ that avoid monochromatic coplanar $K_4$'s. The sequence begins $1,2,62,182596118$ for $n=0,1,2,3$; $N^*$ is the first index with count zero.
- [Open Math Agents PR #76752](https://github.com/lefttosolve2/open-math-agents/pull/76752): opened November 29, 2026, 09:02:16 UTC and merged at 14:21:25 UTC. The PR identifies Claude Code and Claude Opus 5.5 and reports successful local Lean compilation using the standard axioms.
- [Public review issue #185417](https://github.com/lefttosolve2/open-math-agents/issues/185417): December 2, 2026, 21:30:42 UTC (December 3 in Beijing). The reviewer likewise discloses AI assistance; the review checked the inclusion-exclusion argument but did not recompile the proof.

For $n\ge3$, let $m=\binom{2^n}{2}$. The PR proves the earlier OEIS counting conjecture

$$a(n)<31(2^{m-5}-2^{m-10})=3844\cdot2^{m-12}.$$

Two edge-disjoint coplanar faces give the inclusion-exclusion upper bound; a third face witnesses strictness. This is directly about avoiding colourings, but it does not force $a(n)=0$ at a new dimension and is therefore not an improvement of $N^*$.

### Googology Lean catalogue

- [Repository](https://github.com/yhay81/googology), created November 30, 2026, 03:28:18 UTC.
- [Commit registering the cube Ramsey definitions and bounds](https://github.com/yhay81/googology/commit/4f65b09f728f92059b869733bc7182db7d8b90b8): November 30, 2026, 15:54:49 UTC.
- [CubeRamsey.lean](https://github.com/yhay81/googology/blob/0a47fb509bac3ad6615036e617fc99ce0d92b739/Googology/Catalog/CubeRamsey.lean) defines the minimal dimension and performs arithmetic comparisons of known bound expressions.
- [PaperBounds.lean](https://github.com/yhay81/googology/blob/0a47fb509bac3ad6615036e617fc99ce0d92b739/Googology/Claims/PaperBounds.lean) still has `sorry` for direct historical $N^*$ bounds; the [open-comparison catalogue](https://googology.org/open/) distinguishes these recorded claims from kernel-proved comparisons.

This is useful infrastructure, not a new proof of a stronger dimension bound.

### Graham–Rothschild Ramsey Bridge

- [Repository](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge); [initial release commit](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge/commit/e3c69c5d13f9375677a925344009a0c6ba3362dc): December 19, 2026, 21:00:43 UTC (December 20 in Beijing). [Latest README correction](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge/commit/7162e737386bdc4614889149458f019c847f2d94): December 25, 2026, 05:28:11 UTC.
- The repository describes a 12-module Lean 4 development and 19 standalone DRUP certificates covering parameter words, Sidon/Golomb relations, Folkman walls and 3-uniform hypergraph Ramsey bounds. These claims were not independently replayed in this survey.
- These are related combinatorial Ramsey problems, but no transfer giving a stronger upper bound for the original binary-cube coplanar-clique dimension was located.

### Formalizations of the fixed large integer

[MatthiasHu/grahams-number-in-proof-assistants](https://github.com/MatthiasHu/grahams-number-in-proof-assistants), repository created September 25, 2023, has earlier imported commit history from June 9, 2022. [SakuraEntropia/Googology-Lean](https://github.com/SakuraEntropia/Googology-Lean), first commit May 8, 2026, defines Graham's large number. Such formalizations of $g_{64}$ should not be confused with a smaller bound for $N^*$.

## 3. Comparison with the November 29 internal research

The AI-generated round-9 manuscript dated November 29, 2026 proposes

$$N^*<E_4(126),\qquad E_0(x)=x,\quad E_{i+1}(x)=2^{E_i(x)},$$

so that

$$2\uparrow\uparrow7<E_4(126)<2\uparrow\uparrow8<2\uparrow\uparrow16.$$

The dated manuscript predates the December 8 Furukawa submission; the earlier manuscript's date alone is not evidence of public priority. The proof strategy uses three shared tail blocks, a grid selection and a finite SAT-derived obstruction requiring only restricted cross-slice profile consistency, rather than full parallel-edge consistency throughout the six-dimensional configuration.

Searches of arXiv, GitHub repository/commit/issue/code records, OEIS and public formalization catalogues did not identify a previously published proof of this proposed bound or the same specific three-tail-block method. Search coverage is necessarily incomplete. The argument is documented in [the companion research note](upper-bound.md). An independent audit on December 27, 2026 recomputed the displayed exact arithmetic and reconstructed the finite SAT models: the finite six-dimensional two-slice obstruction and the two-tail-block satisfiability witness were confirmed, and several ambiguous formulations in the companion note were corrected. The original RUP step counts, the 4D/5D extension enumerations and the unreleased certificate package still require independent replay. Reproducible checks are in [`audit_checks.py`](audit_checks.py), and a partial Lean 4 formalization of the audited geometry/arithmetic components (including the explicit two-tail-block CNF witness) is in [`lean/`](lean/README.md). Until then the proposed bound is a candidate improvement, not a certified record.

The known lower bound remains $13$; neither the public works examined here nor the candidate upper bound determines $N^*$ exactly.

[Return to the research index](../README.md).
