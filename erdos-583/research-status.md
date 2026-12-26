# Erdős Problem #583: Research directions and open gaps

**AI research attribution: OpenAI (ChatGPT)**  
**Source:** December 25, 2026 consolidated report  
**Status:** Research map. Historical claims are provisional; Gallai's conjecture remains unresolved in this work.

Read [Core reductions](core-reductions.md) first. All minimality arguments require their stated induction order and graph class.

## Route I: ordinary minimal counterexamples

Take a counterexample minimizing vertex count and then edge count. For a nonbridge edge $uv$, $p(G-uv)=c(n)$ and $p(G)=c(n)+1$: minimality bounds the deleted graph, and if one path slot were free the edge could be a singleton. In any optimal decomposition of $G-uv$ every path ending at $u$ must contain $v$ (and conversely), otherwise extending the path contradicts minimality. A path joining two leaves may be removed together with those leaves if the residual graph is connected, using $c(n-2)+1=c(n)$.

Historical reductions R396–R431 constrain odd-order minimal counterexamples to 2-connected graphs of minimum degree at least five. The degree-five-neighbourhood analysis reports that missing edges among its five neighbours are pairwise intersecting. Such a family is contained in a star or a triangle: select two incident edges $ab,ac$; any edge avoiding $a$ must be $bc$, after which every other edge must meet all three. The pairwise-intersection hypothesis itself is a historical claim requiring audit.

Other branches concern even cores, cliques, cut vertices, bridges, and cycle rank. Historical A and B2 cases (even cliques with at most one or exactly two high external-degree vertices) were reported closed subject to their audit conditions. B3, B4 and the $K_4$-free C branch remain open. Old unconditional no-cut-vertex assertions must not be used.

## Route II, Task I: even root and four-edge cuts

By the universal equivalence it is enough to prove the rooted condition R in odd order. For odd-order lexicographically minimal failures, R818–R820 report 2-connectivity, minimum degree at least four and edge connectivity at least four. These reductions are inherited, not independently reproved here; the degree-five bound of Route I cannot simply be transferred.

For a cut between connected shores of orders $x,y$ with $m\ge2$ crossing edges, let $d_X,d_Y$ equal the crossing-edge count minus the number of distinct crossing endpoints on each side. The R815 auxiliary construction reports the sufficient path budget
$$\begin{cases}
c(x+2+d_X)+c(y+1+d_Y)-2,&m\text{ even},\\
c(x+1+d_X)+c(y+2+d_Y)-2,&m\text{ odd}.
\end{cases}$$
Both auxiliary graphs must be strictly smaller and satisfy the induction hypotheses. The restoration must preserve simple paths and original root endpoints.

Unresolved four-edge cut profiles include singleton shores, $(1,1)$ with even root shore, and $(1,2),(2,1),(2,2)$ on sufficiently large shores. In the $(1,1)$ case, $x=2a,y=2b+1$ gives $c(x+3)+c(y+2)-2=a+b+2$, exceeding the target by one; $x=2a+1,y=2b$ yields the desired $a+b+1$. This is a method gap, not a path-number lower bound.

## The even-core incidence forest

Let $W$ be the even-degree vertices of $G$, $F=G[W\setminus\{h\}]$, and call vertices of degree at least four in $F$ high. The even core must be recomputed after graph modifications. Adding a leaf to $h$ yields an augmented graph whose even core is exactly $F$. Fan's alpha-graph theorem, where applicable, therefore proves R via the leaf identity. The draft also invokes the Botler–Sambinelli class with subcubic blocks and each component either subcubic or having at most one triangle-containing block. The stronger floor-bound theorem is invoked on the connected augmented graph, with its SET exception excluded because the new leaf and its only neighbour are odd.

**Incidence-forest lemma (external input required).** Suppose $F$ is triangle-free, with high-vertex set $A$. Make a bipartite graph with part $A$, and an object for each edge of $F[A]$ and for each degree-three vertex with at least two neighbours in $A$. Join objects to their represented high vertices. If this graph is a forest, $F$ is an alpha graph and R follows.

Argument. $F-A$ is triangle-free subcubic, hence alpha by Fan's cited result. Repeatedly peel a high vertex of incidence degree at most one, removing objects of remaining degree below two. Such a vertex always exists in the forest. Add high vertices back in reverse order. Their earlier neighbours are independent by triangle-freeness. At most one is an already-added high neighbour or a degree-three low neighbour adjacent to another already-added high vertex, since each exception corresponds to a retained incidence object when peeling. Other neighbours of current degree at least two have degree at most two and have only low neighbours of degree at most three, at most two of degree three. This meets the alpha extension condition with at most one exceptional neighbour. A vertex with no neighbours is added as an isolated vertex. Fan's theorem then supplies the bound on the augmented graph. The external theorem and extension condition need verification against their original statements.

The December 25 supplement reports, under the specific odd-order minimal-failure reductions, exclusion of triangle-free cores with exactly three high vertices. Such remaining failures require at least four high vertices. It also reports ordered recovery when the high vertices are independent, Hall conditions for connected incidence multigraphs, and one restoration allowing a shared intermediate vertex. These are recorded as historical progress, not general theorems: the full technical hypotheses and proofs require the supplement.

## Route II, Task II: odd-root three-endpoint recovery

Let $H$ be a 2-connected core of order $2k-1$ and let $h$ have odd degree at least three. Seek a decomposition with at most $k$ paths and at least three endpoints at $h$. A proposed strategy decomposes $J=H-h$ into at most $k-1$ paths with every root neighbour exposed in that same decomposition. Each neighbour chooses a path ending there. Single choices extend to $h$; double choices create simple root cycles. The target is to eliminate cycles with at most one extra piece and at least three root endpoints.

The consolidated report proposes the following conditional recovery criterion: in a mixed decomposition of at most $k-1$ pieces, if $s$ is the number of root-ending paths (positive and odd) and every root cycle has a root neighbour $x$ with $d_H(x)\le s+11$, then the desired recovery is possible.

A directly valid local step is to take a root neighbour $a$ of a cycle $C$ absent from a root-ending path $P$. Replace the pieces by $P+ha$ and $C-ha$. Simplicity, coverage, piece count and root endpoint count are preserved, and the number of cycles decreases. When no move remains, both root neighbours of every remaining cycle lie on every root-ending path. For the chosen $x$, if $a_x$ other cycles pass through it, edge-disjointness gives
$$2+s+2a_x\le d_H(x)\le s+11,\qquad a_x\le4.$$
The subsequent restoration invokes an external edge-plus-up-to-four-cycles result and a directed graph of cycle extension opportunities. This later argument needs independent verification and is not an unconditional recovery theorem. The general existence of the required starting mixed decomposition is still missing.

## Corrections and priorities

- Two early universal T7 endpoint-matching conjectures were refuted. The label has been reused, so specify its source and version.
- The repeated-copy identity requires at least two copies. Distinguish endpoint defect, ordinary path number and prescribed-root endpoint counts.
- Maximum assignment size alone does not imply compatible joins; use the exact joint optimization.
- Intersecting paths do not automatically permit a simple tail exchange; verify vertices, edge coverage, endpoint counts and connectivity.
- Finish unresolved four-edge cut profiles; audit and extend high-vertex incidence results; establish a general odd-root recovery method.
- Historical computation reports are not rerun. Local counterexamples only refute the corresponding local rule. No claim of a general proof is made.

## References

- [Erdős Problem #583](https://www.erdosproblems.com/583).
- G. Fan, [Path decompositions and Gallai's conjecture](https://doi.org/10.1016/j.jctb.2004.09.008), JCTB 93 (2005).
- F. Botler and M. Sambinelli, [Gallai path-decomposition research](https://arxiv.org/abs/1911.04546).
- [Path decompositions of Eulerian graphs](https://arxiv.org/abs/2510.12806), cited for the edge-and-cycles lemma.

References and numbering are inherited from the consolidated manuscript and require independent checking.
