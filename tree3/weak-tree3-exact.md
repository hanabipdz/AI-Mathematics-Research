# The proposed exact value of the weak tree function tree(3)

**AI research attribution: OpenAI (ChatGPT), DeepSeek, and Kimi**  
**Source:** November 27, 2026, tree3_exact.tex  
**Status:** Exact value formalized in Lean 4; see [`lean/README.md`](lean/README.md) and [`lean/verification.log`](lean/verification.log).

## Main result

The manuscript claims

$$\boxed{\mathrm{tree}(3)=3\cdot 2^{48}-8=844\,424\,930\,131\,960.}$$

This is the **weak unlabelled tree function**, not the three-label TREE(3). The lower bound and its essential construction were known before this AI research; the manuscript attempts to prove the matching upper bound. No priority or peer-review claim is made.

## Definition

A tree is a finite nonempty unordered unlabelled rooted tree. Write $S\preceq T$ if an injective map $f$ preserves lowest common ancestors:
$$f(\operatorname{lca}_S(u,v))=\operatorname{lca}_T(f(u),f(v)).$$
The source root may map into the target, not necessarily to its root. The weak function $\mathrm{tree}(3)$ is the maximum length of a bad sequence $T_1,\ldots,T_\ell$ with $|T_i|\le i+3$ and no $T_i\preceq T_j$ for $i<j$.

Let $t=i+3$ be the current vertex budget. If the first unused budget is $E$, the length is $E-4$.

## Explicit lower bound

Let $P_k$ be a path on $k$ vertices rooted at an endpoint, $S_k$ a rooted star with $k$ leaves, and $F(h,a,b)$ a tree with a unique branching point at depth $h$ and two descending arms of edge lengths $a\ge b\ge1$. A fork has $1+h+a+b$ vertices, and
$$F(h,a,b)\preceq F(h',a',b')\iff h\le h',\quad a\le a',\quad b\le b'.$$
The unique branching vertex must map to the unique branching vertex, proving necessity; extending the handle and arms proves sufficiency. Let $Q$ be the five-vertex tree whose root has a leaf child and a child with two leaves.

Start at budgets 4, 5, 6 with $S_3,Q,F(3,1,1)$. The first excludes every later binary tree; the second excludes trees with only one branching vertex. Now process handle lengths $h=2,1,0$ in that order. For a fixed handle start with $b_{\max}=\lfloor(t-1-h)/2\rfloor$. For each short arm $b=b_{\max},\ldots,1$, take $a=t-1-h-b$ and list the forks with long arm descending from $a$ to $b$. There are $a-b+1$ terms, so the budget becomes $2t-h-2b$. Within a group the long arm decreases, between groups the short arm decreases, and between rounds the handle decreases. Thus no earlier fork embeds in a later one.

| Handle | Starting budget | Largest short arm | Next budget |
|---|---:|---:|---:|
| 2 | 7 | 2 | 12 |
| 1 | 12 | 5 | 95 |
| 0 | 95 | 47 | 422,212,465,065,982 |

At budget $M=3\cdot2^{47}-2$, append $P_M,P_{M-1},\ldots,P_1$. A branching tree cannot embed in a path, and the final paths strictly decrease in size. Every term fits its budget. The first unused budget is $E=2M=3\cdot2^{48}-4$. Therefore
$$\mathrm{tree}(3)\ge844\,424\,930\,131\,960.$$

## Proposed upper bound: finite-state recurrence

A retained comparison relation need only imply actual embedding; discarding other comparisons relaxes the upper-bound problem. For an independent chain with minimum size $d$ and size at least $d+j$ at parameter $j\ge0$, its first occurrence at budget $t$ allows at most $t-d+1$ members in the remaining bad sequence. Charge these immediately and remove the chain, changing the budget to $2t-d+1$.

For a two-dimensional coordinatewise product with size at least $d+x+y$, selecting $(x_0,y_0)$ leaves only $x<x_0$ or $y<y_0$. Partition into fixed-$x$ chains and fixed-$y$ chains with $x\ge x_0$. There are at most $x_0+y_0\le t-d$ chains.

For the three-dimensional recurrence, use layers $h=0,\ldots,H$ with $m_h\le b\le r_h$, $a\ge b$ and size $1+h+a+b$. Allow independent chains with minimum sizes forming the multiset $\mathcal L$. An empty layer is encoded by $r_h=m_h-1$. At state $(t,\mathbf r,\mathcal L)$ either remove an affordable chain, as above, or choose a feasible $h,b$ satisfying $1+h+2b\le t$. Put $A=t-1-h-b$ and replace all $r_q$ for $q\ge h$ by $\min(r_q,b-1)$, normalizing empty layers. The new budget is
$$t'=t+1+\sum_{q=h}^H\sum_{j=\max(m_q,b)}^{\min(r_q,A-1)}(A-j).$$
Indeed, if the actual first long arm is $a\le A$, every subsequent tuple with $q\ge h$ and $j\ge b$ must have long arm strictly smaller than $a$. Charge at most $A-j$ such tuples for each fixed $q,j$ before discarding them. The remaining states have precisely the indicated layer bounds. Each transition is monotone in the budget, so retain only the maximum reachable budget for each state. Every move reduces a layer bound or deletes a chain; the transition tree is finitely branching and well founded.

Represent $P_{a+1}$ by $(0,a,0)$ when combining paths and forks. This retained coordinate order implies embedding, although it discards some other comparisons.

## Classification used in the manuscript

The first tree may be enlarged to four vertices because the original embeds into the enlarged tree, so substitution preserves badness. There are four rooted shapes: $P_4,F(0,2,1),F(1,1,1),S_3$.

- After $P_4$, all later trees have height at most three (in vertices). Their child-star leaf counts form partitions. The five possible full second shapes yield finite families, chains, two-dimensional products, or the three-coordinate counts in row I.
- After $F(0,2,1)$, any branching vertex has only leaf children. Paths and handled stars give one chain and a two-dimensional product.
- After $F(1,1,1)$, branching can occur only at the root. Classify by the second shape and encode sorted arm lengths or counts of arms above fixed lengths; the three-coordinate cases also use row I.
- After $S_3$, the trees are binary. The second tree can be enlarged to five vertices, giving the six possibilities $P_5,Q,F(2,1,1),F(1,2,1),F(0,3,1),F(0,2,2)$. If a path is selected at budget at most eight, later binary trees have height at most seven; their count follows $B_1=1$, $B_{j+1}=1+B_j+\binom{B_j+1}{2}$. The reported endpoint-budget bound is $9+B_7=3\,374\,961\,778\,900$.
- After $Q$, only paths and single-branching forks remain. The next fork restricts the handle and arm coordinates, giving rows II-1 through II-4 or smaller coarse bounds.
- After $F(2,1,1)$, branching depth is at most one. The manuscript separates paths, forks, a root with an inner fork and a path arm, and a root with two inner forks. The next shape bounds inner-arm pairs or produces finite exceptional families and independent chains, giving rows III-1 through III-4d.
- After $F(1,2,1)$, every positive-depth branching vertex has two leaf children. Branch depth and path-arm length give the remaining classes, including row IV.
- After $F(0,3,1)$, branching arms have at most two edges; handled bounded shapes give chains. After $F(0,2,2)$, every branching point has a leaf child. Encode a deepest path as a binary word recording side leaves. Subsequence comparison, allowing zero to match either symbol and one only one, implies tree embedding. The first short word restricts later words to chains, bounded families or two-dimensional products.

This is an English reconstruction of the classification outline. The full case-by-case restrictions and coarse estimates are essential to proving that the recurrence covers every bad sequence; they have not been independently certified in this release.

## Reported finite-state results

The following table reproduces the manuscript's endpoint-budget bounds, not a new execution of its verifier. Infinity denotes an initially unbounded layer.

| Row | Initial budget | Layer minima | Chain minima | Reported E bound |
|---|---:|---|---|---:|
| I | 6 | 0,1,2,3,4 | none | 188 |
| II-1 | 7 | 0,1,1 | none | 844,424,930,131,964 |
| II-2 | 7 | 0,1 | 5 | 50,331,644 |
| II-3 | 7 | 0 | 4,5,6 | 196,604 |
| II-4 | 8 | 0 | 4,5,6 | 3,145,724 |
| III-1 | 7 | 0,1,1 | none | 844,424,930,131,964 |
| III-2 | 8 | 0,1 | 5 | 844,424,930,131,964 |
| III-3 | 13 | 0 | 4,5,6 | 3,298,534,883,324 |
| III-4a | 9 | 0 | 4,5,6,7 | 70,368,744,177,660 |
| III-4b | 14 | 0 | 4,5,6 | 52,776,558,133,244 |
| III-4c | 11 | 0 | 4,5,6 | 12,884,901,884 |
| III-4d | 9 | 0 | 4,5,6 | 50,331,644 |
| IV | 10 | 0 | 4,5 | 131,068 |

The maximum is $3\cdot2^{48}-4$. If every classification branch and recurrence value is verified, the upper bound agrees with the explicit construction, giving the claimed equality. The original manuscript mentions tree3_verify.py; the script was not recovered and rerun for this release.

## References

- Mark Giroux, [A Lower Bound for Kruskal's Weak Tree Function tree(3)](https://arxiv.org/abs/2601.19658), 2026. The source manuscript identifies the matching equality as Conjecture 10.
- hyp cos, [Weak tree(3) bound by mgiroux and Deedlit](https://googology.fandom.com/wiki/Talk:TREE_sequence), public discussion, October 29, 2018.
- Takayuki Kihara, [lecture notes on large numbers and trees](https://www.math.mi.i.nagoya-u.ac.jp/~kihara/pdf/teach/tree-final.pdf), 2021.

The references are inherited from the research manuscript. The exact equality is formalized in Lean 4 in [`lean/`](lean/README.md); see the formalization README and verification log for the machine-checked theorem and axiom audit. No peer review is claimed.
