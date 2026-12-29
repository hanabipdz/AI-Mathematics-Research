# Graham's geometric Ramsey problem — R149

**Research attribution** — ChatGPT, AI-assisted research draft  
**Snapshot** — December 29, 2026  
**Status** — Computer-assisted candidate upper bound. The finite certificates, enumerations and integer calculations are replayable. The complete geometric argument has not been formalized or peer reviewed. No claim of a literature record is made.

## 1. Problem and result

Write \(Q_n=\{0,1\}^n\). Color every edge of the complete graph on \(Q_n\) red or blue. Let \(N^*\) be the least dimension that forces four distinct coplanar vertices whose six connecting edges have one color. Define \(E_0(z)=z\) and \(E_{j+1}(z)=2^{E_j(z)}\).

The R149 argument gives the candidate bound

\[
\boxed{N^*<E_3(34952)<E_4(15.10).}
\]

The inner parameters in R112, R131 and R146 were 112250952, 34968 and 34964 respectively. The improvement from R131 to R149 is 16, or about 0.046% of the inner parameter. The tower height remains three. This is an upper bound, not an evaluation of \(N^*\).

The key device is to use two three-dimensional tail cubes that share a face. The same horizontal edge receives complementary colors in their normalized descriptions. Bounds on the number of occurrences of color 1 in each description then control both colors of the physical edge.

## 2. Extracting the tail blocks

Suppose an avoiding coloring exists. Take a prefix of length \(p\) and three disjoint tail blocks. Put \(s_0=0\), \(q_i=2^{p+s_{i-1}}\), \(s_i=s_{i-1}+m_i\), where

\[
m_1=\binom{16q_1}{2}+1,\qquad
m_2=4\binom{4q_2}{2}+4,\qquad
m_3=4\binom{q_3}{2}+4.
\]

Choose words in the order third, second, first. For a word in the current block, record the colors of edges whose two endpoints both use that word. Earlier blocks and the prefix vary freely, while later blocks use only the words already selected. The record lengths for the third, second and first blocks are at most \(\binom{q_3}{2}\), \(\binom{4q_2}{2}\) and \(\binom{16q_1}{2}\).

If a record has length \(B\), there are at most \(K=2^B\) records. For a block of length \(4B+4\), split each word into two equal halves. This gives a square grid of side \(L=4K^2\). Some record occurs at least \(L^2/K\) times. If its occurrences contain no four corners of a rectangle, and \(d_j\) counts its occurrences in row \(j\), then \(\sum_j\binom{d_j}{2}\le\binom L2\). Cauchy–Schwarz implies that the total is at most \(L(1+\sqrt{4L-3})/2<L^2/K\), a contradiction. Hence the third and second blocks each supply four words forming a rectangle with equal records. The first block supplies two distinct words with equal records by pigeonhole.

In each block choose two distinct selected words to form a binary axis. A nonzero signed difference fixes the ordered pair of words in that block. When the difference is zero, equality of records permits changing the shared word. Replacing shared words one block at a time shows that edge colors depend only on the ordered prefix pair and the three signed tail differences. This does not identify different nonzero word pairs.

Each axis uses a separate physical coordinate block. Two nonempty disjoint sets of axis flips therefore have disjoint nonempty physical supports. Every abstract rectangle used below maps to a nondegenerate physical rectangle, and its six edges cannot all have one color.

## 3. Two tail cubes with a shared face

At each prefix use a fixed tie-breaking rule. The first pair is globally fixed and ordered. Swap the two colors if necessary to give its unit edge color 1, and record that swap. The four words in the second block form a rectangle, so among their six edges at least one has color 0. Choose one and orient it by a fixed rule. Unit colors are independent of the shared words in other blocks.

Label the four words in the third block \(0,1,2,3\). Arrange their six edges in the cycle

\[
01,\ 02,\ 03,\ 13,\ 23,\ 12.
\]

Consecutive edges, including the last and first, share exactly one endpoint. Both colors occur, so choose a transition from 0 to 1 and use the common endpoint as the start of both edges. The color-0 third edge gives cube \(A\) with unit colors \((1,0,0)\). The color-1 third edge gives cube \(B\) with colors \((1,0,1)\). For \(B\), swap the first two axes and complement every color, giving \((1,0,0)\).

Within one prefix, identify a nonzero direction with its global negative. The 13 resulting directions have ten free nonunit bits. Write the two internal tables as \(a,b'\). On their common face, the colors at directions \((1,1,0)\) and \((1,-1,0)\) are complementary between the tables, since swapping the first two coordinates fixes these unoriented directions. The number of raw types, including the initial swap, second edge and third-edge transition, is at most

\[
K_0=2\cdot6\cdot6\cdot2^{18}=18874368.
\]

For prefixes of the same type, the word choices and color changes agree. In particular the pure horizontal edge at zero tail difference has complementary colors in \(A\) and \(B\). Further signed coordinate permutations preserve this relation at zero.

## 4. Four-dimensional profiles

For two distinct prefixes with the same internal table \(G\), record the 27 colors \(S(d)\) for \(d\in\{-1,0,1\}^3\) from the first prefix to the second. Let \(\mathcal X_G\) be the set of profiles satisfying all rectangle constraints on the resulting four-dimensional cube. The actual profile belongs to \(\mathcal X_G\).

The internal code is \(1+8k\), \(0\le k<1024\). The first three bits encode the unit directions. The remaining directions have support masks \(3,5,6,7\), with the lowest nonzero coordinate positive and negative-sign masks in increasing order. The program's representative number \(1024+k\) is distinct from the internal code.

Two independent enumerations are provided. One uses disjoint nonzero directions \(u,v\) and rules out a common color on \(u,v,u+v,u-v\). The other enumerates four vertices of the 16-vertex cube, checks equality of the sums of the endpoints of a pair of diagonals, and reads all six edges directly. They agree bit for bit on all 1024 internal tables. There are 243 nonempty tables and 1374224 full profiles in total. Signed coordinate permutations reduce the nonempty tables to 42 orbits. With unit colors \((1,0,0)\), normalization within an orbit needs no further color swap.

Each representative \(g\) has a slice-comparison mask \(J_g\). The deterministic signed permutation selected by the code transports the mask to the physical table. Let \(D_a,D_{b'}\) count the distinct projected profiles. Every mask retains all directions of support at most two, including the nine common-face entries. Before further normalization, for the same ordered prefix pair,

\[
S_A(u,v,0)=1-S_B(v,u,0),\qquad u,v\in\{-1,0,1\}.
\]

Let \(n_a(w)\) count distinct \(A\) projections whose nine face bits are \(w\). Define \(n'_{b'}(w)\) after swapping the two \(B\) axes and complementing. The joint profile count is bounded by

\[
D_{a,b'}=\sum_{w\in\{0,1\}^9}n_a(w)n'_{b'}(w).
\]

A raw type with an empty internal extension set or zero joint count occurs at most once globally. Otherwise two prefixes would contradict the four-dimensional constraints. There are 13464 remaining ordered table pairs satisfying the two complementary face bits and positive joint count. Keeping potentially unrealizable types only weakens the bound.

## 5. Five-dimensional local lemma

Split the prefix into horizontal positions \(x\) and slices \(i\). Fix two different positions \(x,y\) and some different slices. In one tail cube assume the word choices, color swap and internal table are identical at all selected grid points, normalized to representative \(g\).

Let \(X_i\) be the profile from \((x,i)\) to \((y,i)\). For \(i<j\), let \(S_{ij}^x,S_{ij}^y\) be the profiles from slice \(i\) to slice \(j\) at the respective positions. If all selected slice pairs satisfy

\[
S_{ij}^x|_{J_g}=S_{ij}^y|_{J_g},
\]

then for each certified color \(e\),

\[
\#\{i:X_i(0,0,0)=e\}\le M_{g,e}. \tag{1}
\]

### Certificate encoding

For any two slices use the three tail axes, the horizontal axis and the slice axis as five binary axes. The last two have disjoint physical support. The variables for edges are identified as follows.

| Prefix changes | Variable |
| --- | --- |
| Neither axis | Fixed by the internal table \(g\) |
| Horizontal only | Slice index and signed tail difference, giving \(X_0,X_1\) |
| Slice only | One shared variable at the two positions on \(J_g\), separate variables otherwise |
| Both | Separate variables for the ordered prefix pair and signed tail difference |

The last case uses disjoint positive and negative support masks. There are 720 rectangles in the five-cube. For each rectangle take the distinct variables of its six edges and add the positive and negative clauses requiring both colors. Enumerate two disjoint nonempty flip supports, with the least coordinate of each set initially zero. This selects one starting corner per rectangle. A vertex-based enumeration checks the rectangle lists in dimensions three, four and five.

For fixed \(g,e\), take \(X\in\mathcal X_g\) with \(X(0)=e\) and label it by \(X\mathbin{\&}h\), for the horizontal-label mask \(h\). This mask is distinct from \(J_g\). The certificate data give sets \(C_j\) of labels and nonnegative integer weights \(w_j\) with denominator \(d_0>0\). Each actual label has total covering weight at least \(d_0\).

For each \(C_j\), add two zero-tail horizontal bits equal to \(e\) and require each of the two labels independently to belong to \(C_j\). Separate selector variables allow different labels in the same set. Each accompanying RUP proof derives the empty clause. Thus at most one slice of color \(e\) can belong to each set. Weighted double counting gives

\[
M_{g,e}=\left\lfloor\frac{\sum_jw_j}{d_0}\right\rfloor.
\]

For ordinary covers the weights and denominator are 1. All 42 representatives have color-1 certificates, and 32 also have color-0 certificates. There are 1771 RUP proofs with 1875563 steps. Fourteen representatives use relaxed slice masks, accounting for 657 regenerated proofs; the other 28 use all 27 entries.

| Representative | \(M_{g,1}\) | \(M_{g,0}\) | Mask size | Full profiles | Projected profiles |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1114 | 31 | 21 | 23 | 6859 | 4945 |
| 1391 | 15 | 37 | 22 | 6456 | 4808 |
| 1371 | 15 | 36 | 24 | 5628 | 4636 |
| 1240 | 21 | not used | 23 | 6552 | 5126 |
| 1424 | 29 | not used | 25 | 9894 | 8386 |

The checker temporarily negates each proposed clause and requires a unit-propagation contradiction before adding it. The final clause must be empty. Neither the original SAT solver nor the cover-discovery optimizer is needed for replay.

## 6. Two-position contradiction and grouping

For each retained raw pair with representatives \(g,h'\), the available modes are

| Mode | Slice threshold \(t\) | Record bound \(D\) | Requirement |
| --- | --- | --- | --- |
| \(AB\) | \(M_{g,1}+M_{h',1}+1\) | \(D_{a,b'}\) | Always |
| \(A\) | \(M_{g,1}+M_{g,0}+1\) | \(D_a\) | Color 0 certified for \(g\) |
| \(B\) | \(M_{h',1}+M_{h',0}+1\) | \(D_{b'}\) | Color 0 certified for \(h'\) |

The policy selects one allowed mode for each raw pair. Fix the initial color swap, second edge and third-edge transition. In joint mode keep both internal tables; in single mode keep only the table used. Single-mode points with different partner tables can therefore belong to the same group. Their physical axes, color changes and coordinate transformations still agree. Including all external choices there are 209376 groups.

**Claim.** For a fixed group and fixed \(t\) slices, at most \(D^{\binom t2}\) horizontal positions contain all those slices in the group.

Record at each position the projected profiles for all pairs of the selected slices, in index order. If two positions have the same record, equation (1) bounds the numbers of color-0 and color-1 horizontal edges in single mode by a total of \(t-1\). In joint mode apply the color-1 bound in each of the two cubes. The zero-tail horizontal colors are complementary, so the two counts sum to \(t\). Both cases contradict the respective bounds. The records must be distinct.

A weighted bipartite cut was used to find the policy. Left vertices correspond to raw \(A\) tables, right vertices to raw \(B\) tables. Selecting a vertex opens a single-mode group, and uncovered edges use joint mode. The verifier checks the stored policy's admissibility and counts directly. Its correctness does not depend on optimality of the numerical cut.

## 7. Counting with independent splits

For each group \(c\), split the \(p\) prefix bits into \(\ell_c\) horizontal bits and \(b_c\) slice bits. A group's total number of grid points is independent of this split, so it may be chosen separately for each group. Let \(H=2^{\ell_c}\), \(N=2^{b_c}\), and let \(a_x\) count slices of group \(c\) at position \(x\). With \(t=t_c,D=D_c\), the claim gives

\[
\sum_x\binom{a_x}{t}\le\binom NtD^{\binom t2}.
\]

Set \(z_x=\max(a_x-t+1,0)\). Since \(z_x^t\le t!\binom{a_x}{t}\), the power-mean inequality implies the following bound on the fraction of all prefix points in group \(c\):

\[
\frac{t_c-1}{2^{b_c}}+
\left(\frac{D_c^{\binom{t_c}{2}}}{2^{p-b_c}}\right)^{1/t_c}.
\]

Excluded raw types each occur at most once, contributing at most \(K_0/2^p\). Let \(r_c\) be the least nonnegative integer such that

\[
r_c^{t_c}2^{p-b_c}\ge 2^{60t_c}D_c^{\binom{t_c}{2}}.
\]

The sum of group fractions is at most \(W/2^{60}\), where

\[
W=\sum_c\left((t_c-1)2^{60-b_c}+r_c\right).
\]

For \(p=17472\), the policy supplies the splits and the grouped integer table has 250 rows. The exact results are

\[
W=1147933650892360464,\qquad
2^{60}-W-1=4987853714486511>0.
\]

Since \(K_0/2^p<2^{-60}\), the total fraction is strictly below one. This contradicts the classification of every prefix point.

## 8. From prefix length to dimension

For \(x=p+s_{i-1}\ge1\) and \(q=2^x\), the three possible values of \(2m_i\) are \(256q^2-16q+2\), \(64q^2-16q+8\) and \(4q^2-4q+8\). They are bounded by the first expression. Using \(2x+10\le16\cdot2^x\) gives

\[
2(p+s_i)+8\le2^{2(p+s_{i-1})+8}.
\]

Iterating three times yields \(N^*\le p+s_3<E_3(2p+8)=E_3(34952)\). Also \(34952^{100}<2^{1510}\), giving \(N^*<E_4(15.10)\).

## 9. Research history and limitations

R113–R120 tightened direction classifications, then shifted to horizontal zero-bit color capacities. R121–R126 introduced the complementary cubes and reduced the comparison to two positions, reaching 37646. R127–R129 used the six-edge cycle and counted all slice subsets, reaching 36222. R130–R131 relaxed 14 slice masks and tightened block estimates, reaching 34968. R146 used cost-based grouping to reach 34964. R149 permits independent splits for each group, reaching 34952.

Several smaller-tail and partial-direction-invariance models remain satisfiable. Adding a third layer to the 13464 raw pairs did not eliminate any of them in the tested model. A local model for a proposed threshold of 50 has a satisfying assignment; the optional exploration script checks it. This only rules out that particular local argument. An early exploratory encoding reversed a color guard; its apparent improvement was discarded.

The replay validates the finite components, not a formalization of the entire mathematical proof. In particular the word-selection argument, coordinate conventions, correspondence between physical rectangles and the five-dimensional formula, and grouping after forgetting the partner table merit independent mathematical review. No peer review or global optimality is claimed.
