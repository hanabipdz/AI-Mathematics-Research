# Erdős Problem #583: Exact identities and rooted reductions

**AI research attribution: OpenAI (ChatGPT)**  
**Source:** December 25, 2026 consolidated research report  
**Status:** Elementary identities with proofs; general conjecture unresolved.

## Notation and targets

For a finite simple graph $G$, a path decomposition partitions its edges into nonempty simple paths; paths may meet at vertices. Let $p(G)$ be the minimum number of paths and $b_{\mathcal D}(v)$ the number ending at $v$ in decomposition $\mathcal D$. Let $p_j(G,h)$ require at least $j$ root endpoints, with value infinity if impossible. Set $c(n)=\lceil n/2\rceil$.

P is Gallai's conjecture: $p(G)\le c(n)$ for every connected $n$-vertex graph. R requires $p_2(G,h)\le c(n)$ for any positive even-degree root. T requires $p_3(H,h)\le k$ when $|H|=2k-1$ and the root has odd degree at least three (the research task focuses on 2-connected cores).

## Lemma 1. Endpoint accounting

$$b_{\mathcal D}(v)\equiv d_G(v)\pmod2,\qquad \sum_v b_{\mathcal D}(v)=2|\mathcal D|.$$
If $i$ is the number of internal occurrences of $v$, then $d(v)=2i+b(v)$, proving parity and the occurrence count $(d(v)+b(v))/2$. Each path contributes two endpoints. Splitting a path at an internal vertex costs one path and adds two endpoints there. Joining two paths at a common endpoint is legal only if they have no other common vertex.

## Lemma 2. Private leaves

Write $G_h$ for $G$ with one new leaf attached at $h$. For positive even root degree,
$$p_2(G,h)=p(G_h).$$
For odd root degree at least three,
$$p_3(H,h)=p_2(H_h,h)=p((H_h)_h).$$

Proof. Extend a root-ending path along the new leaf edge, decreasing its root endpoint count by one. Conversely, deleting the leaf from a nonsingleton path raises that count by one; parity supplies the even-root threshold. If the leaf edge is a singleton, delete it and use the freed path slot to split an internal occurrence of the root if necessary. The degree condition guarantees such an occurrence whenever the required endpoint count is missing.

## Lemma 3. A bridge

If disjoint graphs $A,B$ are joined by one bridge $ab$, then
$$p(A+ab+B)=p(A_a)+p(B_b)-1.$$
Proof. In optimal decompositions of both augmented graphs delete the private leaf edges and join the remaining arms with the bridge. Empty arms are permitted. The joined path is simple because the shores are disjoint. In the reverse direction, split the unique bridge-containing path into two arms and attach private leaves, obtaining decompositions with one more path in total.

**Universal equivalence P iff R.** Assuming P, bridge two copies of $G$ at $h$. Their combined order is $2n$, so Lemma 3 yields $2p(G_h)-1\le n$. Lemma 2 gives R. Conversely R gives P if a positive even-degree vertex exists. A nontrivial connected graph with no such vertex is all-odd and the classical Lovász decomposition theorem gives $p(G)\le n/2$. A singleton needs no paths.

**Odd order suffices for universal R.** Join two copies of $G$ via a new degree-two vertex $v$, adjacent to both roots. Apply odd-order R to the resulting $2n+1$-vertex graph at $v$. The two root-ending paths enter different copies and can be joined. Suppress $v$ to recover the bridge graph with at most $n$ paths. The bridge identity and leaf identity imply R for $G$. This uses a larger auxiliary graph and is not a decreasing-order induction step.

## Lemma 4. One-vertex sums

If $A$ and $B$ share precisely one vertex $a$ and no edges, then
$$p(A\cup B)=\min_{\mathcal D_A,\mathcal D_B} \bigl(|\mathcal D_A|+|\mathcal D_B|-\min(b_{\mathcal D_A}(a),b_{\mathcal D_B}(a))\bigr).$$
Proof. Join as many cross-shore root-ending pairs as possible. Any such join is simple. Conversely cut every path crossing the common vertex into the two sides; each cut yields one endpoint on each side, so the number of cuts is at most the smaller induced endpoint count. Both inequalities yield equality. The minimum ranges over all decompositions, not just individually optimal ones.

## Lemma 5. Repeated copies and endpoint defect

Define
$$\rho(G,a)=\min_{\mathcal D}(2|\mathcal D|-b_{\mathcal D}(a)).$$
For $r\ge2$ copies identified only at their roots,
$$p(G_a^{(r)})=\left\lceil\frac{r\rho(G,a)}2\right\rceil.$$
Proof. Splitting paths that cross between copies leaves at least $r\rho(G,a)$ nonroot endpoints. For the converse, take an identical defect-minimizing decomposition in each copy with $b$ root-ending paths. List these in contiguous blocks of length $b$, one block per copy. Pair the first $\lfloor rb/2\rfloor$ entries in order with the last $\lfloor rb/2\rfloor$ entries. The positions differ by $\lceil rb/2\rceil\ge b$, hence paired arms come from distinct copies and form simple paths. At most one root endpoint is left. This achieves the lower bound.

P is equivalent to $\rho(G,a)\le n-1$ universally. Apply P to three copies sharing a root: $3\rho\le2c(3n-2)\le3n-1$ and integrality gives the claim. Conversely, attach one leaf and use it as the root. Every decomposition has precisely one endpoint at that leaf, so the defect bound implies $2p(G_a)-1\le n$. Delete the leaf to get P.

## Lemma 6. Endpoint multigraph and Hall deficiency

Delete root $h$; let $J=G-h$, $S=N_G(h)$, $U=V(J)\setminus S$. Each path of $\mathcal D$ gives one edge in a multigraph $L$ connecting its endpoints. Keep isolated vertices. Let $\nu$ be the maximum number of distinct vertices in $S$ assignable to distinct incident edges, $t_S$ the number of tree components contained in $S$, $t_U$ the number meeting $U$, and $\gamma=\sum_C\max(0,|E(C)|-|V(C)|)$. Then
$$\nu=|S|-t_S,\qquad |\mathcal D|-\nu=|U|-t_U+\gamma.$$
Proof. An all-$S$ tree loses one assignment by its edge count; achieve this by rooting the tree and assigning parent edges. A component meeting $U$ can use a spanning tree rooted in $U$. An all-$S$ cyclic component can assign edges around an oriented cycle and use tree-parent edges off the cycle. Parallel pairs are valid two-edge cycles. Sum over components, using $|E(L)|=|V(L)|-t_S-t_U+\gamma$.

## Lemma 7. Exact defect after root deletion

$$\rho(G,h)=|S|+2\min_{\mathcal D}(|\mathcal D|-\nu).$$
Proof. Extend each assigned path to $h$, and put each unused root edge in a singleton path. This gives $|\mathcal D|+|S|-\nu$ paths and $|S|$ root endpoints. Conversely split any path passing through $h$, then remove root edges. Nonempty arms and paths avoiding $h$ partition the edges of $J$. The nonempty arms give a legal distinct-path assignment to neighbours. Root joins preserve nonroot endpoints, so the reverse inequality follows.

By Lemma 6, $\rho(G,h)\le n-1$ is equivalent to finding a decomposition of $J$ such that
$$t_U-\gamma\ge\lceil |U|/2\rceil.$$
This is a reformulation, not proof of existence.

## Lemma 8. Exact reconstruction with required root endpoints

For any decomposition $\mathcal D$ of $J$ and any legal assignment $M$ of distinct endpoint paths to distinct neighbours, let $d=|S|$. Extend each assigned path and add unused root edges as singletons. This creates $d$ root arms plus unused old paths. Make a compatibility graph on arms, joining two if their nonroot vertex sets are disjoint. Let $\mu_M$ be its matching number. For $0\le j\le d$,
$$p_j(G,h)=\min_{\mathcal D,M}\left[|\mathcal D|+d-|M|-\min\left(\mu_M,\left\lfloor(d-j)/2\right\rfloor\right)\right].$$

Proof. A compatible pair joins simply, saving one path and two root endpoints. A matching implements its joins independently; the endpoint requirement bounds the number of joins by $\lfloor(d-j)/2\rfloor$. Conversely cut a feasible decomposition at all internal occurrences of $h$, remove root edges, and record the nonempty arms as the assignment $M$. Former joins form a matching and respect both bounds. Minimization gives equality.

A maximum assignment by cardinality alone need not maximize the compatibility term; the joint optimization is essential.

## Relation to the odd-root task

Universal P implies T: attach one leaf at an odd-degree root $h$ of an order $2k-1$ graph $H$ and bridge two copies of the resulting graph at $h$. The bridge graph has order $4k$, so the bridge and leaf identities give $p_3(H,h)\le k$. Again this is not a same-order induction.

## References

- [Erdős Problem #583](https://www.erdosproblems.com/583).
- L. Lovász, On covering of graphs, Theory of Graphs (1968), external all-odd-degree theorem.
- G. Fan, [Path decompositions and Gallai's conjecture](https://doi.org/10.1016/j.jctb.2004.09.008), JCTB 93 (2005).

No priority claim is made for the elementary identities without a literature review.
