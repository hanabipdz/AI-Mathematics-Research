# TREE(3): Ordinal lower-bound construction

**AI research attribution: OpenAI (ChatGPT)**  
**Source:** November 27, 2026, TREE3_small_veblen_lower_bound.tex  
**Status:** Provisional research claim, not independently certified.

## Definitions and proposed result

Use finite nonempty unordered rooted trees. Embeddings preserve labels and lowest common ancestors; the root may map into the target. A bad sequence has no earlier tree embedding into a later tree. TREE(3) uses three labels and the budget $|T_i|\le i$. The auxiliary weak function $g(n)=\mathrm{tree}(n)$ uses unlabelled trees with $|T_i|\le n+i$. Both are finite by Kruskal's theorem and finite branching. They are different functions.

Let $V=\vartheta(\Omega^\omega)$ be the small Veblen ordinal, $D=3$ multiplied on the right of $V$ (that is, $D=V\cdot3$), and $L=\omega^{\omega^{V^\omega}}$. Define $E_0(b)=1$, $E_{r+1}(b)=b^{E_r(b)}$, and
$$W=3\cdot2^{48}-8,\quad M=E_W(W+1),\quad n_*=g(6)+5.$$
The source proposes
$$\mathrm{TREE}(3)>\mathcal G_L(m),\qquad 3\le m\le g(n_*-3),$$
where $\mathcal G_0(m)=g(m)$, $\mathcal G_{\alpha+1}(m)=\mathcal G_\alpha^{\circ m}(m)$, and $\mathcal G_\lambda(m)=\mathcal G_{\lambda[m]}(m)$. The permitted range is claimed to include $M$. This hierarchy is specific to the manuscript's fundamental sequences, not a convention-independent fast-growing hierarchy.

## Ordinal tree encoding

Use finite-arity Veblen functions, with $\varphi_1(\beta)=\omega^\beta$ and removable leading zeros. A leaf represents zero; a binary node represents natural sum. Encode a principal term $\varphi_d(a_1,\ldots,a_d)$, $d\ge2$, by a root with $2^d-1$ children: operand $i$ is replicated $2^{d-i}$ times. Require operands strictly below the term value, and for $d\ge3$ require $a_1>0$. Unary exponentiation is encoded as $\varphi_2(0,\beta)$.

The branching multiplicities uniquely recover operand positions, even when operands coincide. Suppose two encoded roots correspond under embedding and the source has a larger operand at the first differing position $i$. Count children with ordinal value at least that operand. Prior positions cancel; the source has $2^{d-i}$ such children at position $i$, while the target's later positions supply at most $2^{d-i}-1$. This contradicts branch injection. Different arities are compared after padding with leading zeros; a higher-arity source cannot embed at a lower-arity root. Binary-to-principal comparisons follow from additively indecomposable closure, and root descent is handled by induction on subtree size. The argument relies on the finite-arity Veblen comparison law and closure below $V$. Representability is obtained by transfinite induction after removing redundant operations equal to one of their operands.

## Three marker layers

Use green A, blue B, red R; $B(U_1,\ldots,U_j)$ denotes a blue root with the listed children. Let $C_\gamma$ be an all-blue minimum encoding of $\gamma<V$, and write
$$K_\delta=B(A^{\times j},C_\gamma),\quad \delta=Vj+\gamma<D,\qquad Z=B(A).$$
For $\sigma_k=\sum_{i=1}^{k-1}D^i$, encode an ordinal in $[\sigma_k,\sigma_k+D^k)$ by a lexicographic $k$-tuple over $D$. Its marker $H_1$ has a blue root, one fixed $Z$, and $2^{k-i}$ copies of the marker for operand $i$. The fixed branch cancels in threshold counting. Green leaves force layer alignment, and root degree bounds the tuple length. The resulting ordinal range is $D^\omega=V^\omega$.

Write Cantor normal forms with repeated exponents. For $\beta=\sum_i\omega^{\eta_i}$, form $H_2(\beta)$ with a blue root, a fixed $H_1(0)$, and branches $H_1(\eta_i)$. At the third layer $G_\beta$ has a blue root with branches $H_2(\eta_i)$. Their ranges are respectively $\omega^{V^\omega}$ and $L$. Injection among branches and the greatest differing multiplicity enforce monotonicity of the encoded ordinal. Define $\mu(\beta)$ as the minimum number of vertices of $G_\beta$.

For higher limits above $\Lambda_2=\varphi_4(1,0,0,0)+\omega^2\cdot2$, set
$$\lambda[m]=\max\{\beta<\lambda:\mu(\beta)\le m+89\}.$$
Lower limits use the inherited Cantor fundamental sequences, epsilon-zero towers, short tails, and earlier finite-arity encodings (size offsets 41 and 123). Their precise definitions and admissibility require the full manuscript.

For $k\ge6$ the source derives
$$m_k=2^{k+1}-81,\qquad L[m_k]=\omega^{\omega^{\sigma_k}}.$$
The minimum zero tuple in the first layer has $2^{k+1}+1$ vertices. Its two outer layers add seven, exactly exhausting $m_k+89$. No larger tuple or additional branch retaining this tuple can fit.

## Weak-function amplification

A fork $Y(h,a,b)$ has one branching vertex at depth $h$ and arms $a\ge b\ge1$. Its embedding order is coordinatewise. Fix $h$, decrease the short arm $b$ in groups, and within each group decrease the long arm from the maximum admissible value to $b$. If the starting budget is $t$, a group advances it to $2t-h-2b$. For $t-h-3=2r+e$ with $e\in\{0,1\}$, the entire round gives
$$\Phi_h(t)=(e+3)2^{r+1}+h-2\ge2^{t/4}\quad(t\ge2h+8).$$
The earlier weak lower-bound construction starts at budgets 4, 5, 6 with a three-leaf star, a five-vertex tree with two branching points, and $Y(3,1,1)$. Fork rounds with handles 2, 1, 0 give budgets 12, 95, and $3\cdot2^{47}-2$. Descending through paths completes the bound $g(3)\ge W$. Equality is not needed.

The draft's amplification lemma is
$$g(n+3)\ge Q(g(n)),\qquad Q(m)=32(m+1)E_m(m+1),\quad n\ge3.$$
Wrap each term of a maximal weak bad sequence by a new three-child root with two leaves. For $x=g(n)$, the subsequent binary two-branching-point phase advances the budget to $2x+2n+4$. Then use one-fork rounds with handles $x,x-1,\ldots,0$. The first round produces at least $64(x+1)$; subsequent rounds take $64bv$ to at least $64b\,b^v$ for $b=x+1$. After all rounds the budget is at least $64(x+1)E_x(x+1)$. Subtracting the initial budget establishes the claimed amplification. Branching constraints and declining handle coordinates prevent cross-phase embeddings.

## Transfinite budget recursion

The long three-colour sequence begins with a finite prefix of nine items, then cores with deep green leaves whose lowest common ancestor depths distinguish phases. The two long weak-sequence phases have lengths $g(6)$ and $g(n_*)$. The main recursion uses a fixed blue-root packaging, a variable monochromatic tree, and a multiset of markers.

The proposed induction invariant is: starting at free budget at least $Q(m)$, use markers with indices below $\alpha$ to make a bad segment ending at budget at least $Q(\mathcal G_\alpha(m))$. At zero apply weak amplification; at limits use the chosen fundamental sequence. At a successor $\beta+1$, place $m$ copies of $G_\beta$. The required size estimate is $m\mu(\beta)\le Q(m)/2$. Descend through blue paths to increase the budget, remove one marker, and execute the lower-index construction in $m$ groups with decreasing numbers of $G_\beta$. Successive numerical inputs are the preceding group's output. The greatest marker index whose multiplicity differs prevents earlier groups embedding into later ones.

This note records the proof architecture, not a complete replacement for the technical manuscript. In particular the inherited fundamental sequence definitions, marker-size estimates, explicit prefix and its compatibility with arbitrary later trees must be independently audited. The source reports 40 prefix items, 516 finite encoding checks and 5,532 labelled comparisons; these tests were not rerun and do not establish the infinite induction.

## References

- J. B. Kruskal, Well-quasi-ordering, the Tree Theorem, and Vazsonyi's conjecture, Trans. Amer. Math. Soc. 95 (1960), 210–225.
- F. Ranzi and T. Strahm, [A flexible type system for the small Veblen ordinal](https://doi.org/10.1007/s00153-019-00658-x), Arch. Math. Logic 58 (2019), 711–751.
- M. Giroux, [A Lower Bound for Kruskal's Weak Tree Function tree(3)](https://arxiv.org/abs/2601.19658), preprint, 2026.

The earlier weak bound is not claimed as an AI discovery. References are inherited from the draft; no official publication or verified record is claimed.
