# TREE(3): A controlled ordinal-descent upper bound

**AI research attribution: OpenAI (ChatGPT)**  
**Source:** November 27, 2026, TREE3_sharper_upper_bound.tex  
**Status:** Provisional research claim; independent verification pending.

## Proposed bound

Use the embedding and vertex budgets in [the lower-bound note](lower-bound.md). Set
$$V=\vartheta(\Omega^\omega),\quad \zeta=\vartheta(\Omega^\omega+3),\quad \Lambda=\omega^{\zeta+V\cdot\omega}\cdot2.$$
The manuscript proposes
$$\mathrm{TREE}(3)\le6+\mathcal C_\Lambda(0).$$
This is a finite integer defined by a controlled ordinal descent in a particular Rathjen–Weiermann collapsing convention. It is claimed to improve two earlier bounds under the same clock, not asserted as an independently verified literature record.

## Type grammar and clock

Types are finite chains $\mathbf n$, $\mathbf N$, tagged disjoint sums, coordinatewise products, addition of a least element, finite words with subsequence embedding, and ordered rooted tree types $\mathsf T[(q_i,X_i)]$. A tree node of kind $i$ carries a label from $X_i$ and at most $q_i$ ordered children; infinity allows arbitrary finite arity. Ordered embedding implies unordered embedding after forgetting the chosen child orders.

The old rank $\rho_0$ uses finite ranks, $\rho_0(\mathbf N)=\omega$, natural sums for sums and $\rho_0(X_\bot)=\rho_0(X)\#1$. Its product and word rules are $\omega^{\rho_0(X)\#\rho_0(Y)}$ and $\vartheta(\rho_0(X)+1)$. Both rank schemes use the tree rule
$$\rho(\mathsf T[(q_i,X_i)])=\vartheta\left(\sum_q\Omega^q c_q\right),\quad c_q=\mathop{\#}_{i:\widehat q_i=q}\rho(X_i),$$
where $\widehat\infty=\omega$ and the sum is in descending degree order. The new product and word rules are
$$\rho(X\times Y)=\rho(X)\otimes\rho(Y),\qquad \rho(X^*)=\omega^{\omega^{\rho(X)+1}}.$$
Here $\#$ and $\otimes$ are natural sum and product.

Type size is $|\mathbf n|=n+1$, $|\mathbf N|=1$; unary and binary constructors add one to operand sizes. Tree-type size is $1+\sum_i(1+w(q_i)+|X_i|)$ with $w(q)=q+1$ for finite $q$ and $w(\infty)=1$. Only finitely many types have bounded size. Set $\mathcal R_n=\{\rho_0(X):|X|\le n\}$ and
$$h(n)=64^{3n+1}((3n+1)!)^4,\quad p(n)=h(h(n)).$$
For $\xi>0$, define
$$d(\xi,n)=\max(\{0\}\cup\{\beta\in\mathcal R_{p(n)}:\beta<\xi\}),$$
$$\mathcal C_0(n)=0,\quad\mathcal C_\xi(n)=1+\mathcal C_{d(\xi,n)}(p(n)).$$
Strict ordinal descent ensures termination. Monotonicity in both arguments follows from inclusion of the finite sets of predecessors and induction on the larger ordinal.

## Residual descent

For a pivot $x$ in a type $X$, its residual is $X/x=\{y:x\not\preceq y\}$. An order-reflecting map $e$ satisfies $e(u)\preceq e(v)\Rightarrow u\preceq v$; it preserves bad sequences. The manuscript constructs a type $D(X,x)$ and an order-reflecting map of the residual into it with strictly smaller rank.

- A chain pivot $a$ has residual the finite chain $\mathbf a$. A pivot at an added least element has empty residual. In a tagged sum only the pivot summand changes.
- For a product, split the type into a pivot component $M$ and a remainder $O$, with $\rho(X)=\rho(M)\#\rho(O)$. The recursive product split is $M=M_A\times M_B$ and $O=(O_A\times B)+(M_A\times O_B)$. The component is a product of positive atomic ranks, each additively indecomposable. A residual element in it fails in some coordinate. Record the first failing coordinate, replace that factor by its residual, and take a tagged sum. Each resulting product has smaller rank than the pivot component, so their finite natural sum does as well. The remainder is unchanged.
- For words, greedily match the pivot word. The output records the number of matched letters, those letters, and gap words over the appropriate letter residuals. A comparison reconstructs matching of the original word. Every finite product and sum of lower gap ranks is below the new word rank.
- For tree types, retain kinds other than the pivot root kind; replace its root-label type by the corresponding residual. For each possible greedy failure after $j$ matched pivot children, introduce a kind of arity $j$ whose label records the original root label and the gap words of child residuals. Transform the retained children recursively. Comparisons of the transformed objects recover comparisons of the original child sequences. The coefficient of the largest changed degree in the collapsing parameter decreases; new kinds have lower degrees and their label ranks lie below the original collapsed ordinal.

The quantitative induction claims, with $B(s)=64^{s+1}((s+1)!)^4$,
$$|D(X,x)|\le B(|X|+\|x\|),\qquad \|e_{X,x}(y)\|\le B(|X|+\|x\|+\|y\|).$$
The draft bounds recursive overhead by $32(s+1)^4B(s-1)<B(s)$. Full verification requires all tree-gap cases and size estimates.

## Compilation into the old clock

For every new type $X$ the manuscript claims an old type $X^\flat$ with
$$\rho_0(X^\flat)=\rho(X),\qquad |X^\flat|\le16^{|X|}.$$
Represent a Cantor sum by a list of old exponent types. A monomial $\omega^{\rho_0(E)}$ is represented by $E\times\mathbf0$ in the old rank convention. Natural sum concatenates lists; natural product combines lists pairwise by natural sums of exponents. A word rank has one exponent-type $(A+\mathbf1)\times\mathbf0$ for the compiled letter type $A$. A tree rank is an epsilon number, so the reconstructed old tree type serves as its own exponent-type. Induction gives the size bound using multiplicative overhead for products and additive overhead for words and trees. The old types represent rank expressions, not necessarily equivalent object orders.

## Early-prefix classification and counting

The first tree is a red singleton. After it, only two colours remain. If the second tree is another singleton, the sequence becomes monochromatic and the source bounds total length by seven. Otherwise the second tree is a two-vertex A–A or A–B path. Contract maximal A-root components to labelled leaves, retaining the blue skeleton. In the first case each A root has only blue descendant subtrees; in the second case the maximal A components are monochromatic. An embedding of labelled skeletons expands to an embedding of original trees.

The source classifies prefixes of length $J\le10$ into types of rank below $\Lambda$. The largest-rank branch is reached at the seventh tree with one high-label leaf and two low-label branches. Its residual has a product structure between a low branch and a multiset of purely blue branches. The remaining cases have rank below $\Gamma=\zeta\cdot\omega$. These exceptional-prefix classifications are essential technical claims not fully reproduced here.

For a prefix ending at $J$, put $N=4(J+1)+3$. The source bounds the initial type and later encoded objects by $h(4i+3)$. The residual size bound and the compilation lemma yield length at most $J+\mathcal C_\Gamma(N)-1$ whenever the initial rank is below $\Gamma$; the first clock step installs the initial type. In the largest case the direct type has size at most 78 and a tighter object bound, allowing the clock to start at $(\Lambda,0)$ and yielding $6+\mathcal C_\Lambda(0)$. Other cases give at most $9+\mathcal C_\Gamma(47)$. Descending through $\Gamma+3,\Gamma+2,\Gamma+1,\Gamma$ shows $\mathcal C_\Lambda(0)\ge4+\mathcal C_\Gamma(47)$, subject to the specified rank-expression size bounds.

## Verification priorities

Independently audit order reflection, collapsing conventions, quantitative size induction, exceptional prefixes, and clock comparison. The draft reports 161 residual types, 31,517 rank compilations, 756 skeletons and 4,527,728 finite embedding comparisons. These historical computations were not rerun. No exact TREE(3) value or certified record improvement is asserted.

## References

- J. B. Kruskal, Trans. Amer. Math. Soc. 95 (1960), 210–225.
- M. Rathjen and A. Weiermann, [Proof-theoretic investigations on Kruskal's theorem](https://doi.org/10.1016/0168-0072(93)90192-G), Ann. Pure Appl. Logic 60 (1993), 49–88.
- A. Weiermann, [Complexity Bounds for Some Finite Forms of Kruskal's Theorem](https://doi.org/10.1006/jsco.1994.1059), J. Symbolic Comput. 18 (1994), 463–488.
- H. Schwichtenberg, [Rewrite Systems](https://www.mathematik.uni-muenchen.de/~schwicht/lectures/rewrite/rw_dump.pdf), 2000, Chapter 7.

References are inherited from the source and not independently checked for this release.
