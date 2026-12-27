# Graham's geometric Ramsey problem: a candidate upper bound

**AI research attribution:** OpenAI (ChatGPT), DeepSeek, and Kimi  
**Original research note:** November 29, 2026 (round 9)  
**Public research-note snapshot:** December 27, 2026  
**Independent audit:** December 27, 2026 (arithmetic recomputation and SAT-model reconstruction)  
**Reproducible audit script:** [`audit_checks.py`](audit_checks.py) ([log](audit_checks.log))  
**Partial Lean 4 formalization:** [`lean/README.md`](lean/README.md)

**Status:** Research draft, audited. The argument below records a proposed numerical upper bound and its finite computational ingredients. An independent audit recomputed the exact integer arithmetic, reconstructed the finite SAT models, and confirmed the satisfiability/unsatisfiability claims stated below; it also corrected several ambiguous or inaccurate formulations (Section 2, Section 4.1, Section 4.2 and Section 4.3). The original RUP step counts, symmetry-orbit enumeration counts and the full source certificate package have not been independently replayed. This is not a claim of a verified world record or an official OpenAI publication.

## 1. Problem and proposed result

Let $Q_n=\{0,1\}^n$, and let $N^*$ be the least dimension $n$ such that every red-blue colouring of the edges of the **complete graph** on $Q_n$ admits a monochromatic $K_4$ whose four vertices are coplanar in Euclidean space. In particular, this is not the ordinary Ramsey number of the cube graph, and it is not the fixed integer $g_{64}$ commonly called Graham's number.

Define the iterated exponentials by

$$E_0(x)=x,\qquad E_{i+1}(x)=2^{E_i(x)}.$$

The November 29 round-9 research report proposes the bounds

$$N^*<E_4(126)<E_4(364)<E_4(65536)=2\uparrow\uparrow8.$$

More precisely, the proposed strongest bound lies strictly between $2\uparrow\uparrow7$ and $2\uparrow\uparrow8$. The preceding round-8 candidate was $E_4(9,362,624)$. A four-tail-block compatible-extension argument gives the intermediate candidate $E_4(364)$; a three-tail-block construction with weaker cross-slice profile consistency yields $E_4(126)$.

For context, the independent preprint of Furukawa (submitted December 8, 2026, revised December 12) gives $N^*<2\uparrow\uparrow16$. See [the literature and GitHub timeline](public-research.md). The smaller numerical expression here is conditional on successful verification of the argument below.

## 2. Compatible extensions of a four-dimensional direction colouring

When parallel edges have the same colour, encode their colours by nonzero signed direction vectors in $\{-1,0,1\}^d$, identifying $v$ and $-v$. For two nonzero directions $a,b$ with disjoint supports, the directions $a,b,a+b,a-b$ cannot all have the same colour in a colouring avoiding monochromatic coplanar rectangles.

Fix a four-dimensional direction colouring $F$. An extension is a rectangle-avoiding five-dimensional direction colouring restricting to $F$. Two extensions $P_i,P_j$ are compatible if a cross-slice profile $C_{ij}$ indexed by five-dimensional signed differences can be chosen so that the two slices contain no monochromatic rectangle. For every nonzero (unsigned) direction $a\in\{-1,0,1\}^5$ and every signed difference $b\in\{-1,0,1\}^5$ whose support is disjoint from that of $a$ (including $b=0$), the following five entries must not be all equal:

$$P_i(a),\ P_j(a),\ C_{ij}(b),\ C_{ij}(b+a),\ C_{ij}(b-a).$$

Each pair of extensions in a compatibility test receives its own independent cross-slice variables. The round-9 report records five reverse unit propagation (RUP) certificates:

| Forbidden configuration | Reported RUP steps |
| --- | ---: |
| Five-dimensional unit directions split 3:2 | 16,630 |
| Four initial unit directions of one colour; three mutually compatible extensions with a fifth unit direction of that colour | 67,295 |
| Four initial unit directions of one colour; compatible extensions with different fifth unit colours | 31,367 |
| Four initial unit directions of one colour; compatible extensions both having opposite fifth unit colour | 14,048 |
| Four initial unit directions split 3:1; compatible extensions both having majority fifth unit colour | 16,939 |

Repeated extensions are permitted in the tests. Consequently, conditional on these certificates, a four-dimensional base of type 2:2 has no extension; type 3:1 can extend only with a majority fifth colour. Assign a capacity $r(F)=0$ when there is no extension, $r(F)=2$ when the four unit colours agree and an extension of the same fifth colour exists, and $r(F)=1$ otherwise. No $r(F)+1$ extensions of $F$ can then be mutually compatible.

## 3. Four-tail-block intermediate bound

Consider a grid of slices over four shared tail variables. Suppose edges within a slice and between any ordered pair of slices depend on the corresponding tail differences. In each column with $M=1+\sum_F r(F)$ rows, some base colouring $F$ appears in at least $r(F)+1$ rows. Record $F$, these row positions, and the intervening vertical profiles. If $D_F$ denotes the number of extensions of $F$, there are at most

$$U=\sum_F\binom{M}{r(F)+1}D_F^{\binom{r(F)+1}{2}}$$

possible records, with the exponent-zero factor set to one. Two columns with the same record provide mutually compatible extensions on the chosen rows, a contradiction.

The original report gives the following finite counts, using support-size enumeration and coordinate/sign orbits preserving the base-coordinate set.

| Quantity | Reported value |
| --- | ---: |
| Same-colour unit base (fixed colour) admitting a same-colour fifth direction | 3,163,072 |
| Same-colour unit base admitting only the opposite fifth direction | 704 |
| Maximum total number of extensions for a base with four fixed same-colour unit directions | 24,111,238 |
| Four-dimensional base count for a fixed 3:1 unit pattern | 1,045,448 |
| Total extensions for a fixed 3:1 unit pattern | 6,242,496 |

The reported enumeration gives

$$M=21,017,281,\quad A_2=53,031,936,\quad A_3=14,355,927,801,094,910,973,468,256,$$

where $A_2=\sum_{r(F)=1}D_F$ and $A_3=\sum_{r(F)=2}D_F^3$. Thus the candidate estimate is

$$U\le 2^{40}M+A_2\binom M2+A_3\binom M3<2^{154}.$$

Twenty-five original coordinates can encode rows, and 154 coordinates can encode columns, giving a prefix length $p=179$.

For $t$ tail blocks in general, choose recursively

$$s_0=0,\quad q_i=2^{p+s_{i-1}},\quad
s_i=s_{i-1}+1+\frac{3^{t-i}q_i^2-q_i}{2}\quad(1\le i\le t).$$

From each block, the pigeonhole argument selects two distinct words whose equal-endpoint profiles agree. Equal-prefix edge profiles need only nonzero unsigned directions; unequal-prefix profiles use signed differences. This is the source of the profile count in the recurrence. The blocks are on disjoint coordinate sets, preserving the affine rectangle configuration. For $t=4$, the reported integer estimate $s_i\le 2^{2(p+s_{i-1})+4}$ and $Z_i=2(p+s_i)+6$ yield $Z_i\le2^{Z_{i-1}}$. Hence the proposed intermediate bound is $N^*<E_4(364)$.

## 4. Three-tail-block improvement

### 4.1. Weaker cross-slice consistency

Take two five-dimensional slices sharing the same internal direction colouring $P$. Each slice has two prefix variables $A,B$ and three tail variables. Cross-slice edge colours, once the two endpoint prefixes are fixed, depend only on the three-dimensional signed tail difference. When the endpoint prefixes agree, require the profile to be independent of their common prefix. When the prefixes differ, require no analogous translation invariance in the prefix directions.

The report claims that these conditions already force a monochromatic coplanar $K_4$. The finite model shares the 121 internal direction variables and uses $16\cdot27=432$ cross-slice variables indexed by the 16 ordered pairs of endpoint prefixes and the 27 signed tail differences. Thus the CNF has $121+432=553$ variables before quotienting the four same-prefix profiles; adding equality clauses to identify those four profiles gives an equivalent model with $472$ variables (or the same 553-variable encoding with 162 equality clauses). Every disjoint-support rectangle of the six-dimensional cube contributes clauses excluding its six edges all red or all blue.

The 3:2 exclusion above reduces the unit-direction patterns (up to overall colour and relevant coordinate symmetries) to the following three certificates:

| Unit-direction pattern | Reported RUP steps |
| --- | ---: |
| All five unit directions agree | 129,038 |
| Exactly one tail direction has the minority colour | 121,746 |
| Exactly one prefix direction has the minority colour | 74,022 |

The model normalizes four reflection comparisons $P(e_0-e_j)\le P(e_0+e_j)$ using a fixed first tail coordinate $e_0$. Reflecting the $j$-th coordinate in both slices exchanges the corresponding two directions and preserves the cross-slice profile rules.

### 4.2. Extension counts of three-dimensional bases

For a fixed three-dimensional base $G$, let $d_G,H_G$ be its four- and five-dimensional extension counts, respectively. The reported finite enumeration gives

$$d=\max_G d_G=297,253,\qquad H=\max_G H_G=5,157,127,884,$$

and, for **every** base $G$,

$$d_GH_G\le K=1,427,936,511,289,224.$$

Notice that $K$ is smaller than the product $dH=1,532,971,734,902,652$ of the two separate maxima; the bound is per base $G$ and must not be read as a bound on $dH$.

The four-dimensional count fixes unit, two-coordinate and full-support colours, counts the three-coordinate supports independently, and accumulates by the actual base restriction. For three unit directions of one colour, the five-dimensional count sums $d_0(F)+2d_1(F)$ over the four-dimensional bases with the specified restriction, where $d_0,d_1$ count the same- and opposite-colour fifth direction respectively. The factor two uses the symmetry interchanging the two newly added coordinates. Mixed 2:1 unit patterns are bounded by the total count for a fixed five-dimensional unit pattern.

### 4.3. Grid selection

Use three prefix blocks to encode rows, columns, and slice identifiers. Parallelize only the three tail blocks. Set

$$a=3d,\quad T=\lfloor3K/2\rfloor+1,\quad S=2^{13}(T-1)+1.$$

At every row-column location the identifier block supplies at least $S$ identifiers. A three-dimensional direction colouring is determined by the colours of the 13 nonzero unsigned three-dimensional directions, so there are $2^{13}$ possible colourings $G$; since $S=2^{13}(T-1)+1$, at least $T$ identifiers share the same $G$. Record $G$, the $T$ identifiers, and their pairwise cross-slice profiles. Each profile corresponds to a four-dimensional extension of $G$ and can be encoded using 19 bits.

Define

$$b=\lceil\log_2 S\rceil,\qquad J=13+Tb+19\binom T2,\qquad h=J+\operatorname{bitlength}(a).$$

With $2^h$ rows, each column admits $a$ rows with a common location record. Record these rows and the vertical profiles for each selected identifier. With

$$c=J+ha+\operatorname{bitlength}(d)T\binom a2+1$$

column coordinates, two columns must share this record. Fix these columns. For any selected identifier, at least $a(a-d_G)/(2d_G)$ pairs of rows have a matching horizontal profile. Averaging shows that there is a row pair with at least

$$\frac{T(a-d_G)}{d_G(a-1)}>H_G$$

matching identifiers, using $d_GH_G\le K$ and $(a-1)/(a-d_G)<3/2$. Each matching identifier yields a five-dimensional slice from the four selected corners with parallel-edge consistency. Two of the identifiers must induce the same full five-dimensional colouring. Their common-prefix cross-slice profiles agree at the four corners, exactly as in Section 4.1. Since separate prefix and tail blocks occupy disjoint original coordinate sets, the resulting six-dimensional rectangle maps to a coplanar rectangle of the original cube.

### 4.4. Numerical bound

Use the recurrence of Section 3 with $t=3$ and $p=b+h+c$. The report records

$$2p+6=77,732,456,239,072,438,927,111,817,837,954,591,572<2^{126}.$$

Consequently, conditional on the structural and finite ingredients,

$$N^*<E_3(2p+6)<E_3(2^{126})=E_4(126).$$

## 5. Obstruction to the direct two-tail-block variant

The original report also records a satisfying assignment for the analogous two-tail-block model with three internal prefix variables, even with identical internal five-dimensional colourings and all unit directions of the same colour. The assignment is reported to satisfy all 5,615 clauses. Thus the three-tail-block argument cannot simply be reused with one fewer tail variable without additional restrictions.

## 6. Reproducibility and limitations

The source research package describes a verifier that reconstructs eight CNF instances, checks the RUP proofs, checks the two-tail-block assignment, re-enumerates the extension counts, and recomputes the numerical inequalities. It uses Python 3 and a C++20 compiler; the certificate checker does not need a SAT solver.

The numerical calculations for $M,U,b,J,h,c,p$ and the comparisons $U<2^{154}$ and $2p+6<2^{126}$ were independently recomputed using exact integer arithmetic when preparing this note; this only verifies arithmetic conditional on the stated enumeration counts.

### Independent audit (December 27, 2026)

The arithmetic and finite-model claims that can be checked independently of the unreleased package were replayed:

- Exact integer arithmetic reproduces $M=21,017,281$, $A_2=53,031,936$, $U=22,213,119,113,579,616,226,996,098,225,653,579,489,358,550,016<2^{154}$, $p=179$, and all displayed numerical values in Sections 4.3 and 4.4, including $2p+6=77,732,456,239,072,438,927,111,817,837,954,591,572<2^{126}$.
- The claim that a five-dimensional rectangle-avoiding direction colouring cannot have its five unit directions split $3:2$ is confirmed by a small CNF check (all colourings of the five unit directions with split $3:2$ are unsatisfiable; the $5:0$ and $4:1$ patterns are satisfiable).
- The Section 4.1 six-dimensional two-slice model was reconstructed: 121 internal variables, 432 cross-slice variables, $16\cdot27$ indexing, equality clauses for the four same-prefix profiles (equivalently 472 variables after merging), 4,728 rectangle clauses and 162 equality clauses. The three unit-direction pattern instances are unsatisfiable (verified with a SAT solver), confirming the finite obstruction claim up to the still-unreported RUP step counts.
- The Section 5 two-tail-block model was reconstructed with three internal prefix variables and two tail variables: 697 variables, 5,484 rectangle clauses, 126 equality clauses and 5 unit-colour clauses, total $5{,}615$ clauses. A satisfying assignment exists, confirming the stated obstruction to the direct two-tail-block variant.

These checks validate the corrected statements above but do not replace the unavailable certificate package for the RUP step counts, the 4D/5D extension enumerations $d_G,H_G$, the counted values $A_3$, or the full grid-selection proof. The reproducible checks are in [`audit_checks.py`](audit_checks.py) with log [`audit_checks.log`](audit_checks.log). A partial Lean 4 formalization (`lean/`) machine-checks the cube/coplanarity definitions, the rectangle-coplanarity lemma, the exact audited arithmetic, both recurrence bounds, and the explicit satisfiable two-tail-block CNF witness with its 5,615 clauses; the full implication to $N^*<E_4(126)$ remains conditional and is not yet formalized.

**This repository note is not that certificate package.** Publishing this summary does not verify any enumerative claim, reveal an exact value of $N^*$, or establish priority over a preprint. The certificate files, generation code, exact symmetry-orbit calculations and the complete verification log must be released and independently audited before the proposed bound is treated as established. The November 29 date refers to the dated source research report, not first public publication.

Related published ingredients include Lavrov–Lee–Mackey's parallel-direction result and the grid selection approach described by Conlon, Fox, Lee and Sudakov, [On the grid Ramsey problem and related questions](https://arxiv.org/abs/1405.6587).

[Return to the research index](../README.md).
