# Exact twin counts with two active parts

**Partial result for [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659).** This extends the [one-active-part formula](CYCLE.md) from Cinna Davis's project with OpenAI Codex to the next range of coefficients on intervals below powers. It uses the [core estimates](CORE.md), [second-term theorem](HIGH.md) and especially the [rigidity lemma and shared-coordinate construction](WINDOW.md) of that project. Those inputs are written proofs. This argument determines the cost of sharing when two parts are active. The integer minimum at general orders in [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) remains open.

Fix $`r\ge4`$ and write

```math
 d=r-1,\quad q=r-2,\quad \alpha=c\log_2 d,\quad 1/r\lt\alpha\le 2/r,
 \quad L=\log_d n,\quad D_*=\lfloor\alpha nL\rfloor.
```

Let $`t_r(n)`$ denote the balanced Turán edge count. Let $`S=n-T_r(n,c)`$ be the largest number of vertices with no twin in a maximal $`K_{r+1}`$-free graph of order $`n`$ and deficit at most $`D_*`$. Twins have identical open neighborhoods. For an integer $`m>1`$ put

```math
 \begin{aligned}
 B_m &=2q^m+\sum_{j=1}^{q-1}j^m,
 \\ H &=\left\lfloor
 \frac{D_*-t_r(n)+t_r(n-2)+(2d+1)m-dm(m-1)+B_m}{m-1}
 \right\rfloor .
 \end{aligned}
```

**Theorem.** There is $`\xi>0`$, depending only on $`r,\alpha`$, such that for every sufficiently large $`n`$ with $`d^{m-\xi}\le\alpha n/2\le d^m`$,

```math
                 S=2+rm+H+\mathbf1_{\{\alpha=2/r\}}.              \tag{1}
```

In the construction each of $`H`$ users misses one marked vertex per coordinate and sees either one pivot or both. Each user seeing both saves one edge. The term $`B_m`$ counts these users. The two active parts supply $`q^m`$ each. The remaining parts contribute descending powers because their choices at one coordinate must avoid directed cycles.

The [extension below](#6-a-capacity-extension-for-interior-coefficients) also includes some orders just above a power when $`1/r\lt\alpha\lt 2/r`$.

## 1. The construction

We use the following estimates throughout. For $`0\lt \xi\le1`$, $`m=L+O(1)`$ and $`q^m=o(n/L^2)`$. Set $`C=2d/r-\alpha+\alpha\log_d(\alpha/2)>0`$ as in [HIGH.md](HIGH.md). Using $`t_r(n)-t_r(n-2)=2dn/r+O(1)`$ gives

```math
 L(\alpha-H/n)=C+\alpha(m-\log_d(\alpha n/2))+O(1/L).              \tag{2}
```

In particular $`H=\alpha n-\Theta(n/L)`$.

Reserve two nonadjacent pivots $`z_A,z_B`$. Balance the remaining $`n-2`$ vertices in parts labeled $`A,B,1,\ldots,q`$. For every $`s=1,\ldots,m`$ mark one vertex in each part, named $`a_s,b_s,c_{s1},\ldots,c_{sq}`$ respectively. Write $`Q_s=\{c_{s1},\ldots,c_{sq}\}`$. Take all cross edges among the parts with the following deletions.

* Delete $`a_sb_s`$ for every $`s`$. Delete the pairs from $`c_{sq}`$ to marks of every other label in every other coordinate. The marked vertices thus lose $`m+dm(m-1)`$ cross edges.
* Some unmarked vertices, called users, receive words. A letter in position $`s`$ deletes the edge to the mark of that label at $`s`$. In part $`A`$ use the alphabet $`B,1,\ldots,q`$, and interchange $`A,B`$ for part $`B`$. Include every word on $`1,\ldots,q`$ in each part. Also include the constant word on the other active label and its one-coordinate changes. In part $`i\in\{1,\ldots,q\}`$ use every word on the labels strictly larger than $`i`$. All words within a part are distinct.

Both pivots see every mark and every user whose word consists of numerical labels only. All other users, called ordinary, see just their own pivot. There are no further pivot edges. The $`B_m`$ numerical words count users seeing both pivots.

Complete the choice of ordinary words to give exactly $`H`$ users in total. For $`\alpha\lt 2/r`$ split the ordinary users as evenly as possible. The number of users in each active part then equals $`\alpha n/2-\Theta(n/L)`$, fitting both the part and its capacity $`d^m`$. For $`\alpha=2/r`$ fill part $`A`$ except for the marks and **one** nonuser. This takes at most $`n/r\le d^m`$ users. Part $`B`$ gets $`n/r-\Theta(n/L)`$ users. In either case the prescribed words fit since $`q^m=o(n/L^2)`$. Every part has at least two unmarked nonusers except for the indicated singleton.

The edge count is

```math
 t_r(n-2)+2rm+H+B_m-m-dm(m-1)-mH
     =t_r(n-2)+(2d+1)m-dm(m-1)+B_m-(m-1)H .
```

This meets the budget by the definition of $`H`$.

**Clique avoidance.** A forbidden clique requires one pivot, say $`z_A`$, and one vertex of each part. The vertex of part $`q`$ must be a mark $`c_{sq}`$. Thus all marks in the clique have index $`s`$. If any numerical part contributes a user, the user with largest numerical label misses a still larger label at $`s`$, impossible. Hence the clique contains all of $`Q_s`$. In part $`B`$ only $`b_s`$ can then join it, since users there seeing $`z_A`$ miss a member of $`Q_s`$. Neither $`a_s`$ nor any user in $`A`$ can see all of $`Q_s\cup\{b_s\}`$.

**Saturation.** We list a common $`d`$-clique for each kind of missing edge. Statements with $`A,B`$ exchanged apply throughout.

* A pair in one part uses one unmarked nonuser in each other part. The pivot pair uses $`Q_s\cup\{a_s\}`$. The pair $`a_sb_s`$ uses $`Q_s\cup\{z_A\}`$.
* A user in $`A`$ omitting a mark in $`Q_s\cup\{b_s\}`$ uses the remaining marks of this set and $`z_A`$. A user in numerical part $`i`$ omitting $`c_{sj}`$ uses $`z_A,b_s`$, the marks of $`Q_s`$ other than $`i,j`$, and an ordinary user of $`A`$ omitting $`i`$ at $`s`$.
* For a nonuser in $`A`$ missing $`z_A`$ use $`Q_s\cup\{b_s\}`$. For any unmarked vertex of $`B`$ missing $`z_A`$, choose $`s`$ where it sees all of $`Q_s`$. Such an index exists because any ordinary word contains the other active label. Use $`Q_s`$ and an ordinary user of $`A`$ omitting $`b_s`$. For a nonuser of numerical label $`i`$ missing $`z_A`$ use $`b_s`$, all of $`Q_s`$ except label $`i`$, and an ordinary user in $`A`$ omitting $`i`$ at $`s`$.
* For $`c_{sq},b_t`$ with $`s\ne t`$ use $`z_A`$, all of $`Q_s`$ except label $`q`$, and an ordinary user of $`A`$ omitting $`b_s`$ and omitting a numerical label at $`t`$. For $`c_{sq},c_{tj}`$ with $`s\ne t`$ and $`j\lt q`$ use $`z_A`$, the marks of $`Q_s`$ other than $`j,q`$, the constant ordinary word in $`A`$, and a user of $`B`$ omitting $`j`$ at $`s`$ and $`q`$ at $`t`$.

**Twins.** Unmarked nonusers distinguish vertices of different parts and distinguish every part vertex from both pivots. Ordinary users distinguish the pivots. In each part users are distinguished by their omissions and separated from nonusers by pivot adjacency. Each mark has a nonneighbor among unmarked users of another part, unlike any unmarked vertex in its part. Two marks of the same label are distinguished by the prescribed ordinary words, using one changed letter. Thus only the repeated classes of nonusers have twins. This proves the lower bound in (1).

## 2. Net savings and distinct representatives

Take an extremal graph. Let $`\delta`$ be the constant from the rigidity lemma cited below. Choose $`0\lt\xi\lt\min(1,\delta,\delta/(2\alpha),C/(2\alpha))`$, also requiring $`d^\xi\alpha/2\lt1/r`$ if $`\alpha\lt 2/r`$. By (2) and the construction, $`L(\alpha-S/n)\le C+\alpha\xi+O(1/L)`$, so the [rigidity lemma in WINDOW.md](WINDOW.md#1-rigidity-of-the-main-choices) applies. We record what we use.

* There are two active parts $`A,B`$ and pivots $`z_A,z_B`$. Off the pivots, assigning each outside vertex its unique unavailable label extends the complete core to an $`r`$-partite graph with part sizes $`n/r+o(n/L)`$.
* For each $`i=A,B`$ there are $`m`$ disjoint coordinate cliques $`E_{is}`$, each consisting of one labeled outside vertex in every part except $`i`$. They are adjacent to $`z_i`$. Mark the union of these cliques, denoted by $`M`$. Overlap between the two families is allowed.
* In the core of part $`i`$ the ordinary singles see only $`z_i`$ among pivots. Each misses one member per $`E_{is}`$ and no other vertex of a different part. In particular it sees every unmarked vertex outside its own part, apart from the other pivot. Among cliques of outside vertices with labels different from $`i`$, every clique containing no whole $`E_{is}`$ is seen in full by some such ordinary single.

An unmarked part vertex seeing at least one pivot is a user. Denote their total number by $`h`$, of which $`h_{\mathrm s}`$ are single. Every unmarked nonuser sees all vertices of other parts. Indeed a missing cross edge at it would need a common $`d`$-clique with neither pivot and only $`r-2`$ available parts. Thus at most $`r`$ nonusers are single.

A user seeing $`z_i`$ misses at least one mark of a different label from itself in every $`E_{is}`$. For a user in part $`i`$ this follows directly by clique avoidance. In any other part $`j`$, an ordinary single of $`i`$ sees all of $`E_{is}`$ except the label $`j`$, and also sees the user since it is unmarked. Those $`d-1`$ marks together with the two vertices and $`z_i`$ cannot form a clique. Consequently every user has at least $`m`$ missing cross edges to marks.

Call a user **cheap** if it sees both pivots and has exactly $`m`$ missing cross edges to marks. Its type records its part and the set of those missed marks. Each miss belongs to both families, exactly one in each coordinate of each family. Relative to the baseline cost $`m-1`$ per user (missing cross edges to marks less pivot edges gained), only cheap users save an edge.

Form the graph $`R`$ on the users with one edge for each missing cross pair of users. Call a component profitable if it is a tree consisting entirely of cheap singles, including the possibility of a single vertex. Let $`b`$ count these components. In each component the number of cheap singles minus the number of edges is at most zero unless it is profitable, when the difference is one.

**Representative lemma.** One can choose a user in each profitable component so that all their types are different.

Suppose Hall's condition fails, and choose an inclusion-minimal offending family $`\mathcal C`$ of profitable components. It has exactly $`|\mathcal C|-1`$ types in its union since dropping one component restores Hall's condition. Match all but one component to distinct types in them. This covers every type of the family. Pick one representative of each type using these matches.

If some component in $`\mathcal C`$ contains an edge, add this missing pair to the original graph and take a resulting forbidden clique. Replace **all** clique vertices belonging to components of $`\mathcal C`$ by the chosen representatives of their types. The replaced vertices have distinct parts, hence distinct types. Replacements preserve adjacencies to marks, pivots and nonusers. They see every remaining user in the clique since those users are outside the family. They also see each other since the matching puts them in different components. This gives a forbidden clique before adding the pair. If instead all components are isolated vertices, two of them share a type and are twins since both see every user of every other part. Both alternatives are impossible. This proves the lemma.

Write $`p`$ for the number of edges between pivots, $`Z`$ for the number of pivot-to-mark edges, and $`W`$ for the number of missing cross pairs of marks. The preceding accounting gives

```math
 e(G)\le t_r(n-2)+p+Z-W-(m-1)h_{\mathrm s}-(m-2)(h-h_{\mathrm s})+b .               \tag{3}
```

Indeed nonsingle users cost at least $`m-2`$ each, and all savings on single users net of missing user pairs total at most $`b`$.

## 3. The two families must share all common labels

Choose the representatives from the lemma. They are mutually adjacent across distinct parts. For a representative of part $`A`$ or $`B`$, the missed marks are from the $`q`$ numerical labels. In a numerical part they must also avoid the user's own label. Reading letters in the order of the $`A`$ coordinates, each part therefore has at most $`q^m`$ or $`(q-1)^m`$ representatives respectively. In particular

```math
 b\le 2q^m+q(q-1)^m.
```

On the other hand $`h_{\mathrm s}\ge H-O(m)`$ by the construction since $`|M|\le2dm`$. Using $`p+Z=O(m)`$ and $`W\ge0`$ in (3), the budget and the definition of $`H`$ imply

```math
 b\ge B_m-O(m^2).                                                \tag{4}
```

Each active part thus has at least $`q^m-O((q-1)^m+m^2)`$ representatives. Any prescription of letters in one or two positions occurs in each of those parts for large $`m`$, since it has at least $`q^{m-2}`$ possible extensions.

Every numerical mark of every $`A`$ coordinate therefore belongs to a $`B`$ coordinate, and conversely by counting. If a $`B`$ coordinate contained two such marks from different $`A`$ coordinates, we could prescribe both misses in an active representative, impossible. Relabeling coordinates of $`B`$ gives

```math
 E_{As}=Q_s\cup\{b_s\},\qquad E_{Bs}=Q_s\cup\{a_s\},
 \qquad Q_s=\{c_{s1},\ldots,c_{sq}\} .
```

Thus $`|M|=rm`$. The pivots are nonadjacent. Otherwise two active representatives, one per active part omitting the same letter at $`s`$, together with both pivots and the remaining $`q-1`$ marks of $`Q_s`$ give a forbidden clique.

## 4. Numerical labels and the forced missing pairs

For each $`s`$ draw a directed edge $`i\to j`$ when a numerical representative of part $`i`$ omits $`j`$ at $`s`$. These graphs on the numerical labels are acyclic. For a directed cycle, choose one representative per cycle vertex realizing its arrow. Use also a representative of $`B`$ omitting a cycle label there, an ordinary single of $`A`$ seeing all the marks of $`Q_s`$ off the cycle, those off-cycle marks and $`z_A`$. These form a forbidden clique. In particular all the chosen representatives see one another and see every retained mark at $`s`$. They are unmarked, so the ordinary single also sees them all.

Take a topological order at each $`s`$. Let $`u_{si}`$ be the number of labels after $`i`$ in that order. The number of representatives in part $`i`$ is at most $`\prod_s u_{si}`$. By the arithmetic-geometric mean inequality,

```math
 \sum_i\prod_s u_{si}\le \sum_i\frac1m\sum_s u_{si}^m
       =\sum_{j=1}^{q-1} j^m.
```

Thus $`b\le B_m`$. By (4) the total slack here is $`O(m^2)`$. If in one row indexed by $`i`$ two entries satisfy $`x>y`$ with $`x\ge2`$, its slack is at least

```math
 \frac{(x^{m/2}-y^{m/2})^2}{m}.
```

Indeed replace $`x^m,y^m`$ in the mean by two copies of their geometric mean and apply the inequality again. For fixed $`q`$ this is at least $`2^m/(4m)`$ for large $`m`$, contradicting (4). Consequently all orders agree except possibly for interchanging the last two labels. Renumber in the first order. Every part $`i\le q-2`$ has all but $`O(m^2)`$ of the words on $`i+1,\ldots,q`$ among its representatives. The same assertion holds on the full numerical alphabet for each active part.

**Suffix constraint.** For each $`0\le h'\le q-2`$, a clique of marks consisting of one member per label $`h'+1,\ldots,q`$ must lie in a single coordinate. Otherwise, for every part $`i\le h'`$ among the numerical labels choose a representative seeing this clique. To do so, pick two labels in it from different coordinates. At the coordinate of each of these labels omit the other one. At the other coordinates choose either of these two labels. This gives at least $`2^{m-2}`$ suitable words, so some representative works. A representative of $`B`$ seeing the clique exists for the same reason. Add an ordinary single in $`A`$ seeing it and add $`z_A`$. The representatives have distinct parts, and the ordinary single sees all of them. Together the vertices form a forbidden clique, proving the constraint.

For each $`s\ne t`$ and $`i\lt q`$, the mark $`c_{si}`$ must therefore miss a member of $`Q_t`$ with label larger than $`i`$. This accounts for $`(q-1)m(m-1)`$ distinct missing pairs, each counted from its lower label.

For each $`s\ne t`$, the mark $`b_s`$ must miss a member of $`Q_t`$. Otherwise $`\{b_s\}\cup Q_t`$ is a clique containing no whole $`A`$ coordinate. Some ordinary single in $`A`$ sees it, giving a forbidden clique with $`z_A`$. The same reasoning applies to $`a_s`$. This gives $`2m(m-1)`$ more missing pairs, for $`dm(m-1)`$ in all.

There are $`2dm`$ required pivot-to-mark edges. The only further possibilities are $`z_Aa_s`$ and $`z_Bb_s`$. Either forces $`a_sb_s`$ to be absent, by clique avoidance with $`Q_s`$. Thus each coordinate saves at most one net edge beyond the required incidences. In (3) we now have

```math
                  p+Z-W\le(2d+1)m-dm(m-1).
```

Since $`b\le B_m`$, it follows that $`h_{\mathrm s}\le H`$.

## 5. Vertices missing both pivots

For the endpoint $`\alpha=2/r`$, the same computation bounds $`(m-1)h_{\mathrm s}+(m-2)(h-h_{\mathrm s})`$ by $`(m-1)H+O(m)`$. As $`h_{\mathrm s}\ge H-O(m)`$, we have $`h\le H+O(m)`$. By (2), $`h\le 2n/r-\gamma n/L`$ for some fixed $`\gamma>0`$. Two parts each having at most one unmarked nonuser would require $`2n/r-o(n/L)`$ users, impossible. Thus at most one nonuser is single.

When $`\alpha\lt 2/r`$, there are at least two unmarked nonusers in every part. To verify this, first note that $`h-h_{\mathrm s}=O(m)`$ as above. Outside the core there are $`o(n)`$ vertices. Among the core singles, at most $`d^m\le d^\xi\alpha n/2`$ per part are ordinary, by the rigidity lemma. We show that only $`o(n)`$ see another part's pivot.

Indeed the total number of missing cross pairs off the pivots is at most $`D_*+2n`$ by the edge budget. The $`h`$ users already account for $`mh\ge D_*-O(n)`$ distinct missing pairs to marks by (2). Hence the sum over core users of the numbers of their cross misses above $`m`$ is $`O(n)`$, counting any additional pair at most twice. But by [Section 2 of WINDOW.md](WINDOW.md#2-cost-of-using-another-parts-pivot), in a class of $`s'`$ core singles in one part with fixed pivot neighborhood including a foreign pivot, the mean number of such cross misses, before subtracting $`m`$, is at least

```math
 \log_d s'+(1-\log_d(d-1))m .
```

A class of positive limiting proportion would therefore give $`\Omega(nL)`$ excess along a subsequence. There are only boundedly many classes. This proves the claim and leaves a positive fraction of nonusers in every part.

There are at most $`2+rm`$ singles among pivots and marks. Adding the bounds on single users and nonusers proves (1).

## 6. A capacity extension for interior coefficients

For $`1/r\lt\alpha\lt2/r`$, the conclusion of (1) still holds under the weaker size tests

```math
 |\log_d(\alpha n/2)-m|\le\xi,\qquad H\le 2d^m+\sum_{j=1}^{q-1}j^m .
```

Indeed (2) remains valid and $`\alpha\xi\lt C/2`$ keeps $`H=\alpha n-\Theta(n/L)`$. After assigning the users in numerical parts there are at most $`2d^m`$ users left to split evenly in the two active parts, so neither exceeds $`d^m`$, even with an odd total. The proof of the upper bound used only the absolute logarithmic distance and the construction. These tests include orders just above a power. For instance take $`n=\lfloor 2d^m/\alpha\rfloor+1`$.

The [endpoint argument](ENDPOINT.md) gives an exact budget test for the extra single vertex under these same size tests at $`\alpha=2/r`$.

## Verification and scope

[`TwinRepresentatives.lean`](TwinRepresentatives.lean) proves the representative lemma from Section 2 for any finite family of pairwise disjoint nonempty blocks of single vertices in a maximal clique-free graph. It uses a map to a graph of types. Every adjacency must be permitted by that graph, and all permitted adjacencies from a block to its exterior must occur. Here the blocks are the profitable components. Give every user its part, its pivot contacts and its missed cross marks as type, and give every other vertex its own type. Allow every pair of user types from different parts. For all other pairs of types use their actual adjacency, which is well-defined since nonusers see all cross users. The hypotheses hold by the definition of the missing-pair graph. The Lean proof matches the argument by replacing all vertices in the offending family simultaneously. The pullback by this replacement map is clique-free and contains the original graph, hence agrees with it by maximality. Two replaced vertices of the same type would then be twins.

The integer formula, the identification of the blocks and types, the asymptotic inputs and the construction are written arguments. This is a partial verification. To reproduce the checks from the repository root with the pinned Lean dependencies built, run

```sh
python3 -I -B research/tyomkyn-uzzell-tradeoff/check_double.py
cd lean
lake env python3 -I -B ../research/tyomkyn-uzzell-tradeoff/verify_representatives.py
```

The [finite checker](check_double.py) reuses the [earlier graph checker](check_examples.py). For the principal theorem it checked 27 graphs in ranks four through seven up to order 354 for deficit, exact single set, clique avoidance and every missing edge, with no saturation additions. It also tested the arithmetic bound over 36,784 choices of coordinate orders after fixing the first. These tests concern the proof components and do not establish optimality at small orders.

The [Lean verifier](verify_representatives.py) compiled the module with warnings as errors, checked the signature of `TwinRepresentatives.exists_distinct_types` and replayed it with `leanchecker`. Lean 4.35.0 with [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) reported only `propext`, `Classical.choice` and `Quot.sound`. The proof uses Mathlib's [finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/Hall/Finite.lean).
