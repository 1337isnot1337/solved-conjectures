# Monochromatic sails can all meet a small set

[Multicolor sail problem](README.md) · [Author audit](MIXED-AUDIT.md) · [Finite checks](check_mixed.py) · [Issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852)

A sail consists of a transversal block and the three blocks joining its points to a common outside center. For every sufficiently large $N$ congruent to $1$ or $3$ modulo six there is a Steiner triple system of order $N$, a coloring of its blocks with **45 colors**, and a set $Z$ of points such that **every monochromatic sail uses at least three points of $Z$**. For an absolute $c>0$ put
```math
 F(N)=\exp\left(c\left(\frac{\log\log N}{\log\log\log N}\right)^2\right).
```
We can take $|Z|\le N/F(N)$ and have at most $N^3/F(N)^2$ monochromatic sails in total. In particular there are at most $N/(3F(N))$ pairwise vertex-disjoint monochromatic sails, even when the copies need not have the same color. The function $F$ eventually exceeds every fixed power of $\log N$.

This rules out both a positive density of copies and a linear packing for arbitrary hosts and arbitrary fixed palettes. Compare the [random-host theorem](random-systems.md) and the [two-color result](../steiner-triple-system-sail/PROOF.md). The existence of **one** monochromatic sail for every fixed palette and every large host is [Sárközy's Problem 1.3](https://real.mtak.hu/162638/1/98.pdf#page=2), following [Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf). That question remains open here.

## The matching construction

Partition a set into $q$ cells, each with at most $m$ points. We will color all pairs between different cells with nine colors and partition them into at most $30qm$ [admissible matchings](https://github.com/1337isnot1337/solved-conjectures/blob/cbf1eafd6c16c58ded203749fac65383d9ef2169/research/multicolor-steiner-sail/matchings.md). In particular, for any pair in a matching, no other endpoint of that matching sees both points of the pair in its color. Edges left uncolored play no role in this condition.

### Labels using powers of two and three

Choose powers $h_2$ of two and $h_3$ of three, both greater than one. Put
```math
 L=h_2h_3-1,\qquad q=\binom{2L}{L},\qquad
 D_p=\binom{2L}{h_p-1}\quad(p=2,3).
```
Index the cells by the $L$-subsets $A$ of $[2L]$. Let $v_p(A)$ be the indicator vector of all $(h_p-1)$-subsets contained in $A$, in the common coordinate set of size $D_p$. Thus
```math
 v_p(A)\cdot v_p(B)=\binom{|A\cap B|}{h_p-1}
 \equiv [\,|A\cap B|\equiv -1 \pmod {h_p}\,]\pmod p .
```
Indeed, in characteristic $p$ the factor $(1+X)^{h_p}$ equals $1+X^{h_p}$. Taking the coefficient of $X^{h_p-1}$ proves the congruence by reducing the exponent modulo $h_p$. Self-products are one. If both tests give one then $h_2h_3$ divides $L-|A\cap B|$, so $A=B$. This use of restricted intersections follows the construction in [Alon, *The Shannon capacity of a union*, Section 3](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), related to [Grolmusz's construction modulo six](https://www.cs.utexas.edu/~danama/courses/codes/grolmusz.pdf).

Suppose
```math
 4^{1+D_2}\le m,\qquad 3^{D_3}\le m .
```
Use vector spaces over the fields of orders four and three, of the smallest dimensions with cardinality at least $m$. Their sizes are less than $4m$ and $3m$. Pad the vectors below with zeros as necessary. In each space label the points of each cell injectively by vectors $x$. The injections can be unrelated between fields and can be reused in different cells.

### Three tests in characteristic two

Write $\mathbb F_4=\mathbb F_2[\omega]$ with $\omega^2+\omega+1=0$. On the first space use the alternating form
```math
 B(X,Y)=\sum_{i\ne j} X_iY_j .
```
Set $g(A)=(1,v_2(A))$ with zero padding. Its coordinate sum is zero. Hence $B(g(A),g(B'))=1+v_2(A)\cdot v_2(B')$ for any cell labels $A,B'$.

For $\lambda$ in $0,1,\omega$, translate the labels of cell $A$ to $X=x+\lambda g(A)$. For two points the value $P(\lambda)=B(X,Y)$ is quadratic or lower. Its quadratic coefficient is
```math
 \omega^2 P(0)+\omega P(1)+P(\omega).
```
For each summand, test whether its constant coordinate in the basis $1,\omega$ is one. Each of the three tests has a separate color. If the two cell indicators have dot product zero modulo two then the displayed sum is one, so some test succeeds.

For a fixed test the resulting bit is an alternating biadditive form $b(X,Y)$. Group the edges assigned to this test by the sum $U=X+Y$ and by the sum of their two cell indices modulo $q$, using any numbering from zero to $q-1$. A point and these two sums determine the other cell and then its point, so each group is a matching. Every endpoint $P$ of this matching satisfies $b(P,U)=1$. If $P$ saw both $X$ and $Y$ in the same color this bit would be $1+1=0$. This proves admissibility at a cost of at most $3\cdot4qm$ matchings.

### Six tests in characteristic three

In the second space put $Q(X)=\tfrac12\sum_i X_i^2$. For $\lambda$ in $\mathbb F_3$ use the translation $X=x+\lambda v_3(A)$. The quadratic coefficient of $Q(X-Y)$ in $\lambda$ is
```math
 Q(v_3(A)-v_3(B'))=1-v_3(A)\cdot v_3(B').
```
If the indicators have dot product zero modulo three then one of the three evaluations is nonzero. Use a color for each $\lambda$ and each nonzero value $s$ of the evaluation. Assign each intercell pair to its first successful test in any fixed order across the two fields. The label congruences ensure this is possible.

Group the pairs of one color by the same two sums as before in the appropriate spaces. If $P$ is an endpoint with partner $P'$ and $XY$ is a matched pair, then $X+Y=P+P'$ and
```math
 2Q(X-P)+2Q(Y-P)=Q(X-Y)+Q(P'-P)=2s .
```
Thus $Q(X-P)$ and $Q(Y-P)$ cannot both equal $s$. Again the matchings are admissible. This costs at most $6\cdot3qm$ matchings, giving the claimed total.

## Choice of parameters

For large $N$ take $a=\lfloor(\log\log N)/(10\log\log\log N)\rfloor$ and let $h_p$ be the largest power of $p$ at most $a$. Then $a^2/6-1\le L\le a^2$, so $\log q=\Theta(a^2)$ by the binomial theorem. Also
```math
 \log D_p\le a\log(2a^2)\le \tfrac13\log\log N
```
eventually. In particular $q=N^{o(1)}$. Put $b=240$, $M=\lceil N/b\rceil$ and $m=\lceil M/q\rceil$. Both space-size conditions hold for all sufficiently large $N$, since $\log m\sim\log N$. We have $qm\le M+q=(1+o(1))M$.

## From pairs to blocks at every large admissible order

Split the $N$ points as evenly as possible into $b$ groups, indexed by a side in $`\{0,1\}`$ and a residue modulo 120. Within each group use $q$ cells as equal as possible and the matching construction above. Give the pairs within cells a tenth color. Use at most $m$ matchings for this color by numbering the points in each cell injectively modulo $m$ and grouping pairs by their sum modulo $m$ across all cells of this group. These last matchings need not be admissible.

For each group assign its at most $30qm+m$ matchings injectively to helper points in the 32 groups on the opposite side at forward offsets one through 32. Their combined size is at least $32\lfloor N/b\rfloor$, which suffices for large $N$. For each pair $xy$ in a matching assigned to $z$ make a block $xyz$ colored by the side of the source group and the color of the matching. This uses 20 colors. Let $Z$ be the union over source groups of the helpers assigned to the tenth color. Then $|Z|\le bm$.

Every pair inside a group is used once. A cross pair is used at most once because the offsets exclude reciprocal assignments, each helper serves at most one matching of a given source group, and that matching is vertex-disjoint. Each vertex loses at most $2(M-1)$ incident pairs in its own group's construction and at most $32M$ while serving as a helper. The remaining graph therefore has minimum degree at least $N-1-34M$, eventually greater than $0.857N$. Its degrees are even and its edge count divisible by three because $N$ is admissible and we removed edge-disjoint triangles. [Dukes and Horsley, Theorem 3](https://arxiv.org/pdf/1908.11076v2#page=2), with $\epsilon=0.005$, gives a triangle decomposition for sufficiently large orders.

Every new triangle meets three distinct groups. Label the 240 groups by distinct words in $\mathbb F_3^5$. Use one fresh color for each of the five coordinates and the 20 forms $x_i\pm x_j$ with $i\lt j$. For each triangle choose a form giving three distinct values on its group labels. To see that one exists, subtract the first word from the other two, obtaining distinct nonzero words $u,v$. If a coordinate gives opposite nonzero values it works. Otherwise $u,v$ agree on their common support. Interchange them if needed and choose $j$ where $u_j\ne0=v_j$ and $i$ with $v_i\ne0$. One of $x_i\pm x_j$ sends $u$ to $-v_i$ and $v$ to $v_i$. Changing the overall sign does not affect separation. This proves the claim.

## Counting the sails

For a fresh color each block uses all three values of its form. A center cannot see a point of its own value in that color, so no such sail exists.

In one of the first 20 colors a center must be on the source side, since two helper-side points are never paired in that color. If the transversal is $xyz$ with helper $z$, the center must then lie in the group of $x,y$ to see them, and must be in the matching assigned to $z$ to see $z$. For the first nine tests admissibility excludes this. For the tenth color the center lies in the same cell as $x,y$. The three spokes all use helpers in $Z$, and those helpers are distinct since a point pair lies in just one block. A sail is determined by its transversal and center. There are therefore at most $bq\binom m2 m$ monochromatic sails. As $bm=(1+o(1))N/q$, these bounds give the theorem on taking $c$ sufficiently small.

The [check script](check_mixed.py) checks all 252 cell labels at powers two and three, both interpolation rules, the no-triangle condition directly in two small vector spaces, and all pairs of translated nonzero group labels. The all-orders argument uses the decomposition theorem, with no effective order threshold asserted here.

The argument leaves the within-cell matching problem unresolved. In particular the tenth color can create sails. This is a written partial result by Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent mathematical review or Lean verification is claimed.
