# Localizing the crossed graph in the distinct-products problem

**Partial theorem for [Erdős 425(ii)](https://www.erdosproblems.com/425).** At every fixed even order $`r\ge4`$, one can obtain the requested exponent on the part of the three-factor obstruction admitting sufficiently economical additive labels. This includes arbitrary restrictions of abelian group tables, even with a power loss in the label multiplicities or in the number of sums per third coordinate. More generally, for each partition of the crossed graph with controlled mean part size, the triples that retain enough partners inside parts are within the error budget. Excluding the remaining triples is open.

Throughout, the integer products of two different $r$-element subsets of $`A\subseteq\{1,\ldots,n\}`$ must differ. Put
```math
 \alpha=\frac12+\frac1{2r},\qquad \beta=1-\alpha .
```
By the [even-order reduction](even-reduction.md), we may put aside at most $`\pi(n)+O_r(n^\alpha)`$ elements and write the others as $`xyz`$ with $`x\le y\le z\lt n^\beta`$. The triples are linear, meaning that any two coordinates determine at most one triple. Use this increasing order when choosing the factorizations, before the reduction removes repeated pairs. In any subfamily, two disjoint collections of $r$ triples cannot have equal coordinate multisets.

Place the triples in boxes
```math
 X/2\lt x\le X,\quad Y/2\lt y\le Y,\quad Z/2\lt z\le Z
```
with $`X\le Y\le Z`$ powers of two, $`XYZ\le8n`$, $`Z\le 2n^\beta`$. In one box let $U,V$ be the sets of first and second coordinates. Write $d_z$ for the number of triples with third coordinate $z$.

## A criterion that allows collisions

Select any subfamily in each box. The choice of subfamily, abelian group $G$ and maps $`f:U\to G`$, $`g:V\to G`$ may depend on the box. For a selected subfamily define
```math
 S=\#\{(z,f(x)+g(y)):(x,y,z)\text{ selected}\},\quad
 b_t=\#\{(x,y)\in U\times V:f(x)-g(y)=t\}.
```
For the difference counts use all coordinate pairs, even those that do not occur in any triple. The following conditions suffice, with parameters $`L,B\ge1`$ also allowed to vary by box.
```math
 S\le LZ,\qquad \sum_t b_t^2\le B X^2Y,\qquad L^r B^2\le n^{1/3}.
 \tag{1}
```
**Conclusion.** The total number of selected triples, summed over all boxes, is $`O_r(n^\alpha)`$. The conclusion holds with a constant multiple in the last inequality if the implied constant may depend on that multiple. In particular, if every box admits (1) for all its triples then
```math
 |A|\le \pi(n)+O_r(n^{1/2+1/(2r)}).
```

For example, assume each $z$ determines the sum, and no value of $g$ has more than $`n^{1/6}`$ preimages. Then each $`b_t\le X n^{1/6}`$, and since their sum is at most $XY$, one can take $`L=1,B=n^{1/6}`$. If $g$ is injective, one can instead allow up to $`n^{1/(3r)}`$ different sums per $z$. There is no injectivity requirement on $f$ in either statement.

With one sum per $z$ and injective $g$ the triple contribution is in fact
```math
 O_r\left(n^{1/2+1/(3r)}\right).
```
This applies after arbitrary separate relabelings of an abelian group table. The improvement here is for the linear triples alone. The earlier discarded elements still require the stated $`\pi(n)+O_r(n^\alpha)`$ term.

## Internal edges in an arbitrary partition

In one box put a graph on $`U\times V`$. For two distinct triples sharing their third coordinate, use the edge
```math
 (x,y')\quad\text{to}\quad(x',y)
 \quad\text{of color } z,\qquad
 (x,y,z),(x',y',z)\text{ in the box}.
```
This uses just one undirected copy of the [earlier crossed construction](rainbow-bound.md#crossing-the-two-small-coordinates). Linearity excludes loops, and the unordered pair of endpoints recovers the two original first-second pairs. Hence there is at most one such edge. Given a vertex and a color, linearity on the first and third coordinates and on the second and third coordinates determines the other vertex. Thus the coloring is proper.

Giving vertex $`(u,v)`$ the weight $u/v$, a step on an edge has weight ratio $`xyz/(x'y'z)`$ or its inverse. In a rainbow cycle of length $r$ these ratios telescope, and the colors distinguish all the underlying pairs of triples. The two products would be equal with all $2r$ integers distinct. So there is no such cycle. Equivalently one can use formal indeterminates for the three parts and obtain the forbidden equal multisets directly.

Partition the vertex set arbitrarily into parts of sizes $b_t$, and let $I$ count edges with both endpoints in the same part. If $`\sum_t b_t^2\le B X^2Y`$, then
```math
 I\ll_r \sum_t b_t^{1+2/r}
 \le \left(\sum_t b_t\right)^{1-2/r}
      \left(\sum_t b_t^2\right)^{2/r}
 \le XY(BX)^{2/r}.
 \tag{2}
```
Indeed, apply [Janzer, Theorem 1.4](https://arxiv.org/pdf/2006.01062#page=2) with cycle length $r$ within each part and use Hölder's inequality.

For the additive labeling partition take the vertex label $`f(u)-g(v)`$. The endpoints lie in one part exactly when
```math
 f(x)+g(y)=f(x')+g(y').
```
If $m$ triples were selected and the $S$ sum classes have sizes $a_i$, then
```math
 m^2\le S\sum_i a_i^2\le LZ(m+2I).
```
Here the diagonal contributes $m$, and each distinct unordered pair in a sum class gives a different internal edge. Solving the quadratic gives
```math
 m\ll_r LZ+\sqrt{XYZ}\,L^{1/2}(BX)^{1/r}.
 \tag{3}
```

The same estimate holds without any additive labels for the following count. Given the partition, call a partner of $`(x,y,z)`$ any $`(x',y',z)`$ for which the crossed endpoints lie in the same part, including the triple itself. Count the triples having at least $`d_z/L`$ partners. If their counts over $z$ are $p_z$ with total $m$, then
```math
 m^2/Z\le \sum_z p_z^2\le\sum_z p_z d_z\le L(m+2I).
```
Thus the proof places a restriction on how many triples can have a large fraction of their partners inside any prescribed small parts. For example with $`B=n^{1/6}`$ and $L=1$ we can take as parts all connected components of order at most $`Xn^{1/6}`$ and split every other component into singletons. Apart from $`O_r(n^\alpha)`$ triples across the boxes, each triple then participates in a crossed edge in a component larger than $`Xn^{1/6}`$ in its box. The statement holds for every fixed choice of the partitions, without asserting one exceptional set for all of them.

## Summing the boxes at the endpoint

By (1), $`L\le n^{1/(3r)}`$. The first terms of (3) sum to at most
```math
 O_r(n^{\beta+1/(3r)}(1+\log n)^3)=o(n^\alpha).
```
For the second terms, $`L^{1/2}B^{1/r}\le n^{1/(6r)}`$. Put $`XYZ=2^t`$, $`Y/X=2^i`$, $`Z/Y=2^j`$. Then
```math
 \sqrt{XYZ}\,X^{1/r}
 = 2^{t(1/2+1/(3r))}\,2^{-(2i+j)/(3r)} .
```
The three indices determine the box. Summing first over $`i,j\ge0`$ and then over $`2^t\le8n`$ gives $`O_r(n^{1/2+1/(3r)})`$. Together with the prefactor this is the desired power without a logarithmic loss. In the injective one-sum case the prefactor is one and $`\beta\lt 1/2+1/(3r)`$, giving the sharper assertion.

## Scope and checks

[The source audit](sources.md) distinguishes the orders and the disjoint-product convention. This argument reuses the [crossed graph](rainbow-bound.md) and the reduction already in the repository, and applies the cycle theorem on difference classes. The [earlier rectangle argument](rectangles.md) for order four allows noncommutative tables. Neither the additive corollary here nor the earlier rectangle argument covers general linear systems. The input from [Erdős, equation (10.3)](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=15) remains the target for unrestricted higher orders. Follow-up searches on 12 December 2026 using the source and Pach's identifiers, rainbow cycles, partial Latin tables, abelian labels and trades did not find a resolution of that target. No independent review or Lean verification is claimed.

Run `python3 -B check_localization.py` in this directory. The [checker](check_localization.py) tests the sum/difference identity, simplicity, properness, the partner inequalities and the logarithmic-scale arithmetic on finite examples. It tests these identities also on tables with trades. On 12 December 2026 it covered 32,944 binary labeling cases, including 22,200 with internal edges, and 4,730 scale checks. It does not attempt to verify the general rainbow-cycle theorem.
