# Stability at the three-uniform endpoint under simultaneous extensions

[Uniform separation theorem](PROOF.md) · [Endpoint project](README.md) · [Original boundary construction](THREE.md) · [Concentration theorem](radial.md) · [Two-row bound](two.md) · [Local counts](links.md) · [Finite check](check.py) · [Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Research result, 12 December 2026.** The three-uniform question of [Erdős, p. 158](https://users.renyi.hu/~p_erdos/1979-17.pdf#page=6) remains open. The earlier derivative test left open the possibility of a higher-order gain, even with just one extra vertex. Here we exclude gains of **any order**, with any number of extra vertices, in an explicit neighborhood of every positive balanced weighting on three or more rows. We also restrict the possible limits of vertex-minimal examples when the number of rows varies.

For a finite simple 3-graph $`G`$, put $`P_G(x)=\sum_{uvw\in G}x_u x_v x_w`$ and let $`L(G)`$ be its maximum at nonnegative weights of total three. Call a vertex set a witness if its induced graph has $`L>1`$. A single edge has maximum one. A sequence of maxima approaching one strictly from above would disprove the jump at $`2/9`$.

In $`H_n`$ each row has colors $`a,b,c`$ in cyclic order. The triples are rainbow triples on one or three distinct rows and all $`a_i b_i b_j,b_i c_i c_j,c_i a_i a_j`$ with $`i\ne j`$. Write $`u(s)`$ for the weighting giving each vertex in row $`i`$ weight $`s_i`$ and giving all remaining vertices zero, where $`s_i>0`$ and $`\sum_i s_i=1`$.

**Local theorem.** Suppose $`G`$ induces $`H_n`$ on the old vertices, $`n\ge3`$, and has no witness on at most seven vertices. Put $`m=\min_i s_i`$. For all nonnegative weightings of total three,

```math
\lVert x-u(s)\rVert_1\le m^2/12
\quad\Longrightarrow\quad P_G(x)\le1.
```

There is no bound on the number of new vertices or on the number of edges using two or three of them. The radius depends on the row masses. A separate [necessary condition for minimal witnesses](links.md#varying-the-number-of-rows) does not use the smallest mass. If their maximizing weights approach such balanced vectors in total absolute difference, then along any subsequence with a row of mass bounded away from zero, two rows must approach masses $`1/2,1/2`$ with negligible mass elsewhere. The subsequent [quadratic criterion](radial.md) excludes that alternative once the orders tend to infinity. For the equally weighted two-row graph, [eight vertices suffice](two.md) to witness any positive quadratic coefficient along a feasible direction when every outside link is tight and the three small configurations are absent.

**Further result.** The [uniform separation theorem](PROOF.md) excludes concentration of vertex-minimal witnesses of order greater than eight on this family, even under perturbations that preserve the prescribed edges on three independent row draws with probability approaching one. It uses the [additional finite tests](diffuse.py).

## 1. A polynomial bound for arbitrary directed bipartite relations

The following inequality supplies the cubic part of the proof. Partition a weighted vertex set into classes of colors $`a,b,c`$ with totals $`A,B,C`$. Allow arbitrary arcs from the first class to the second, the second to the third and the third to the first. For a vertex $`v`$ let $`q_v`$ be its total out-neighbor weight. Sum over directed triangles once, with colors in order. With the cyclic sum acting on all three classes, set

```math
\Phi=ABC+
\sum_{\mathrm{cyc}}\sum_{v\in a} x_v q_v(B-C-q_v)
+3\sum_{v\to w\to z\to v}x_vx_wx_z.
```

**Lemma.** For total mass $`S`$, we have $`\Phi\le (S/3)^3`$.

**Proof.** Delete zero weights. Define

```math
f(r,t,h)=rt(B-C-t+h)+th(C-A-h+r)+hr(A-B-r+t).
```

For each directed triangle $`v,w,z`$ of colors $`a,b,c`$ introduce a row of entries $`(r,t,h)=(q_z,q_v,q_w)`$ with multiplicity $`\lambda=x_vx_wx_z/(q_v q_w q_z)`$. In the first color the rows using $`v`$ consume mass

```math
\sum_{v\to w\to z\to v}\lambda r
=x_v\sum_{w:v\to w}\frac{x_w}{q_v}
          \sum_{z:w\to z,\ z\to v}\frac{x_z}{q_w}
\le x_v ,
```

taking the sum as zero when $`q_v=0`$. The same holds in the other colors. Write $`y_v`$ for each remaining mass. Then exactly

```math
\Phi=ABC+\sum_{\text{rows}}\lambda f(r,t,h)
+\sum_{\mathrm{cyc}}\sum_{v\in a} y_v q_v(B-C-q_v).
```

Indeed the first summand of $`\lambda f`$ uses the allocated mass $`\lambda r`$ with $`q_v=t`$, and the three positive cubic terms together restore $`3\lambda rth`$.

Now treat this last expression as a polynomial in the independent row entries and remainders, keeping the multiplicities and the parameters of the remainder terms fixed. The totals are the sums of all row entries with multiplicities and all remainders in the respective colors. No integrality or lower bound on a multiplicity is required.

Increase each entry of a single row at rate one. Each total increases at rate $`\lambda`$, so all differences of totals are unchanged. Dividing the derivative by $`\lambda`$ gives

```math
AB+BC+CA+(\partial_r+\partial_t+\partial_h) f
=XY+YZ+ZX\le S^2/3,
```

where $`(X,Y,Z)=(r+C-h,t+A-r,h+B-t)`$. This follows by expanding with the differences of totals fixed. The three expressions sum to $`S`$. Since $`S`$ increases at rate $`3\lambda`$, the derivative of $`(S/3)^3`$ is $`\lambda S^2/3`$. Thus decreasing all entries equally until one vanishes can only decrease the gap between the proposed upper bound and the polynomial. Do so in every row.

With one entry zero the positive cubic terms in that row vanish. The inequality $`q(D-q)\le(D_+)^2/4`$ for $`q\ge0`$ now gives the bound

```math
ABC+\tfrac14\big[A(B-C)_+^2+B(C-A)_+^2+C(A-B)_+^2\big]
\le (S/3)^3.
```

For completeness, rescale the totals to sum three if $`S>0`$. Up to rotation, when $`B\ge A\ge C`$ the expression is $`A(3-A)^2/4\le1`$. When $`A\ge B\ge C`$ there is the additional term $`C(A-B)^2/4`$. Here $`A-B\le3(A-1)/2`$ and $`9C/4\le9(3-A)/8\le4-A`$, so this extra term is at most $`(4-A)(A-1)^2/4=1-A(3-A)^2/4`$. This proves the lemma. $`\square`$

The choices of multiplicities come from splitting each vertex mass according to a two-step walk which closes a directed triangle. They let us reuse the [row inequality](THREE.md) even when the arcs do not form disjoint complete blocks.

## 2. Tight links and pair completions

Call the link of a new vertex tight if its derivative at $`u(s)`$ equals one. By the [link analysis](links.md), every other new vertex has derivative at most $`1-(1-1/\sqrt2)m^2`$. A tight link on the old vertices is of one of two types.

* A **copy** has exactly the link of a particular old vertex, including no pairs containing that old vertex.
* A **fresh** vertex has the link of a particular color in one more row of $`H_{n+1}`$, restricted to the old vertices.

Use these colors for the new vertices. Relative to row $`i`$, keep the color of the three old vertices in the row and their copies, and shift all other colors forward by one. The resulting color of each vertex specifies the pair it completes in the row, namely the pair omitting that color.

Two tight vertices have no completion in row $`i`$ if their shifted colors agree, and at most one if they differ. For the first assertion the vertices complete the same pair. A completion at the omitted color makes an edge among the neighbors of that pair. A completion at either other color gives three edges on four vertices. For the second assertion two completions would give five edges on the row and the two vertices. These are [forbidden configurations](THREE.md#one-new-vertex).

Call a pair of tight new vertices **saturated** if it attains these bounds in every old row. Its completions then obey the following rules.

1. If one vertex is a copy, replace it by the corresponding old vertex to compute the completions. Replace both if both are copies. A repeated old vertex gives none.
2. Two fresh vertices of the same color have no old completions. For fresh vertices of successive colors $`a,b`$ there are exactly two choices. Take color $`c`$ in every old row, or take color $`b`$ in every old row. In the latter case draw the arc $`a\to b`$ between them. Rotate the rule for the other color pairs.

On each old row, including its copies, draw all arcs from each color to the next. Use no other arcs except those just prescribed for saturated fresh pairs. In particular defective fresh pairs have no arc. We compare the graph on the old and tight vertices with $`\Phi`$ for this system.

* On a rainbow triple the coefficient of $`\Phi`$ is $`1-k+3\,\mathbf 1_{\{k=3\}}`$ for $`k`$ arcs on the triple.
* On a triple of two colors it is one precisely if the singleton has an arc to exactly one of the other two, and zero otherwise.
* A monochromatic triple has coefficient zero. There are no repeated-variable monomials, since in $`q_v(B-q_v)`$ the two factors use disjoint vertices.

In particular $`\Phi`$ agrees with the graph on triples containing at most one new vertex. On triples containing two new vertices and one old vertex it gives exactly the prescribed completions for saturated pairs. For every defective pair it still gives one completion in each row with different shifted colors and zero in the others. These facts follow from the edge rules of $`H_n`$ with copies, treating a pair of fresh vertices as belonging to the same extra row when joined by an arc and to distinct extra rows otherwise.

**Triple restriction.** On three tight new vertices with all three pairs saturated, the coefficient of $`\Phi`$ is nonnegative and at least the indicator of an actual edge.

Here and in the two saturation rules we use the exact [finite check](check.py). We detail its scope to explain why three old rows suffice. Restrict to any three old rows containing all rows represented by copies in the pair or triple under test. Fresh vertices stay fresh. For a pair, the bounds on completions give at most $`3^3`$ possibilities. With the first vertex fixed to color $`a`$ in the first row or color $`a`$ fresh, all twelve types for the other are tested. Row permutation and cyclic rotation justify this normalization. For a pair of fresh vertices the choice has to agree on every pair of rows, since these fit into three. Every prescribed row for a pair involving copies can also be tested together with the at most two represented rows.

For a triple with a copy we put that copy first, in the first row and color $`a`$, and take an unordered pair of further types with repetition. For all-fresh triples the four representatives are $`aaa,aab,abb,abc`$. The checker tries every prescribed completion pattern, first excluding a negative coefficient even without the triple, then excluding the triple itself whenever its coefficient is below one. It uses just the three forbidden configurations, each tested by its defining condition. Missing old edges among the tested vertices would invalidate this argument, which is why the theorem assumes the induced copy of $`H_n`$.

## 3. Proof of the local theorem

Write $`d=\lVert x-u(s)\rVert_1\le m^2/12`$. Each partial derivative is a link polynomial, whose own first derivatives lie between zero and three on the simplex. Moving a distance $`d`$ in total absolute difference changes its value by at most $`3d/2`$, since the positive and negative changes of the coordinates each sum in magnitude to $`d/2`$.

If there is positive mass on a non-tight new vertex, some old coordinate lies below its value at $`u(s)`$. Transfer mass from the former to the latter until the former vanishes or the latter reaches its prescribed value. The distance does not increase. Every old derivative was one at $`u(s)`$, so the difference of the receiving and giving derivatives along the transfer is at least

```math
(1-1/\sqrt2)m^2-3d>0 .
```

We may therefore remove the entire non-tight mass. For the resulting vector, still denoted by $`x`$, let $`T`$ be the total mass of new vertices. We have $`T\le d/2`$.

For a defective pair $`v,w`$ the discrepancy on triples completed by old vertices at the old weights of $`u(s)`$ is at most $`-m`$ after factoring out $`x_vx_w`$, since at least one required completion is missing. Replacing the old weights by their current values adds at most $`d`$ to this bound. On triples with three new vertices a positive discrepancy requires a defective pair, and is at most two in the coefficient. Charging to all such pairs gives

```math
P_G(x)-\Phi(x)
\le(-m+d+2T)\sum_{\{v,w\}\ {\mathrm{defective}}}x_vx_w
\le0 .
```

The lemma gives $`\Phi(x)\le1`$, proving the result. $`\square`$

## Scope and checks

Run `python3 -I -B check.py` here and `python3 -I -B three_check.py` in this directory. The first checker reuses the original three-row link masks and checks the additional conditions directly. The polynomial inequality and transfer arguments are by hand. No independent review, refereeing or Lean verification is claimed.

The source and literature screen is recorded in the [claim](https://github.com/1337isnot1337/solved-conjectures/issues/1383#issuecomment-7655806084). The endpoint was posed separately in uniformity three and remains outside the [four-uniform result](../erdos-1075-uniformity-four/PROOF.md). The new claim concerns extensions of the specific December 11 boundary family. It neither classifies all limiting maximizers nor rules out simultaneous changes of the old edges. This continuation was developed and checked by OpenAI Codex under Cinna Davis's direction, building on the earlier work linked above.
