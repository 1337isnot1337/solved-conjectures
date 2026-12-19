# A logarithmic graph packing bound at every order

Let $`F,H`$ be simple graphs on $`n`$ vertices each. A packing is a bijection taking edges of one graph to nonedges of the other. Write $`D,d\ge1`$ for upper bounds on their respective maximum degrees. All logarithms are natural.

**Theorem 1.** Fix an integer $`t\ge1`$. If every three distinct vertices of $`F`$ have at most $`t`$ common neighbors, then $`F,H`$ pack whenever

```math
 n\ge D+1+C_t\,\frac{Dd}{\log(D+2)}
```

for a constant $`C_t`$ depending only on $`t`$.

**Theorem 2.** If every two distinct vertices of $`F`$ have at most $`t`$ common neighbors, a further sufficient condition is

```math
 n\ge D+C_t d^2 .
```

Theorem 1 applies under the assumption of Theorem 2 as well. This answers the improvement problem in the concluding remarks of [Cames van Batenburg and Kang, pp. 738–739](https://doi.org/10.1017/S0963548318000032). In particular it removes the degree-ratio restriction for the logarithmic improvement. The two results address the product terms in the bounded-codegree question. The authors' next question concerns all triangle-free graphs, which may have arbitrarily large triple intersections. See the [scope and sources](SOURCES.md).

## Outline

We can use the actual maximum degrees, since both right sides increase in each parameter. Edgeless graphs pack trivially. The proof of Theorem 1 splits into three ranges.

1. For $`D`$ close to the order on a logarithmic scale, a few high-degree centers can be placed with disjoint neighborhoods in the opposite graph. This is proved below.
2. If $`D^{20/19}\le n\lt 2D^5`$, a [balanced random partial bijection](BIJECTION.md) preserves upper bounds on the overlap of rows. The unused vertices are matched and conflicts are removed by changing three images at a time.
3. If $`n\ge2D^5`$, we [adapt an earlier packing argument](GROUPS.md). It uses local estimates in groups so that the error probability can be controlled independently of the order. We give the changes needed when common neighbors are allowed.

For bounded $`D`$ enlarge $`C_t`$ to ensure $`n>2Dd+2`$. Indeed, take a bijection minimizing the number of conflicts, that is, edges carried to edges. At one endpoint of a conflict swap its image with that of a vertex other than the endpoints. At most $`Dd`$ choices cause a conflict incident with the first endpoint and at most $`dD`$ cause one at the second vertex of the swap. The pair being swapped itself preserves its conflict status. This contradicts minimality. For sufficiently large $`D`$, take $`C_t`$ large enough that the hypothesis implies

```math
 d\le 10^{-14}\,\frac{n\log D}{D}.
```

All asymptotic estimates in the proof are uniform in the indicated ranges, with $`t`$ fixed.

## A completion observation

Suppose some vertices of $`F`$ have been assigned images in $`H`$ without conflict. On the remaining $`m`$ rows and $`m`$ labels, forbid any assignment creating a conflict with a fixed assignment. Suppose each row has at most $`a`$ forbidden labels, each label has at most $`b`$ forbidden rows and the remaining graphs have maximum degrees at most $`T,d`$. If

```math
 m>a+b+2Td+2,
```

then there is a completion. Indeed a nonempty set of at most $`m-a`$ rows has at least that many available labels, and any larger set meets every label's allowed rows since its size exceeds $`b`$. Apply Hall's theorem. Now minimize conflicts among allowed bijections. The swap argument above costs at most $`a+b`$ additional exclusions, proving the observation.

## Very large first degree

Suppose $`D>n^{19/20}`$. Then $`d\le n^{0.06}`$ for sufficiently large $`n`$. Set

```math
 \sigma=\min\{1/10,(n-D)/n\},\qquad T=\sigma n/(100d).
```

We have $`\sigma\ge 1/\log n`$ for large $`n`$, by the hypothesis when $`D>n/2`$. There are fewer than $`r=\lceil 300d/\sigma\rceil`$ vertices of degree exceeding $`T`$. Otherwise, for $`r`$ of them, the sum of degrees is greater than $`3n`$ but at most $`2n+t\binom r3`$. This counts each vertex of multiplicity $`j`$ in their neighborhoods using $`j\le2+\binom j3`$. Here $`r^3=o(n)`$.

Map every such center into $`H`$ with pairwise distances at least three. This is possible greedily since $`r(1+d^2)=o(n)`$. It is conflict-free. Each remaining row loses at most $`rd`$ labels and each label loses at most $`D`$ rows, since it has at most one assigned neighbor. As $`r(d+1)=o(\sigma n)`$ and $`2Td=\sigma n/50`$, the completion observation applies. Together with the two linked arguments this proves Theorem 1.

## Proof of Theorem 2

Take $`C_t`$ sufficiently large. Put $`T=n/(100d)`$ and let the centers be the vertices of $`F`$ of degree greater than $`T`$. There are fewer than $`200d`$ of them. Otherwise $`200d`$ centers have total degree greater than $`2n`$ and at most $`n+t\binom{200d}2`$, by $`j\le1+\binom j2`$. In fact the sum of all the center degrees is at most $`1.01n`$ by the same bound. We can impose any fixed lower bound on $`n`$ by increasing $`C_t`$.

**Case 1.** Suppose $`D\le n/2`$. Assign centers to an independent set in $`H`$ so that for every vertex of $`H`$ the center images in its neighborhood have total original degree at most $`3n/4`$.

To do this, first assign centers of degree greater than $`n/100`$ at mutual distances at least three. There are at most 101 of these, and $`101(1+d^2)\lt n`$. For each of the remaining centers, take a uniformly random unused label outside the neighborhoods of earlier images. There are always at least $`n-200d(d+1)>n/2`$ choices. For a fixed vertex of $`H`$, the conditional chance that the next image hits its neighborhood is at most $`p=2d/n`$.

For each of these smaller centers $`i`$, write $`w_i=100\deg_F(i)/n`$ and let $`I_i`$ indicate a hit. We have $`w_i\le1`$ and $`\sum w_i\le101`$. For $`\lambda=\log(1/p)`$, iterated conditioning and convexity give

```math
 \mathbb E \exp\!\left(\lambda\sum_i w_i I_i\right)
 \le\prod_i(1+p w_i(e^\lambda-1))\le e^{101}.
```

The probability that any of the $`n`$ vertices gets at least 25 units is at most $`ne^{101}p^{25}=o(1)`$ since $`d\le\sqrt n`$. The larger centers contribute at most $`n/2`$ to the degree sum, giving the required placement. Now $`a\le200d^2`$, $`b\le3n/4`$ and $`2Td=n/50`$ in the completion observation, with $`m\ge n-200d`$.

**Case 2.** Suppose $`D>n/2`$. Send a vertex $`x`$ of degree $`D`$ to any $`z`$ of $`H`$. Place the other centers in an independent set outside the closed radius-two ball around $`z`$. Greedy placement works since $`1+d^2+200d(d+1)\lt n`$. We first fill the labels in $`N_H(z)`$.

The $`b_0=n-1-D`$ nonneighbors of $`x`$ other than itself contain at least $`b_0-200d\ge b_0/2`$ noncenters. Their induced graph has an independent set of size at least $`d`$. Indeed in any induced subgraph of order $`s`$ the sum of $`\binom{\deg(v)}2`$ over its vertices is at most $`t\binom s2`$, so its average degree is at most $`1+\sqrt{ts}`$. Repeated removal of a minimum-degree vertex and greedy coloring in reverse order give an independent set of size at least $`s/(2+\sqrt{ts})`$. Apply this with $`s\ge (C_t d^2-1)/2`$.

Use the independent set to fill $`N_H(z)`$ injectively. There is no conflict with $`x`$, any other center or within this new set. Each remaining label has no neighbor at $`z`$ and so loses at most $`1.01n-D+dT`$ rows. Each remaining row loses at most $`201d^2`$ labels. The completion observation now applies with $`m\ge n-201d`$ and proves Theorem 2.

## Why both scales occur

- A star with $`D=n-1`$ and an even number of vertices cannot pack with a perfect matching. This explains the linear term in $`D`$.
- Take $`n=k^2`$ for even $`k\ge4`$, and let $`F`$ consist of two disjoint stars of equal order. The graph $`H`$ on a square array joins distinct entries in a common row or column. Every pair has a common neighbor. The two centers cannot be placed, since every other vertex of $`F`$ is adjacent to a center. Here $`d=2(k-1)`$, $`D=n/2-1`$ and $`n-D=\Theta(d^2)`$. Thus the additive quadratic term in Theorem 2 cannot be replaced uniformly by a little-oh term.
- For the other direction take $`m=D^6`$ and the random graph on $`m`$ vertices with edge probability $`D/(2m)`$. With probability tending to one its maximum degree is at most $`D`$ by a binomial tail bound, it has fewer than $`m/2`$ four-cycles by the first moment, and its independence number is below $`s=\lceil 10m\log D/D\rceil`$. For the last assertion the expected number of independent sets of size $`s`$ is at most $`(em/s)^s\exp(-Ds(s-1)/(4m))=o(1)`$. Remove one vertex per four-cycle, retaining $`n\ge m/2`$ vertices. The resulting graph has pair codegrees at most one and cannot pack with a clique of order $`s`$ supplemented by isolated vertices. Thus $`n=\Theta(Dd/\log D)`$ for the degree bounds $`D,d=s-1`$. This gives the logarithmic barrier discussed by the authors.

These examples concern uniform orders of magnitude. They do not identify the best constants or a sharp threshold for every pair of degrees.
