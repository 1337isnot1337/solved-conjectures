# A bound of eight at the two-row weighting

[Concentration argument](radial.md) · [Integer checker](two.py) · [Local theorem](README.md)

Let $`u`$ give mass $`1/2`$ to each vertex of an induced $`H_2`$, zero to all other vertices. Retain the [normalization and witness terminology](README.md) from the local theorem. The three forbidden configurations used below are three edges on four vertices, an edge among the neighbors of a pair, and five or more edges on five vertices.

**Theorem.** Suppose none of those three configurations occurs and all outside vertices have link value one at $`u`$. If some real direction $`h`$ of sum zero, nonnegative outside the two rows, has positive quadratic coefficient in $`P(u+th)`$, then **just two** outside vertices together with the two rows already give a value

```math
P>1.000417188 .
```

In particular a vertex-minimal witness of order greater than eight has no maximizing weighting at total absolute difference at most $`1/6`$ from $`u`$.

The numerical conclusion is a lower bound for the particular two-row mechanism. It is not a lower bound for a jump in the unrestricted problem. [Baber and Talbot, p. 3](https://arxiv.org/pdf/1004.3733#page=3) observed numerically that eight-vertex examples severely restrict the possible jump. We make no assertion that their example is any particular graph in this enumeration.

## Projecting off the old weights

Let $`A`$ be twice the Hessian of $`P`$ at $`u`$ on the six old vertices. The diagonal is zero. Within either row the off-diagonal entries are two. Between rows the entries are two for equal colors and one otherwise. The form $`A`$ is nonpositive on the subspace of sum zero, since $`u`$ maximizes the old polynomial there by the [boundary theorem](../THREE.md). Equivalently the row difference is a null vector and the two color-contrast blocks have diagonal blocks $`-2I`$ and off-diagonal blocks $`I`$.

Each outside vertex $`v`$ has a link of four old pairs. Write $`g_v`$ for the vector of degrees in that link. It is the old part of the column of twice the Hessian belonging to $`v`$. Each row of $`g_v`$ has sum four. Indeed, there is at most one internal pair in either row and when one occurs there are at most two cross pairs by [the earlier restriction](../THREE.md#local-restrictions). For each old vertex $`i`$ let $`i'`$ be its counterpart of the same color. Direct multiplication gives

```math
(\alpha_v)_i=\frac{9-4(g_v)_i-2(g_v)_{i'}}{6},
\qquad A\alpha_v=g_v,\qquad \sum_i(\alpha_v)_i=1 .
```

For distinct new vertices $`v,w`$ let $`m_{vw}`$ be their number of old completions, and put $`m_{vv}=0`$. On the outside vertices define the symmetric matrix

```math
R_{vw}=3(\alpha_v^{\mathsf T}g_w-m_{vw}) .
```

Write $`h=(z,y)`$ with the old coordinates first. Then for the quadratic coefficient $`Q(h)`$,

```math
4Q(h)=
\left(z+\sum_v y_v\alpha_v\right)^{\mathsf T}
A\left(z+\sum_v y_v\alpha_v\right)
-\tfrac13 y^{\mathsf T}R y .
```

The first term is nonpositive. Thus positive quadratic gain requires a nonnegative vector $`y`$ with $`y^{\mathsf T}Ry\lt0`$.

## Finite restrictions

The [checker](two.py) proves the following facts. It enumerates the 36 possible tight links surviving the original forbidden-pair tests for two rows, recomputes the projection by integer multiplication, and tries every unordered pair of these links with repetition and all 64 subsets of possible old completions. A pair is discarded if its graph already contains one of the forbidden configurations. No assumptions on triples of new vertices are needed, since deleting them preserves avoidance.

* There are 24 links with diagonal entry zero and 12 with diagonal entry two.
* If $`R_{vw}\lt0`$ and $`R_{vw}^2>R_{vv}R_{ww}`$, the pair gives the claimed eight-vertex value. The 174 cases under this test are certified with explicit rational weights calculated in the checker.
* Among the remaining pairs, any entry involving a zero diagonal is nonnegative. With both diagonals two, entries below two require different link types and belong to $`\{-2,-1,1\}`$.

In the remaining assertions take distinct outside vertices with diagonal two and all mutual entries strictly below two.

1. For a pair with $`R_{vw}=-2`$, each further vertex $`p`$ satisfies $`R_{vp}+R_{wp}\ge0`$. To test violations the checker combines the pair patterns on three distinct link types. All six assignments violating the inequality contain a forbidden configuration.
2. When there are no entries $`-2`$, four vertices cannot have five or six mutual entries $`-1`$. No assignment of the surviving pair choices to four link types has these values.

To certify the numerical bound, scale the weights by $`10^9`$. The checker iteratively multiplies each mass by its partial derivative and renormalizes with integer rounding to find a vector. Neither convergence nor optimality of this iteration is assumed. The final eight nonnegative integers have sum $`3\cdot10^9`$ and their sum of edge products is strictly greater than $`1000417188\cdot10^{18}`$, checked separately in each case.

## Why pair tests suffice

Suppose no pair gave the certificate and choose $`y\ge0`$ with $`y^{\mathsf T}Ry\lt0`$ of minimum support. A vertex with zero diagonal can be removed, so every diagonal in use equals two. If a pair has entry at least two, keeping the sum of its two coordinates fixed gives a concave or affine quadratic along their transfer. At an endpoint the value is still negative, a contradiction. Thus the remaining restrictions apply on the entire support.

If $`R_{vw}=-2`$, the contribution on this pair alone is $`2(y_v-y_w)^2`$. Subtract the smaller of the two coordinates from both. Restriction 1 ensures the cross terms with all other vertices do not increase. This contradicts minimal support.

The off-diagonal entries now have values $`-1,1`$. Join the pairs of value $`-1`$. A triangle gives a principal block with zero row sums. Each other vertex is adjacent to at most one vertex of the triangle by restriction 2. Subtracting the minimum triangle coordinate from all three therefore cannot increase the quadratic, again shortening the support.

In the resulting triangle-free case we have

```math
y^{\mathsf T}Ry=\left(\sum_v y_v\right)^2+\sum_v y_v^2
-4\sum_{vw\ \text{joined}}y_v y_w\ge0 .
```

Indeed the last sum before multiplication by four is at most a quarter of the square of the total. Merge nonadjacent vertices toward the better endpoint until the support is a clique of size at most two. This final contradiction proves the theorem.

For the consequence, take a maximizing weighting of a vertex-minimal witness with more than eight vertices. Within the stated distance [every outside link must be tight](radial.md#an-explicit-exclusion-at-two-rows). The [quadratic criterion](radial.md#a-quadratic-criterion) gives a direction of positive quadratic gain, contradicting minimality. $`\square`$

Run `python3 -I -B two.py` in this directory. It reuses the [other checker](check.py) for the old graph and forbidden configurations. No independent review, refereeing or Lean verification is claimed.
