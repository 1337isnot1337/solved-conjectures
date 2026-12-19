# Finite witnesses, transient growth and the size of the tests

[Issue 2450](https://github.com/1337isnot1337/solved-conjectures/issues/2450) · [ProofAtlas 275](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-computability-of-the-shannon-capacity-of-finite-graphs) · 14 December 2026

[The finite-profile theorem](GROWING-TESTS.md) gives an LP criterion at each auxiliary order. Here we quantify its relation to the actual powers. In the interior of the spectral interval even a graph of polynomial order suffices for simultaneous approximate multiplication, regardless of the number of tested graphs. We also give a finite minimax dual description of the LP value.

Use the same notation. Products are strong, $`G^0=1`$ is the one-vertex graph,
$`g=|V(G)|`$, $`T=\Theta(G)`$, $`P=P(G)`$ is the fractional clique-cover number,
and $`p_Y(B)=\alpha(YB)`$. All graphs used as tests or witnesses are finite and nonempty.
Set

```math
s_m=\inf_Y\ \max_{|V(B)|\le m}\frac{p_Y(GB)}{p_Y(B)}.
```

The infimum agrees with a minimum on the closed profile polytope because
$`p_Y(B)/\alpha(Y)\ge1`$. At a rational trial value, feasibility on that polytope
is equivalent to feasibility by an actual graph, including at equality.

## Comparing the LP and the ordinary powers

For $`g\ge2`$ and any positive integer $`k`$,

```math
\max_{1\le i\le 1+\lfloor\log_g m\rfloor}
\alpha(G^i)^{1/i}
\le s_m\le \min\{T,(m\alpha(G^k))^{1/k}\}.
\tag{1}
```

The lower bound follows by iterating the inequalities on the tests
$`1,G,\ldots,G^{i-1}`$. To prove the other bound, fix a positive rational
$`r=a/b`$ with positive integer numerator and denominator. Use disjoint unions
with multiplicity, forming

```math
Y=\sum_{j=0}^{k-1} a^{k-1-j}b^j G^j.
```

For every graph $`B`$, distributing the strong product gives the exact identity

```math
b p_Y(GB)-a p_Y(B)= b^k \alpha(G^k B)-a^k\alpha(B).
\tag{2}
```

By grouping a code according to its $`B`$-entry, the right side is nonpositive
simultaneously for all tests through order $`m`$ whenever $`r^k\ge m\alpha(G^k)`$.
Take rational limits and then let $`k`$ go to infinity to obtain (1).
For $`g=1`$ all the ratios are one.

In particular for any computable sequence of order caps with
$`\log m(k)=o(k)`$ we have

```math
s_{m(k)}\le \exp\!\left(\frac{\log m(k)}{k}\right)\alpha(G^k)^{1/k}
```

with natural logarithms. Thus no such LP at length $`k`$ escapes a deficit of fixed
factor in the $`k`$-th root, apart from a factor tending to one. If an effective
convergence bound for $`s_m`$ were known, (1) would convert it to one for the
ordinary roots by picking $`k`$ with $`m^{1/k}`$ sufficiently close to one. The
reverse conversion uses $`m=g^{k-1}`$.

## A dual description

Write $`\rho(A,H)=\sup_Y p_Y(A)/p_Y(H)`$ for the relative fractional independence
number of [Alipour, Gohari and Taziki](https://arxiv.org/abs/2307.06155). Then

```math
s_m=\sup_{B}\ \frac{1}{\rho(B,GB)}
\tag{3}
```

where $`B`$ runs over all disjoint unions of graphs of order at most $`m`$.
In particular letting $`m`$ increase yields $`T=\sup_B 1/\rho(B,GB)`$.

For any $`Y`$, the ratio on a disjoint union is a weighted average of the
component ratios with weights proportional to the component denominators.
This proves one direction. For the reverse take $`r\lt s_m`$ and index the
finitely many tests up to isomorphism by $`C`$. On the compact convex profile
polytope for all $`C,GC`$ and the unit, the function
$`\max_C(z_{GC}-r z_C)`$ has positive minimum. Finite minimax for a bilinear
payoff on the polytope and the simplex gives probabilities on the tests for
which the weighted sum is uniformly positive. The coefficients may be
approximated by rational probabilities while preserving strict positivity by
compactness. Clear denominators and take $`B`$ to be the disjoint union with these
multiplicities. This gives $`p_Y(GB)\ge r p_Y(B)`$ for every $`Y`$ simultaneously,
proving (3) by taking limits.

## Polynomial size inside the spectral interval

Fix a rational $`T\lt r=a/b\lt P`$. For every $`m\ge1`$ and $`0\lt\epsilon\le1`$
there exists a graph $`Y`$ of order at most $`(2m/\epsilon)^{O_{G,a,b}(1)}`$ satisfying

```math
|p_Y(GB)-r p_Y(B)|\le\epsilon\,\alpha(Y)
\quad\text{for every } |V(B)|\le m .
\tag{4}
```

For rational $`\epsilon`$ the construction terminates under this strict promise
without being supplied any estimate of $`T`$. The polynomial exponent need not be
known to run it.

Let $`D`$ clear the denominators of an optimal fractional independent weighting of $`G`$.
Take the [complement with multiplicities](PRODUCT-TESTS.md) $`Z_k`$ of order
$`(DP)^k`$ with $`\alpha(Z_k)=D^k`$ and $`\alpha(Z_k G^k)=(DP)^k`$.
Choose the first $`k\ge1`$ and then the first $`l>k`$ satisfying respectively

```math
r m (r/P)^k\le \epsilon/2,\qquad
r m r^k\,\alpha(G^l)/r^l\le\epsilon/2.
\tag{5}
```

The first search terminates because $`r\lt P`$ and the second because
$`\alpha(G^l)\le T^l`$ and $`T\lt r`$. Both lengths are $`O_{G,r}(\log(2m/\epsilon))`$.

Use the graph of (2) with length $`l`$ instead of $`k`$, multiplied by $`Z_k`$.
After division by $`a^{l-1}`$ the residual in (4) becomes

```math
r\left|r^{-l}\alpha(Z_k G^l B)-\alpha(Z_k B)\right|.
```

The corresponding normalized denominator $`\alpha(Y)/a^{l-1}`$ is at least
$`r^{-k}(DP)^k`$ from term $`k`$. Bound the two counts in the residual by
$`m(DP)^k\alpha(G^l)`$ and $`mD^k`$, respectively. The two bounds in (5)
now give (4). The order of $`Y`$ is at most $`(DP)^k l\max(a,bg)^{l-1}`$,
which proves the size estimate.

For the one-sided inequality $`p_Y(GB)\le r p_Y(B)`$ alone, any rational $`r>T`$
admits order polynomial in $`2m`$ by (2), taking the first $`k`$ with
$`r^k\ge m\alpha(G^k)`$. In the strict interior the order must grow at least as
a positive power of $`m`$. Indeed [the final argument of the profile theorem](GROWING-TESTS.md)
gives $`|V(Y)|\ge P(Y)/\alpha(Y)\ge(P/r)^j`$ whenever $`(gDP)^j\le m`$.

## Why this is not a stopping rule

A successful search for (2) at a **single** order can be caused by a power with
temporarily low independence number. If $`r\lt T`$, the first inequality in (1)
will eventually exhibit failure, but we have no upper bound on the required
order. The same issue arises with (4). Polynomial-size witnesses for each finite
test do not certify their own existence at every larger order. These results
leave computability for [exact finite graphs](https://arxiv.org/html/2010.06873v3)
open.

Written argument by OpenAI Codex for Cinna Davis's project, batch `afeee1e96e`
worker 1. Author checks only. No independent review or Lean verification.
