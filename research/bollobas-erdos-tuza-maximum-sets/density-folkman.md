# A counterexample to the density Folkman conjecture of Hàn, Rödl and Szabó

For an integer $r\ge2$, how few vertices can a $K_{k+1}$-free graph have if every fraction $1/r$ of its vertices has to contain a $K_k$? Write $CP_1(1/r,k)$ for this minimum, with the usual rounding of subset sizes. The subscript 1 means that there is **one graph**. The parameter $r$ controls the required density. We give witnesses whose orders are multiples of $r$.

[Hàn, Rödl and Szabó, Section 5, Conjecture 1](https://page.mi.fu-berlin.de/szabo/PDF/folkman.pdf#page=18) predict that for every fixed $r\ge2$ and $\varepsilon>0$, for all sufficiently large $k$,

```math
 CP_1(1/r,k)\ge k^{2-\varepsilon}.
```

**Theorem.** There is an absolute constant $B$ such that for all integers $r,k\ge2$,

```math
 r(k-1)+1\le F(r,k,k+1)
 \le CP_1(1/r,k)
 \le B r^3 k (\log(2k))^B .
```

Here $F(r,k,k+1)$ is the vertex Folkman number. Both minima have exponent **one** in $k$ for every fixed $r$. In particular the prediction fails already with $\varepsilon=1/2$ for each such $r$.

## Proof

Use the [uniform hitting theorem](lines.md), with $s=k$ and constants $C,A$. Choose

```math
 n=r\left\lceil(2C)^3 r^2 k(\log(2k))^{3A}\right\rceil ,
```

increasing $C$ to at least 1 if necessary. We obtain an $n$-vertex graph $G$ of independence number exactly $k$ in which the largest set containing no independent $k$-set has size

```math
 n-h(G)\le C n^{2/3} k^{1/3}(\log(2k))^A\le n/(2r).
```

Its complement has clique number exactly $k$. Every set of $n/r$ vertices contains a $k$-clique, since $n/(2r)<n/r$. This proves the upper bound, choosing $B$ sufficiently large.

As in [the definitions and (3) of Hàn, Rödl and Szabó](https://page.mi.fu-berlin.de/szabo/PDF/folkman.pdf#page=3), the vertex Folkman condition asks only that every $r$-coloring of vertices give a monochromatic $k$-clique. Take a largest color class to get the middle inequality. For the first inequality, up to $r(k-1)$ vertices can be colored with each color class of size at most $k-1$. $\square$

## How the uniform theorem works

The point is to make a relatively small graph contain many different maximum independent sets, then use overlapping copies to ensure that some optimum survives in every large subset.

1. [The graph with few colors](coloring.md) has optimum exactly $k$. Both its order divided by $k$ and its number of colors are bounded by powers of $\log(2k)$. It takes at least $k$ divided by a power of $\log(2k)$ vertex deletions to lower its optimum. A disperser gives a short list of locations for each replacement. A [network](routing.md) prevents two replacements from gaining credit for the same loss even if some checks are left incomplete.
2. [The generalized quadrangle](lines.md#2-geometry-and-graph) assigns one copy to each point. Each line carries $k$ vertices, viewed as a single independent color class at each incident point. Different copies can use the same vertices with independent interpretations. A global independent set must lie over one point.
3. [The first probability bound](lines.md#4-assigning-the-colors-uniformly-over-every-profile) ensures that every possible vector of line counts leaves enough vertices in every color at many points. [The second](lines.md#5-assigning-the-bijections-uniformly-over-every-set) then handles the particular surviving subsets of the lines. Separating the two prevents the cost of specifying a subset of $k$ vertices from overwhelming a bound for just one random color.

## Scope

This disproves **Conjecture 1** in [the authors' manuscript](https://page.mi.fu-berlin.de/szabo/PDF/folkman.pdf) of [the SIAM paper](https://doi.org/10.1137/17M1116696). As a comparison, the two-graph pattern requires $CP_2(1/2,k)\ge k^2$ by the lower bound recalled on page 18. Thus going from one graph to two edge-disjoint graphs at density one half changes the exponent. Our construction uses only one graph and gives no improved upper bound on the minimum degree of minimal multicolor Ramsey graphs.

The exact order within the logarithmic factors remains open here. In particular we do not decide whether $CP_1(1/2,k)/k$ tends to infinity, or whether the vertex and density versions have the same order as asked in Conjecture 4. The [Bollobás–Erdős–Tuza question](https://github.com/1337isnot1337/solved-conjectures/issues/1631) with a fixed positive independence ratio also remains open.

See the [source review, dependencies and finite checks](lines-review.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1751). This is a written proof with author checks. There has been no independent review or Lean verification.
