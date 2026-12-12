# The first-order term for all linear triple systems

[Campaign](README.md) · [Embedding theorem](ROBUST.md) · [Sources and checks](AUDIT.md)

**Theorem.** Uniformly over all linear triple systems $`F`$ on $`t`$ vertices, as $`t\to\infty`$,

```math
\pi_\lambda(F)=1-\frac{3+o(1)}t.
```

Here $`\pi_\lambda(F)`$ is the supremum, over all finite $`F`$-free 3-graphs and all probability measures on their vertices, of the probability that three independent draws form an edge. The theorem says that the deficit from one has the conjectured leading constant, including at the maximum possible edge count. It does not determine the term of order $`1/t^2`$ or prove exact perfection.

For every Steiner triple system $`F`$ of order $`t`$ this yields

```math
\pi(F)=1-\frac{3+o(1)}t
```

for its ordinary Turán density, uniformly over the systems. Indeed uniform measures give the upper bound on Turán density by taking the host order to infinity first. A complete balanced $`(t-1)`$-partite 3-graph avoids $`F`$ because every pair in $`F`$ lies in an edge, so vertices of a copy would need different parts. Its limiting density is $`(t-2)(t-3)/(t-1)^2`$.

## Proof

The clique on $`t-1`$ vertices gives the lower bound $`(t-2)(t-3)/(t-1)^2`$ on $`\pi_\lambda(F)`$ even for patterns with isolated vertices. Fix $`0\lt\delta\lt1`$. It suffices to show that any finite 3-graph $`G`$ with a distribution giving edge probability at least $`1-(3-\delta)/t`$ contains every such $`F`$ for large enough $`t`$, uniformly in the order of $`G`$.

### 1. Enforcing positive completion probabilities

Write $`P(x)=6\sum_{ijk\in G} x_i x_j x_k`$, summing once per edge, and $`S_j(x)=\sum_i x_i^j`$. Put $`\beta=\delta/100`$. Over the probability simplex on the vertices of $`G`$ maximize

```math
P(x)+\beta S_2(x).
```

Restrict to the positive support of a maximizing vector $`x`$ and abbreviate its values by $`P,S_j`$. Since the first two draws must differ in order to form an edge, $`P\le1-S_2`$. The maximum is at least $`1-(3-\delta)/t`$, so

```math
S_2\le\frac{3-\delta}{(1-\beta)t}\le\frac4t,\qquad
P\ge 1-\frac{3-\delta/2}{t}.
\qquad (1)
```

Let $`P_i`$ be the probability of an edge with the first draw fixed at $`i`$. The first derivative in every mass-transfer direction vanishes. Averaging the equal partial derivatives with weights $`x_i`$ therefore gives

```math
3P_i+2\beta x_i=3P+2\beta S_2.
```

Since $`P_i\le 1-x_i`$, we get $`x_i\le4/t`$ from (1). In particular $`S_3\le16/t^2`$. The probability of three distinct draws is $`1-3S_2+2S_3`$. It bounds $`P`$ from above, so for large $`t`$

```math
S_2\le (1-\delta/8)/t.
\qquad (2)
```

For any two support points $`i\ne j`$ let $`p_{ij}=\sum_{k:ijk\in G} x_k`$. Replacing $`x_i,x_j`$ by $`x_i+h,x_j-h`$ changes the maximized expression by $`(2\beta-6p_{ij})h^2`$, since the linear term vanishes. Both signs of $`h`$ are available near zero. Thus

```math
p_{ij}\ge\beta/3.
\qquad (3)
```

This step prevents even an individual pair in the support from having too few completions. The possible loss in (1) is the reason for starting with a fixed improvement in the first-order coefficient.

### 2. A finite sample

Take $`K=100/\delta`$, $`\xi=\beta/1000`$. Include support points independently with probabilities $`a_i=\min(1,Ktx_i)`$. The mean size $`m`$ satisfies

```math
Kt\ge m\ge \frac1{\sum_i x_i^2/a_i}
\ge\frac1{S_2+1/(Kt)}
\ge(1+30\xi)t.
```

The second inequality is Cauchy–Schwarz, and the last uses (2). The variance is at most $`Kt`$, so the size lies between $`(1+20\xi)t`$ and $`2Kt`$ with high probability.

For any support pair the expected number of its allowed completions in the sample is at least $`t p_{ij}/4\ge \beta t/12`$ by $`a_k\ge t x_k/4`$ and (3). The completion count is independent of including the pair itself. By the independent Bernoulli lower tail bound, the probability that the pair is included and has fewer than $`20\xi t`$ completions is at most $`a_i a_j\exp(-c_\delta t)`$ for some $`c_\delta>0`$. The sum over pairs tends to zero since $`m\le Kt`$, regardless of the number of support points.

The expected number of missing triples of distinct sampled vertices is at most

```math
(Kt)^3(1-P)/6\le K^3 t^2/2.
```

We can therefore fix a sample satisfying the size and pair conditions with at most $`2K^3 t^2`$ missing triples. Take $`C=10K^3/\xi`$. Discard vertices incident to more than $`Ct`$ missing triples in the sample. At most $`6K^3t/C\le\xi t`$ vertices are lost. The induced 3-graph now has between $`(1+10\xi)t`$ and $`Ct`$ vertices, at most $`Ct`$ missing triples per vertex and at least $`10\xi t`$ completions for every pair. By the [embedding theorem](ROBUST.md) it contains every linear triple system on $`t`$ vertices. $`\square`$
