# Enlarging a random independent set in a triangle-free graph

The [thinning argument](THINNING.md) extends the four-thirds guarantee to independence density at least $1/10$, including all orders through 270 and all maximum degrees through 26. The [Lean proof](THINNING.md#lean-verification) includes the [minimum-edge step](EDGE-BOUND.md) and both corollaries.

[Davies, Jenssen, Perkins and Roberts, Conjecture 1](https://arxiv.org/pdf/1606.01043v2#page=10) asks if $`a\ge4m/3`$, where $`a`$ is the independence number of a triangle-free graph and $`m`$ is the mean size of a uniformly random independent set, including the empty set. We give two partial results for finite simple graphs of order $`n\ge1`$.

* We prove $`289m\lt n+208a`$. Thus $`a>4m/3`$ whenever $`a/n\ge4/35`$. In particular this covers all maximum degrees at most 21 and all orders at most 192.
* At any positive vertex activities, we enlarge the sample so that each vertex has a guaranteed increase in inclusion probability. This gives an unconditional lower bound for $`a/m-1`$ of order at least $`\log\log(n/a)/\log(n/a)`$ as $`n/a`$ tends to infinity. The guarantee tends to zero. The conjectured uniform gap remains open. The [large-girth construction](RATIO-LIMIT.md) shows the order of this gain is optimal for procedures that retain the entire sample.

These statements concern a different question from [minimum-degree padding](NOTE.md). The [source and scope notes](RATIO-AUDIT.md) record the research context and checks.

## Counting available neighbors

Give each vertex $`v`$ a positive activity $`x_v`$. Sample an independent set $`I`$ with probability proportional to the product of its activities. Write $`p_v=\Pr(v\in I)`$, and let $`H`$ be the graph induced by vertices outside $`I`$ with no neighbor in $`I`$. We have

```math
\Pr(v\in H)=\frac{p_v}{x_v},
\qquad
\mathbb E\left[\prod_{u\in N_H(v)}(1+x_u)\,\middle|\,v\in H\right]
=\frac{x_v(1-p_v)}{p_v}.
```

For the first identity, inserting $`v`$ gives a bijection to sets containing it and multiplies weight by $`x_v`$. For the second, start with a set leaving $`v`$ available. Insert any subset of its available neighbors. This is possible since the neighborhood is independent. Each independent set avoiding $`v`$ occurs exactly once, as deleting its vertices in $`N_G(v)`$ recovers the starting set. The multiplier summed over choices is the displayed product. The two sides count total mass $`1-p_v`$ after multiplication by $`\Pr(v\in H)`$.

## A linear bound and the factor four thirds

Take all activities equal to one. Then

```math
\mathbb E |V(H)|=m,\qquad
\mathbb E\sum_{v\in V(H)}2^{d_H(v)}=n-m.
```

Every integer $`d\ge0`$ satisfies $`2^d\ge8d-16`$ by extending the secant line through 3 and 4, with equality only at 3 and 4. Strict inequality occurs with positive probability in the sum. Indeed, take as $`I`$ a maximum independent set with one vertex removed. The residual graph contains that vertex and has independence number at most one. It is a clique, hence has at most two vertices.

Use the [minimum edge theorem of Radziszowski and Kreher](https://cs.rit.edu/~spr/PUBL/paper18.pdf#page=1) on the triangle-free graph $`H`$. Any independent set in it extends $`I`$, so

```math
e(H)\ge6|V(H)|-13\alpha(H)\ge6|V(H)|-13(a-|I|).
```

Consequently

```math
n-m>16\mathbb E e(H)-16m
\ge 288m-208a.
```

This proves the linear bound. Substituting $`n\le35a/4`$ gives $`m\lt3a/4`$.

For the stated degree range, use [Shearer's degree-sequence theorem](https://research.ibm.com/publications/a-note-on-the-independence-number-of-triangle-free-graphs-ii). The independence number is at least the sum over the vertices of $`s(d_G(v))`$, where

```math
s(0)=1,\qquad s(k)=\frac{1+k(k-1)s(k-1)}{1+k^2}.
```

The least value through 21 is $`s(21)>4/35`$, by the recurrence or the [exact check](RATIO-check.py). If instead some vertex has degree at least 22, its neighborhood gives $`a\ge22`$, which suffices for $`n\le192`$.

## Simultaneous local improvements

Let $`f(z)=(1-z+z\log z)/(z-1)^2`$ for $`z>0`$ with $`z\ne1`$, and set $`f(0)=1`$ and $`f(1)=1/2`$. Here $`\log`$ denotes the natural logarithm. This continuous decreasing convex function can also be written as

```math
f(z)=\int_0^1\frac{1-t}{1-t+tz}\,dt.
```

For arbitrary positive activities there is a coupling of $`I`$ with an independent superset $`J`$ so that simultaneously for every vertex $`v`$,

```math
\Pr(v\in J)\ge p_v+\frac{p_v}{x_v}
 f\left(\frac{\log(x_v(1-p_v)/p_v)}{\log(1+x_v)}\right).
```

To see this, assign weight $`w_u=\log(1+x_u)`$ to vertex $`u`$. Given $`I`$, apply [Martinsson and Steiner, Theorem 2.1](https://arxiv.org/pdf/2501.00567#page=4) to $`H`$ with weights $`w`$. Choose an independent set in $`H`$ from their distribution, using the empty set if $`H`$ is empty. Adjoin it to $`I`$ to obtain $`J`$. When $`v\in H`$ the conditional probability of inserting it given $`I`$ is at least

```math
f\left(\frac{\sum_{u\in N_H(v)} w_u}{w_v}\right).
```

Conditional on $`v\in H`$, the mean of the numerator is at most $`\log(x_v(1-p_v)/p_v)`$ by log concavity and the product identity. Apply Jensen's inequality to $`f`$ and use its monotonicity. Multiplying by the probability of availability proves the assertion.

For common activity $`\lambda`$ write $`m_\lambda=\mathbb E|I|`$. Summing and using Jensen again with weights $`p_v/m_\lambda`$ gives

```math
\frac{a}{m_\lambda}\ge
1+\frac1\lambda f\left(
\frac{\log(\lambda(n-m_\lambda)/m_\lambda)}{\log(1+\lambda)}
\right).
```

Indeed, the weighted mean of $`\lambda(1-p_v)/p_v`$ is $`\lambda(n-m_\lambda)/m_\lambda`$, and log concavity gives the needed upper bound on the mean of the arguments of $`f`$.

In particular, with $`\lambda=1`$,

```math
\frac{a}{m}\ge 1+f\left(\log_2\frac{n-m}{m}\right)
\quad\text{and}\quad
\frac{a}{m}\ge 1+f\left(\log_2(2n/a-1)\right).
```

The second inequality follows from the first when $`m\ge a/2`$, and otherwise from $`f\le1`$. Since $`f(z)\sim(\log z)/z`$ as $`z`$ tends to infinity, the last gain is asymptotic to $`(\log 2)\log\log(n/a)/\log(n/a)`$. This gives a quantitative improvement at low independence density over the general-graph term $`a/n`$ in [Theorem 6 of Davies et al.](https://arxiv.org/pdf/1606.01043v2#page=11).
