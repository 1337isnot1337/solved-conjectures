# Replacing a group of vertices by one edge

[Endpoint project](README.md) · [Exact examples](compression_check.py) · [Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Partial result on the ordinary jump problem at $`2/9`$.** Any vertex-minimal 3-graph above the single-edge Lagrangian on at least twenty vertices has linearly independent vertex columns in its edge-by-vertex incidence matrix over $`\mathbb F_2`$. More generally, it has no proper subset of at least four vertices such that every edge meeting that subset twice lies entirely inside it.

Here and below, *vertex-minimal* means that every induced subgraph on fewer vertices is at or below the threshold. In particular, to disprove the jump at $`2/9`$ via Lagrangians, one must handle full binary rank. The unrestricted three-uniform problem is open here.

## 1. A weighted replacement principle in any uniformity

Write $`P_H`$ for the edge polynomial of a finite simple $`r`$-graph, $`r\ge2`$. Write $`L(H)`$ for its maximum at nonnegative weights of sum $`r`$. A single edge has maximum one.

**Lemma.** Given a probability vector $`x`$ on the vertices of $`H`$, there is a random probability vector $`Y`$, supported each time on a single edge or a single vertex, with

```math
\mathbb E Y=x,\qquad
L(H)\,\mathbb E P_H(Y)\ge P_H(x).
```

Consequently, if $`L(H)\le1`$, adding **any linear function** to $`P_H`$ on the simplex still permits a maximum on a single edge or vertex. The same holds on every simplex of fixed total mass by scaling. In fact the expectation conclusion with no factor in front of $`\mathbb E P_H(Y)`$ characterizes $`L(H)\le1`$, since every such outcome at mass one gives at most $`r^{-r}`$.

**Proof.** Write $`m_e=\prod_{i\in e} x_i`$ and $`h=P_H(x)`$. Use only edges with $`m_e>0`$. Put $`d_i=\partial_iP_H(x)`$, so that $`x_i d_i=\sum_{e\ni i}m_e`$. For every edge in use define

```math
S_e=\sum_{i\in e}\frac1{d_i},\qquad
D_e=\prod_{i\in e}d_i .
```

All denominators are positive. With probability $`m_e S_e`$, put mass $`1/(d_i S_e)`$ on each $`i\in e`$ and zero elsewhere. The total contribution to the mean at any vertex in use is

```math
\sum_{e\ni i} m_e S_e\frac{1}{d_i S_e}=x_i.
```

For each remaining vertex $`i`$ put unit mass there with probability $`x_i`$. The mean is now $`x`$, so the probabilities sum to one. If $`h=0`$ this already proves the assertion.

For $`h>0`$, Hölder's inequality gives

```math
h^{r+1}
\le
\left(\sum_e m_e D_e\right)
\left(\sum_e m_e S_e\right)^{r-1}
\left(\sum_e \frac{m_e}{D_e S_e^{r-1}}\right).
```

Indeed the geometric mean of one summand from the first factor, $`r-1`$ copies from the second and one from the last, all on the same edge, is $`m_e`$. The second sum is at most one. The last sum is exactly $`\mathbb E P_H(Y)`$. The first is $`P_H((x_i d_i)_i)`$, which is at most $`L(H)h^r`$ since $`\sum_i x_i d_i=rh`$. Cancel $`h^r`$. The linear assertion follows by taking expectations and using the mean identity. $`\square`$

### A local consequence

Let $`A`$ be a vertex subset of an $`r`$-graph $`G`$ such that every edge meets $`A`$ in zero, one or $`r`$ vertices. If $`L(G[A])\le1`$, keep all weights outside $`A`$ fixed and apply the lemma inside it. Every crossing edge contributes a linear term. Some outcome therefore preserves or increases the value while retaining at most $`r`$ vertices of $`A`$.

In particular, a vertex-minimal graph with $`L(G)>1`$ has no such **proper** subset of size greater than $`r`$. Also any two vertices of a vertex-minimal graph above one belong together to some edge, since otherwise we can move their combined mass to just one of them without loss.

## 2. A binary rank condition for triples

Let $`G`$ be a vertex-minimal 3-graph with $`L(G)>1`$ and at least twenty vertices. Suppose a nonzero binary column relation exists. The vertices with coefficient one form a nonempty set $`Z`$ meeting each edge in zero or two vertices. Write $`A=V(G)\setminus Z`$. The local consequence gives $`|A|\le3`$.

Every pair in $`Z`$ belongs to an edge with its third vertex in $`A`$. Color the pair by any such third vertex. No triangle is monochromatic. Indeed, three edges with the same apex on four vertices already give value $`4/3`$ at weights $`1,2/3,2/3,2/3`$, contradicting minimality.

But $`|Z|\ge17`$. In a three-coloring of all pairs on seventeen points, a vertex has at least six incident pairs of one color. Unless this gives a monochromatic triangle, the six endpoints use just the other two colors among themselves. One of the six has at least three neighbors in the same color, which again forces a monochromatic triangle. This contradiction proves the rank condition. $`\square`$

In particular, in **any** 3-graph with $`L(G)>1`$ admitting such a set $`Z`$ with $`L(G[A])\le1`$, some induced subgraph on **at most nineteen** vertices already exceeds one. Take a vertex-minimal witness. It must use a vertex of $`Z`$, so the relation restricts to a nonzero relation on it. This covers arbitrarily many edges in the part $`A`$ when its Lagrangian is at most one.

## 3. An explicit separation for this case

Finiteness already gives a uniform positive gap in the last assertion. Here is an elementary, very small explicit bound. If $`L(G)>1`$ in that assertion, then

```math
L(G)-1>2^{-2^{38}}.
```

Take a vertex-minimal witness on $`m+1\le19`$ vertices. Substitute $`3-\sum_{i=1}^m x_i`$ for the last weight in its edge polynomial and subtract one. Call the resulting polynomial $`f`$. Its maximum $`b`$ on the closed simplex is positive, and its boundary values are at most zero. The sum of absolute coefficients is at most

```math
1+\binom{18}{3}+(3+18)\binom{18}{2}=4030\lt 2^{12}.
```

Maximize $`f-\varepsilon\sum_i x_i^4/4`$ there for $`\varepsilon>0`$ small. The maximizer is interior by the boundary bound, and its value of $`f`$ tends to $`b`$ by uniform convergence. At this point we have the substitutions $`x_i^3=t\partial_i f`$ with $`t=1/\varepsilon`$.

Use the list $`M`$ of $`N=3^m`$ monomials with exponents in $`\{0,1,2\}`$, including the constant one. In each product $`fM_j`$ repeatedly make the substitutions until only list monomials occur, choosing any fixed order. Each step on a term drops its total degree in $`x`$ by at least one. The initial degree is at most $`2m+3\le39`$. Each derivative has absolute coefficient sum less than $`2^{14}`$. Thus we get a matrix $`C(t)`$ with integer polynomial entries, with total absolute coefficient sum in each row at most $`2^{12+14\cdot39}=2^{558}`$. At the maximizing point, $`C(t)M=fM`$. No uniqueness of polynomial reduction is required.

The polynomial $`\det(TI-C(t))`$ is monic in $`T`$. Its total absolute coefficient sum is at most $`(1+2^{558})^N\lt2^{559N}`$ by expanding along permutations and bounding by the product of the row sums. It vanishes at $`T=f`$ at the indicated point since $`M`$ has a nonzero entry. Divide by the highest occurring power of $`t`$ and let $`t\to\infty`$. Its leading coefficient as a polynomial in $`t`$ is therefore a nonzero integer polynomial in $`T`$ vanishing at $`b`$.

Remove all factors of $`T`$. The constant term now has absolute value at least one. For $`0\lt b\le1`$, the other terms have combined absolute value less than $`b\,2^{559N}`$. Thus $`b>2^{-559N}`$ in this case and also for $`b>1`$. Since $`559\cdot 3^{18}\lt2^{38}`$, the claim follows. $`\square`$

## Scope and verification

The [three-uniform source history](SOURCES.md) and [Baber and Talbot, pp. 2–4](https://arxiv.org/pdf/1004.3733#page=2) give the endpoint context. Singletons plus uniform edges also occur in non-uniform versions of the Motzkin–Straus problem. Compare [Theorems 4 and 5 here](https://arxiv.org/pdf/1310.8442), [Theorem 2.11 here](https://arxiv.org/pdf/1312.3034) and [Theorem 1.4 here](https://arxiv.org/pdf/1312.4135). The lemma uses the single-edge upper bound and allows arbitrary real linear coefficients. Its proof is included above.

I supplemented the endpoint search on 11 December 2026 with the linear objective, incidence rank, parity and non-uniform Lagrangian formulations. The search included the two branches, issues and PRs, recent combinatorics papers, DataCite, Hexagon and Palomar. I found no earlier resolution of the endpoint or this obstruction in those checks. Some sources were unavailable, including rate-limited OpenAlex requests. This bounded search cannot establish priority.

The [checker](compression_check.py) uses exact rational weights to test the replacement identities, including zero weights and vertices outside all positive edges. It also checks the arithmetic in the explicit bound. These are examples. The argument is by hand. The unrestricted endpoint requires ruling out or constructing a sequence of minimal witnesses of unbounded order. There is no independent review, refereeing or Lean verification.
