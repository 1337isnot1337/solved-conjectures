# Replacing a group of vertices by one edge

[Endpoint project](README.md) · [Exact examples](compression_check.py) · [Issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Partial result on the ordinary jump problem at $`2/9`$.** Any vertex-minimal 3-graph above the single-edge Lagrangian on at least twenty vertices has linearly independent vertex columns in its edge-by-vertex incidence matrix over $`\mathbb F_2`$. More generally, it has no proper subset of at least four vertices such that every edge containing at least two of its vertices lies entirely inside it.

Here and below, *vertex-minimal* means that every induced subgraph on fewer vertices is at or below the threshold. In fact its edge vectors generate the entire integer lattice allowed by the edge size, as shown in Section 3. In particular, to disprove the jump at $`2/9`$ via Lagrangians, one must handle full binary rank. The unrestricted three-uniform problem is open here.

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

## 3. The full integer lattice

The rank argument can be strengthened. Under the same vertex-minimality and order assumptions, the integer span $`\Lambda`$ of the edge incidence vectors is

```math
\Lambda=\left\{v\in\mathbb Z^{V(G)}:\ \sum_i v_i\equiv0\pmod 3\right\}.
```

Thus a labeling by **any abelian group** with sum zero on every edge is constant.

Let $`\Gamma=\mathbb Z^{V(G)}/\Lambda`$ and label each vertex $`i`$ by the image $`g_i`$ of its unit vector. The binary rank result says $`\Gamma/2\Gamma=0`$. As a finitely generated abelian group, $`\Gamma`$ must therefore be finite of odd order. In particular doubling is invertible. Write $`S`$ for the set of occurring labels.

### At most four labels

At a maximizing weighting of sum three, all vertices have positive weights by minimality. All first derivatives are equal by mass transfers and their common value is $`L(G)`$ by Euler's identity. For every group element $`t`$ let $`p_t`$ be the total weight of its class divided by three. For each $`s\in S`$, bound the derivative at a vertex of label $`s`$ by counting all ordered pairs of possible other labels with multiplicities. This gives

```math
2\lt2L(G)\le9\sum_{t\in\Gamma}p_t p_{-s-t}.
```

Summing in $`s`$ gives $`2|S|\lt9`$. The right side summed over the whole group is nine.

### The label patterns

Every pair of distinct labels $`s,t`$ occurs together on an edge by pair coverage. It has a unique third label $`-s-t`$. Thus the pairs of distinct labels partition into triangles of three distinct labels summing to zero and individual directed pairs $`s\to t`$ of type $`s,s,t`$. The direction requires $`t=-2s`$, so indegrees and outdegrees are both at most one. A monochromatic edge on a label $`s`$ requires $`3s=0`$. Such a label cannot have a directed pair going out or coming in, by invertibility of doubling.

* Four labels are impossible. There can be at most one triangle, as two would share a pair. Without a triangle there are too many pairs for the four outdegrees. With one, the remaining three pairs meet the fourth label, exceeding its total degree bound of two.
* For three labels forming a triangle, each class is closed in the sense of Section 1. An edge using a class twice and another class once would require a directed pair. Thus each class has at most three vertices, impossible at this order.
* With three labels and no triangle all three pairs must form a directed cycle. With two labels there is just one directed pair.

The last cases are impossible by a weight estimate. The link at any vertex is triangle-free, as before. Its restriction to another class of weight $`a`$ therefore has edge sum at most $`a^2/4`$. To see this, combine nonadjacent positive weights without decreasing the sum until the support is a clique of size at most two. Hence a directed pair from a class of weight $`a`$ to a class of weight $`b`$ contributes at most $`a^2 b/4`$. These cases have no monochromatic edges. For class weights $`a+b+c=3`$, allowing $`c=0`$ in the two-label case,

```math
a^2b+b^2c+c^2a\le4.
```

On the boundary this follows from AM–GM. At an interior maximum the three partial derivatives are equal. The first minus the second is $`(b-c)^2-(a-b)^2`$, so all three pair distances are equal and all three weights are one. This proves the estimate and would give $`L(G)\le1`$.

Thus all labels $`g_i`$ are identical. Their common value generates $`\Gamma`$ and has order dividing three. The coordinate sum modulo three factors onto $`\mathbb Z/3\mathbb Z`$ from $`\Gamma`$, proving the lattice assertion. An arbitrary labeling with zero edge sums factors through this quotient and is therefore constant. $`\square`$

**Consequence.** Suppose a 3-graph admits any labeling by an abelian group with zero sum on every edge and with $`L\le1`$ inside each label class. Then every excess above one has a witness of order at most nineteen. Indeed, the labeling must stay nonconstant on a vertex-minimal witness.

## 4. An explicit separation for this case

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

I supplemented the endpoint search on 11 December 2026 with the linear objective, incidence rank, parity, divisibility barriers, edge lattices and non-uniform Lagrangian formulations. The search included the two branches, issues and PRs, recent combinatorics papers, DataCite, Hexagon and Palomar. I found no earlier resolution of the endpoint or this obstruction in those checks. Some sources were unavailable, including rate-limited OpenAlex requests. This bounded search cannot establish priority.

The [checker](compression_check.py) uses exact rational weights to test the replacement identities, including zero weights and vertices outside all positive edges. It also checks the possible label patterns in small odd cyclic groups and the arithmetic in the explicit bound. These are examples. The argument is by hand. The unrestricted endpoint requires ruling out or constructing a sequence of minimal witnesses of unbounded order. There is no independent review, refereeing or Lean verification.
