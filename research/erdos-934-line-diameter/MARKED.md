# A strict saving for cliques in powers of line graphs

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357) · [Spectral estimate](GAP.md) · [Sources](SOURCES.md)

**Theorem.** Let $`G`$ be a finite simple graph with maximum degree at most $`d`$, and $`t=k+1\ge2`$. Suppose a nonempty set of $`m`$ marked edges forms a clique in $`L(G)^t`$. Then

```math
m\le\frac{3d^t}{2\left(1+\dfrac{4^{-k}}{400(1+100k)}\right)}.
```

The paths certifying proximity can use arbitrary edges of $`G`$. This gives a strict leading-coefficient saving over [Cambie et al., Theorem 8](https://arxiv.org/pdf/2103.11898#page=3) at each fixed exponent. The earlier sharp or stronger bounds at low exponents still apply. For the special case where every edge is marked the [spectral estimate](GAP.md) gives a larger saving.

The proof uses a stability form of the counting idea of Cambie et al., Proposition 13 and Claim 14. We count exact walks to avoid decomposing vertices into distance layers. An explicit clipped linear charge measures the loss from vertices with few marked neighbors. It allows us to transfer the problem to a walk using only marked edges.

## 1. A version of the spectral estimate allowing failures

Let $`H`$ be the spanning subgraph consisting of the marked edges. Write $`h_y=\deg_H(y)`$, $`\pi(y)=h_y/(2m)`$, and

```math
p=\frac{d^{k+1}}{2m},\qquad \varepsilon=\frac{3p-1}{2}.
```

Draw two independent uniform oriented edges of $`H`$, with replacement. Let $`\gamma`$ be the probability that none of the four endpoint pairs can be joined by a walk of exactly $`k`$ steps **in $`H`$**.

**[Robust spectral estimate](GAP.md).** If $`\varepsilon\ge0`$, then

```math
\varepsilon+\gamma\ge4^{-k}/800. \tag{8}
```

We will show $`\varepsilon\ge0`$ together with a stability bound

```math
\overline\beta:=\sum_y\pi(y)\left(1-\frac{h_y}{d}\right)\le64\varepsilon. \tag{9}
```

This suffices because an ambient walk witnessing proximity can rarely require an unmarked step near equality.

## 2. Charging marked edges at one vertex

Fix a vertex $`x`$ of maximum marked degree $`j=\max_y h_y`$. Let $`S`$ be the set of vertices reachable from $`x`$ by a walk of exactly $`k`$ steps in $`G`$, and let $`C=V(G)\setminus S`$. In particular $`|S|\le d^k`$. For each vertex $`y`$ put

- $`w_y`$ equal to the number of length $`k+1`$ walks from $`x`$ to $`y`$ in $`G`$ starting with a marked edge,
- $`v_y`$ equal to the number starting with an unmarked edge,
- $`m_y`$ equal to the number of marked neighbors of $`y`$ in $`S`$.

We have $`\sum_y w_y\le jd^k`$, $`\sum_y v_y\le(d-j)d^k`$ and $`m_y\le w_y+v_y`$, the last by appending a distinct final edge for each counted neighbor. Put

```math
a_y=w_y/j,\qquad b_y=\min(m_y,w_y)/j,\qquad
\ell_y=m_y-jb_y,\qquad q_y=\mathbf{1}_{y\in C}(h_y-m_y)/j.
```

Thus $`0\le\ell_y\le v_y`$, $`b_y\le\min(a_y,1)`$ and $`q_y\le1-b_y`$. If $`yz`$ is a marked edge within $`C`$, then $`a_y+a_z\ge1`$. Indeed, for each marked edge $`xu`$ there must be an exact $`k`$-step walk in $`G`$ between endpoints of $`xu`$ and $`yz`$, by the [parity argument](README.md). It cannot start at $`x`$. Prepending $`xu`$ gives a walk counted by $`w_y+w_z`$, distinct for each $`u`$.

Define

```math
g(a)=\min\{1,\max\{0,2a-1/2\}\},\qquad
D_y=\frac32 a_y-b_y-q_y g(a_y).
```

For each marked edge $`yz`$ within $`C`$, the two charges $`g(a_y),g(a_z)`$ sum to at least one, by monotonicity and $`g(a)+g(1-a)=1`$. All marked edges meeting $`S`$ are counted at least once by $`\sum_y m_y`$. Consequently

```math
m\le\sum_y m_y+j\sum_y q_y g(a_y)
=\frac32j\sum_y a_y-j\sum_y D_y+\sum_y\ell_y.
\tag{10}
```

To bound the slack define $`B(a,b)=3a/2-b-(1-b)g(a)`$ for $`0\le b\le\min(a,1)`$. For $`a\le1/4`$ this is at least $`a/2`$, and for $`a\ge3/4`$ it equals $`3a/2-1\ge a/6`$. On the middle interval

```math
B(a,b)=2(a-1/2)^2+(3/2-2a)(a-b).
```

In particular $`B(a,b)\ge(a-b)/6`$ there as well. Both sides are affine in $`b`$, and this holds at $`b=0`$ since $`B(a,0)=(1-a)/2`$, and at $`b=a`$ by the square. Hence

```math
D_y=B(a_y,b_y)+(1-b_y-q_y)g(a_y)
\ge (a_y-b_y)/6+(1-h_y/j)g(a_y)\ge0. \tag{11}
```

Set $`E=(d+j/2)d^k-m`$. From (10),

```math
E\ge j\sum_y D_y+\frac32j\left(d^k-\sum_y a_y\right)\ge0.
\tag{12}
```

In particular $`2m\varepsilon=3d^{k+1}/2-m=E+(d-j)d^k/2\ge0`$.

## 3. Degree stability

First, by (11)–(12),

```math
\sum_{y\in S}h_y=\sum_y m_y\ge j\sum_y b_y
\ge jd^k-\frac{20}{3}E.
```

Since $`|S|\le d^k`$, the contribution of $`S`$ to $`\sum_y h_y(1-h_y/j)`$ is at most $`\sum_{y\in S}(j-h_y)\le20E/3`$.

For vertices in $`C`$ with $`a_y\ge3/8`$, (11) and $`g(a_y)\ge1/4`$ bound the contribution by $`4j\sum_y D_y\le4E`$. For vertices in $`C`$ with $`a_y\lt3/8`$, bound the contribution by the sum of their marked degrees $`h_y=j b_y+\ell_y+j q_y`$.

- In this range $`B(a_y,b_y)\ge b_y/12`$, by the lower bound $`a_y/2`$ up to $`1/4`$, then $`2(a_y-1/2)^2\ge1/32`$ up to $`3/8`$. Thus the sum of the first terms is at most $`12E`$.
- The middle terms sum to at most $`(d-j)d^k`$.
- Each edge counted by the last terms goes to a vertex $`z`$ with $`a_z\gt5/8`$. Every such vertex satisfies $`D_z\ge B(a_z,b_z)\ge1/32`$ by the same square or the large-$`a`$ formula. It receives at most $`j`$ such edges. The last terms therefore sum to at most $`32E`$.

The total is at most $`55E+(d-j)d^k`$. Since $`E\le2m\varepsilon`$ and $`(d-j)d^k\le4m\varepsilon`$, division by $`2m`$ gives at most $`57\varepsilon`$. Replacing $`j`$ by $`d`$ in the average costs at most $`1-j/d\le 2\varepsilon/p\le6\varepsilon`$. This proves (9).

## 4. Transfer to the marked walk

Let $`M`$ be the probability that two independent vertices of law $`\pi`$ are joined by a $`k`$-step walk in $`G`$ but by none in $`H`$. Start from a vertex $`y`$ of positive marked degree and assign probability $`1/d`$ to each incident edge of $`G`$ at every step, killing the walk with the remaining probability. A reachable endpoint $`z`$ counted by this event receives mass at least $`d^{-k}\ge\pi(z)/p`$, all via walks using at least one unmarked step.

Start this process with law $`\pi`$. The subdistribution of walks still alive and using only marked steps is bounded at each time by $`\pi`$, because each marked transition has probability $`1/d\le1/h_y`$ and $`\pi`$ is stationary for simple random walk on $`H`$. Thus the chance of taking a first unmarked step at a specified time is at most $`\overline\beta`$. Summing over times and using the endpoint mass bound yields $`M\le pk\overline\beta`$.

Each of the four endpoint pairs of the independent edges has law $`\pi\otimes\pi`$, and at least one pair admits the required walk in $`G`$. A union bound gives $`\gamma\le4M`$. We can assume $`\varepsilon\le1/1000`$ since the desired bound follows immediately otherwise. Then $`p=(1+2\varepsilon)/3\le0.334`$, so (9) implies $`\gamma\le100k\varepsilon`$. Inserting this into (8) proves

```math
(1+100k)\varepsilon\ge4^{-k}/800,
```

which rearranges to the stated inequality.

[Exact checks](check_marked.py) cover all edge markings on four labelled vertices for walk lengths one through four. Run `python3 -B check_marked.py` from this directory. The proof is independent of this calculation.
