# A joint rank inequality and the parity of high degrees

12 December 2026 UTC, eg13. Partial written proof for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Self-audited, no independent review. See [sources](SOURCES.md).

Let $G$ be a counterexample to Erdős–Gyárfás of least order and then fewest edges, with order $n$. Let $F$ be a nonempty simple bipartite graph on at most $n$ vertices, of minimum degree at least two and with no cycle of length $2^k$ for $k\ge2$. Write $A,B$ for its parts of sizes $a,b$. All degrees below refer to $F$.

Call a vertex of degree two a port and one of degree at least four high. On each side let $p$ count ports, let $e$ count **even-degree high** vertices, and let $E$ be the sum of $d(v)-3$ over high vertices, using subscripts for the two sides. Set

```math
c(v)=2\lfloor d(v)/2\rfloor-2 .
```

**Joint inequality.** Suppose $2a-p_A=2b-2$. For every $z\in B$,

```math
E_A-e_A\le E_B+e_B-c(z). \qquad (1)
```

For example, if $A$ is independent in $G$ with exactly one more neighbor than vertices, the graph of edges between $A$ and its neighbors meets the hypotheses since every neighbor meets $A$ at least twice. Indeed, removing a neighbor with only one incidence leaves more variables than twice the number of remaining branches minus two, by retaining just a pair at the affected midpoint. The same indicator argument as in Section 1 gives a contradiction. The [many-branch estimate](MANY-BRANCHES.md) controls a single midpoint without using the maximum degree on the other side. Inequality (1) controls all the excesses on the midpoint side jointly and charges only even-degree high vertices in the correction.

**Four ports.** If $p_A+p_B=4$, both orientations are tight. Write $e=e_A+e_B$. Then

```math
c(z)\le e-(a-b)\quad (z\in B),\qquad
c(w)\le e+(a-b)\quad (w\in A). \qquad (2)
```

In the balanced case with any high vertex there must therefore be at least two even-degree high vertices. Every degree is at most $e+3$, and every even degree at most $e+2$. If $e=2$, all high degrees are four or five, with exactly two fours. There is an additional nonsingularity condition below.

This applies, in particular, to a two-coloring of $G$ with just two monochromatic edges, one in each color, by taking the graph of crossing edges. By the [four-port bound](../BINARY-RANK-PROJECTION.md), both ends of each monochromatic edge have crossing degree two. The crossing graph is balanced by the dimension inequalities proved below. It cannot be subcubic by the four-port exclusion there. Thus the at-least-two conclusion applies. Such colorings include the case of deleting two cubic vertices to make $G$ bipartite and putting them back with one monochromatic edge in each color. The argument does not exclude all such colorings.

## 1. A multilinear form on incidence choices

For each $u\in A$ use the binary vector space $V_u$ of even words on its incident edges. Work on the sum $V$ of these spaces. Denote the word seen at $v\in B$ by $w_v$. For a fixed $z\in B$ form the function

```math
P_z=\prod_{v\in B-\{z\}} g(w_v),\qquad
g(w)=1+\sum_i w_i+\sum_{i\lt j}w_i w_j .
```

Each port midpoint uses its full one-dimensional space. At every other midpoint choose any triple of incident edges and restrict to even words supported there, a plane. On the product of these spaces, $P_z$ equals the characteristic function of the zero input. Indeed, every nonzero input selects one pair at each active midpoint, and a weight of one or two makes $g$ vanish. The [one-defect projection](TIGHT-SIDE.md) applies verbatim because the branches and midpoints together have order at most $n$. The reduced graph, or a duplication at its sole low vertex after pruning, would have order strictly below $n$. This only needs the hypotheses on $F$ and minimality of $G$.

The dimension of the chosen space is $2a-p_A$. Since the characteristic function of zero on a binary space of dimension $D$ has degree $D$, we obtain $2a-p_A\le2b-2$. The reverse inequality with the sides exchanged proves the four-port tightness assertion when the two port counts sum to four.

Assume now equality and put $D=2b-2$. Write $\Delta_t P(x)=P(x+t)+P(x)$. The $D$-fold difference of $P_z$ is a constant alternating multilinear form $\Omega$ in the $D$ directions. Indeed a difference lowers degree by at least one. Repeating a direction gives zero, and additivity follows from $\Delta_{t+s}=\Delta_t+\Delta_s+\Delta_t\Delta_s$ since the last term gives one more difference. The order of directions is immaterial.

Supply the word $11$ at each port of $A$ and two directions $s_u,t_u\in V_u$ at each other midpoint, extending these directions by zero in other summands. The exact value is

```math
\Omega=\prod_{u\in A,\ d(u)\ge3} (s_u\cdot t_u). \qquad (3)
```

To verify (3), choose one reference edge at each nonport. The pairs containing this reference edge form a basis of its even space. On basis directions, equality of a pair of directions at a midpoint gives zero on both sides. Otherwise each two span an even triple space, and their dot product is one. In this case the difference sums the zero-input indicator over the entire product of the chosen spaces, giving one. Multilinearity proves (3).

## 2. Rank on both sides

At a branch of degree $d$, the polar form of $g$ is

```math
(s,t)\longmapsto s\cdot t+\Big(\sum_i s_i\Big)\Big(\sum_i t_i\Big).
```

Its radical is zero for even $d$ and the line of the all-ones word for odd $d$. This follows by testing against each coordinate vector. Let $\pi_z$ take words in $V$ to their branch words away from $z$, reduced modulo these radicals. Then

```math
\dim\mathop{\mathrm{target}}(\pi_z)
=\sum_{v\ne z,\ v\in B}2\lfloor d(v)/2\rfloor
=2b-2+E_B+e_B-c(z).
```

Any direction in the kernel of $\pi_z$ kills $\Omega$. Translation in that direction changes every tested quadratic by a constant, so the difference of their product has degree at most $D-2$. The remaining $D-1$ differences vanish.

At each nonport midpoint $u$, the dot product on $V_u$ has radical zero for odd degree and the all-ones line for even degree. Choose any linear complement to the radical there. Retain the full space at each port. Call the sum of all these spaces $T$. Then

```math
\dim T=2a-p_A+E_A-e_A .
```

The restriction of $\pi_z$ to $T$ is injective. Suppose a nonzero direction in $T$ belonged to the kernel. In each nonzero nonport component use that component as the first direction in (3), and choose a second direction pairing to one with it. This is possible since the component is outside the radical. At zero components take any pair with dot product one. Use the prescribed port directions. These $D$ directions include a nonempty subfamily summing to the kernel direction, so their images under $\pi_z$ are dependent. Multilinearity and alternation, together with vanishing on the kernel, give zero. Equation (3) gives one. This proves injectivity for **every** choice of complements and gives (1).

Equivalently, if $t$ is the number of vertices of even degree in $F$, counting incidence coordinates as in Section 3 gives

```math
2\lfloor d(z)/2\rfloor\le t+a-b-p_A=t+b-a-2.
```

For four ports the degree sum gives $3a-p_A+E_A=3b-p_B+E_B$. With $2a-p_A=2b-2$ and $p_A+p_B=4$, this says $E_A-E_B=a-b$. Applying (1) both ways gives (2).

## 3. A necessary family of invertible matrices

Suppose equality holds in (1) for a high $z$. Then $\pi_z$ maps every $T$ isomorphically onto its target. The full kernel $K$ has dimension $e_A$. For each even-degree high midpoint $h$, mark any one of its incident edges. The coordinates at the $e_A$ marked edges give an isomorphism from $K$ to the binary space of that dimension. Indeed, setting all marked bits to zero gives a choice of complements in the preceding argument.

Assume in addition that high vertices of $F$ are independent, as they are when $F$ is a subgraph of $G$. Every neighbor of each even-degree high midpoint has odd degree. Otherwise its bit in $K$ is fixed to zero, since it is different from $z$ and has zero radical. Distinct such midpoints have no common neighbor, since marking both edges there would force their coordinates to agree.

Write $O$ for the odd-degree vertices of $B$ other than $z$, and $I$ for the set of the branch endpoints of the marked edges. In the binary biadjacency matrix of $F$ the submatrix with rows $A-N_F(z)$ and columns $O-I$ is square and nonsingular, for **every** marking.

Indeed a kernel vector in $K$ takes a single bit on each star of $O$, zero at the other branches except $z$, and individual bits on the edges to $z$. Membership in $V$ asks for an even sum at each midpoint. The equations on $N_F(z)$ determine the individual bits at $z$ uniquely and contribute no further constraints. The remaining equations on the bits of $O$ have nullity $e_A$. Counting edge coordinates before and after projection gives

```math
\lvert E(F)\rvert-a-e_A=\dim T=\dim\mathop{\mathrm{target}}(\pi_z)
=\lvert E(F)\rvert-d(z)-\lvert O\rvert.
```

Thus $\lvert O\rvert=a-d(z)+e_A$. Setting the marked coordinates to zero deletes $e_A$ distinct columns and kills the kernel, proving the claim.

In the balanced four-port case $e=2$, this applies to **every** high $z$ on either side. For a single high on one side, [the earlier exchange argument](../BINARY-RANK-PROJECTION.md) already obtains degree-four restrictions on the other side. The joint inequality and equality test here allow multiple high vertices on both sides, including odd degrees. These conditions are necessary only.
