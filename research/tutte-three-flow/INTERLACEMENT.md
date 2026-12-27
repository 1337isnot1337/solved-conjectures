# Three-flows from parity on an Euler circuit

**Partial result for Tutte's 3-flow conjecture.** The criterion below uses a perfect matching of the original graph. For a fixed matching it gives a test by counting paths in an auxiliary graph modulo two. An odd cycle count gives a prescribed orientation at a vertex and a composition rule across a five-edge cut. The tests are sufficient. The full four-edge-connected problem is open in this note.

The exact target is ProofAtlas rank 228, <https://www.proofatlas.ai/open-problems/#problem-tuttes-3-flow-conjecture>, tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/375>. See Conjecture 1.2 in <https://arxiv.org/pdf/1406.1554#page=2> and the 5-regular formulation in <https://arxiv.org/abs/1503.03572>.

## The criterion

Let $G$ be a finite loopless 5-regular multigraph on $n=2k$ vertices, with $k\ge 1$. Fix a perfect matching $M$ such that $H=G-M$ is connected. Each vertex occurs twice on an Euler circuit of $H$. Read the cyclic word $W$ of the visits, counting the start once. Its **interlacement graph** $I$ joins two vertices if their visits alternate around the circuit.

* For distinct $a,b$, let $P(a,b)$ count the matchings $B$ in $I$ missing precisely $a,b$ for which the union of $B$ and $M$ is connected. Equivalently, this union is a spanning path from $a$ to $b$ with first and last edges in $M$.
* Let $C$ count perfect matchings $B$ in $I$ for which the union of $B$ and $M$ is connected. Each union is an alternating cycle. Use distinct copies of coincident edges, also when $n=2$.

Call an orientation **compatible with $M$** if at every vertex four edges have the same direction relative to the vertex and the matching edge is one of those four. Call the remaining edge the minority edge.

**Theorem 1.** If some $P(a,b)$ is odd, $G$ admits an orientation compatible with $M$. If $C$ is odd, every prescription at one vertex of its majority direction and any minority edge in $H$ has an odd number of compatible extensions. In fact, for any such prescription the number of extensions is congruent to $C$ modulo two. In particular the parity of $C$ is independent of the Euler circuit.

A compatible orientation gives a nowhere-zero integer 3-flow. In detail, let $D$ be its incidence matrix, with a positive sign at the tail, and write $\mathbf 1$ for the all-ones vector. The entries of $D\mathbf 1$ are $3$ or $-3$. The equation

```math
D z=D\mathbf 1/3,\qquad 0\le z\le 1
```

has a fractional solution $\mathbf 1/3$ and hence an integral one by integral network flow. Now $\mathbf 1-3z$ is a circulation with entries $1$ and $-2$.

## Marking one of two visits

At each vertex $v$ choose one of its visits. Read the chosen visits from a fixed start, numbering them from zero. Let $f_v$ be the parity of the number at $v$.

The choices give a compatible orientation, up to reversal, precisely when the two ends of every matching edge have opposite parities. Indeed, orient the edges of $H$ along or against the circuit, changing between these two directions exactly at the chosen visits. The number of changes is even. The chosen visits alternate between two edges pointing out and two pointing in. Each other visit has one edge in each direction. Thus the two ends of every matching edge have opposite majorities in $H$ and the direction on that edge is forced. Conversely, at each vertex of a compatible orientation the pattern on $H$ is three to one. Exactly one visit has two edges pointing the same way relative to the vertex. These are precisely the changes of direction around the circuit.

Work over the two-element field. Write $x_v=0$ to select the first visit and $x_v=1$ for the second. For a matching edge $p=uv$ put $g_p=f_u+f_v$. The sum of all $g_p$ is $k$ modulo two since exactly $k$ positions are odd. Thus requiring $g_p=1$ at every pair except one root pair $r$ suffices. The product

```math
F(x)=\prod_{p\in M,\ p\ne r}g_p(x)
```

is the indicator of a compatible choice.

Each $f_v$ has degree at most two. For $w\ne v$ the contribution of $w$ is the indicator that its chosen visit precedes the chosen visit of $v$. This is a Boolean function of $x_v,x_w$. The coefficient of $x_v x_w$ in its multilinear polynomial is the sum modulo two of its four values. The sum is odd exactly when the two visits of $v$ separate the two visits of $w$. Thus the degree-two part of $f_v$ is

```math
Q_v=x_v\sum_{w\in N_I(v)} x_w .
```

Consequently $F$ has degree at most $2(k-1)=n-2$. When extracting terms of this degree we can discard every product with a repeated variable, since multilinear reduction lowers its degree.

## Counting paths

Fix $x_a$ and $x_b$ arbitrarily. The parity of the number of compatible choices with these fixed values is the sum of $F$ over the remaining Boolean cube. Only a monomial containing every free variable has nonzero sum. Since $\deg F\le n-2$, this parity is exactly the coefficient of the product of all variables except $x_a,x_b$ in the product of the factors $Q_u+Q_v$ for $uv\ne r$ in $M$.

For each such pair the factor is the sum of $x_i x_j$ over edges of $I$ leaving the pair. An edge inside the pair occurs twice and cancels. Hence a contribution chooses a matching $B$ missing $a,b$ and assigns each of its edges to one of the two matching pairs it joins. Each nonroot pair receives one edge and $r$ receives none.

Contract the edges of $M$. There are $k$ vertices and $k-1$ edges, with maximum degree two. A tree component avoiding the root cannot receive enough edges. A cycle component avoiding the root admits two assignments, which cancel, including a two-edge cycle with parallel edges. A loop contributes zero by the earlier cancellation. Thus only a spanning tree contributes. Its assignment is unique, by assigning each edge to its endpoint farther from $r$. Uncontracting gives exactly the paths counted by $P(a,b)$. This proves the stronger identity

```math
\#\{\text{compatible choices with both specified visits}\}
\equiv P(a,b)\pmod 2.
```

It also works for $n=2$, when the product is empty.

## Prescribing the minority edge

Choose $v$ and use its matching pair as $r$. Fix a minority edge in $H$ at $v$ and a majority direction. The unmarked visit at $v$ must contain the minority edge, so $x_v$ is fixed. Once the marked visit has the prescribed direction, there is exactly one parity of the number of selected visits strictly between the two visits of $v$ that puts the minority on the prescribed edge. Indeed, each intervening mark reverses the direction along the circuit. If the marked visit comes second in the linear reading, one may use the complementary interval, since together the intervals contain $n-1$ marks. Each compatible choice meeting the conditions gives exactly one orientation with this prescription.

Write $L_v$ for the parity in the interval from the first visit to the second. This is affine linear, with linear part the sum of $x_w$ over the neighbors of $v$ in $I$. A vertex with both visits inside contributes one regardless of the choice. The two conditions $x_v=c$ and $L_v=d$ have indicator

```math
(1+x_v+c)(1+L_v+d).
```

Multiply by $F$ and sum over the entire cube. Now only the term of degree $n$ can survive, so the extra two factors contribute exactly $Q_v$. The selected edges form a perfect matching $B$ in $I$. The root receives the edge at $v$ and each other pair receives one edge as before. After contraction, every component is a cycle. Components avoiding the root cancel in pairs. In a connected cycle the assignment is unique, since the edge assigned to the root is fixed. For $n=2$ the root receives the sole edge of $B$ directly. This gives $C$ modulo two and finishes Theorem 1.

## Composition across five edges

**Theorem 2.** Take two disjoint graphs as in Theorem 1. At each of two vertices, one in each graph, delete the vertex and retain the five ends at its neighbors. Join the ends by any bijection that pairs the two original matching ends. The joining edge formed by those ends belongs to the new matching together with all surviving matching edges. If both original cycle counts are odd, so is the new one.

First, $H-v$ is connected at the deleted vertex of either factor. Otherwise its components receive positive even numbers of edges from $v$, hence there are two with two each. Their visits occupy the two intervals between visits to $v$, so $v$ has no neighbor in the interlacement graph. This contradicts $C$ odd. The new complementary graph is therefore connected.

Every compatible orientation of the joined graph restricts to compatible orientations of the two original graphs after restoring the vertices. To see this, give a vertex sign $+1$ for four edges out and $-1$ for four edges in. Inside one side the endpoints of each surviving matching edge have opposite signs. Only the endpoint of the joining matching edge is left over, with sign $s$. The net divergence of the side is $3s$. The five joining edges therefore have majority direction prescribed by $s$, including the joining matching edge. At the restored vertex the matching edge is again in the majority. Conversely, compatible orientations of the two factors with opposite directions on paired ends give a compatible orientation after joining.

Prescribe a majority direction and a nonmatching minority edge at a surviving vertex on the first side, identifying its edges before and after the joining. Each compatible orientation of the first factor extending the prescription fixes a valid prescription at the deleted vertex of the second factor. Each has an odd number of completions by Theorem 1. There are an odd number of first-factor choices for the same reason, so the new count is odd.

If both original graphs are $t$-edge-connected for $t=4$ or $5$, the joined graph is also $t$-edge-connected. A cut splitting at most one of the two sides has size at least $t$ by restoring the other side to a vertex or by counting the five joining edges. When a cut splits both sides, let $b$ count edges between the two parts inside one side. In the original factor the two corresponding cut sizes sum to $2b+5\ge 2t$. Thus each side contributes at least $t-2$ edges and together they contribute at least $t$.

## Scope

The matching here pairs individual vertices in advance and every matching edge must lie in the majority at both ends. The pseudoforest method in <https://hexagonmath.org/pdf/2612.06561v1> seeks a matching between tree components after a bisection has been chosen. It remains to deal with graphs for which no choice of $M$ gives an odd path count or for which the prescribed matching construction itself fails.
