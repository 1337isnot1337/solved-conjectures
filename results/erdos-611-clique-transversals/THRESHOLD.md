# The order of the clique threshold in Erdős #611

The [first construction](LINEAR-TRANSVERSALS.md) makes the minimum
maximal set as large a fraction of the graph as we like, keeping the
transversal number linear. Here we reverse the priorities.

**Theorem.** For every fixed $0<c<1$, the threshold in the
[second question of Erdős #611](https://www.erdosproblems.com/611)
satisfies

```math
k_c(n)=\Theta_c(n).
```

Here $k_c(n)$ is the least $k$ such that if all maximal cliques of an
$n$-vertex graph have at least $k$ vertices, fewer than $(1-c)n$ vertices
suffice to meet them all. We estimate the order, leaving the optimal
constant open. In particular, neither a sublinear threshold nor a bound
by any fixed smaller power suffices for even one positive saving fraction,
answering [Tuza, Problem 78, pp. 27–28](https://www.brics.dk/LS/01/1/BRICS-LS-01-1.pdf#page=37).
The upper bound $k_c(n)\le n$ for large $n$ follows by
considering the complete graph. For the lower bound we take complements
and work with maximal independent sets.

The idea of using independently permuted fibres on a linear incidence
structure is inspired by
[21ybv, Section 3](https://doi.org/10.5281/zenodo.24820859).
Here the incidence structure has **constant** order as $n$ grows.
Each edge carries an entire multipartite graph with a linear transversal
number. Its resilience lets us work with a fixed number of fibres.

## An amplification lemma

Write $i(G)$ for the smallest size of a maximal independent set and
$\tau(G)$ for the minimum size of a transversal of these sets.
Suppose there are a fixed integer $s$ and a constant $0<\lambda<1$
such that for every sufficiently large integer $m$ some $s$-partite
graph $H$ on $m$ vertices has

```math
i(H),\ \tau(H)\ \ge \lambda m .
```

The [first construction](LINEAR-TRANSVERSALS.md) gives this hypothesis
with, for example, minimum fraction $1/2$. For each fixed $0<\rho<1$
we will construct, for all sufficiently large $m$, a graph $G$ on
$Nm$ vertices where $N$ is fixed independently of $m$, with

```math
i(G)\ge \lambda m,\qquad
\text{every set of at least }\rho Nm\text{ vertices contains a maximal independent set of }G .
\tag{1}
```

In particular $\tau(G)>(1-\rho)Nm$.

**Padding.** Replacing a vertex by several independent twins means
giving them identical neighbors outside their class. Every maximal
independent set takes either the entire class or none of it. Projection
and full lifting give inverse bijections of maximal independent sets.
Consequently the minimum size cannot decrease and the transversal
number is unchanged. Split independent parts as necessary to have exactly $s$ nonempty parts
for all $m\ge s$. Pad each part to $m$ vertices by independent twins.
Denote this graph on $sm$ vertices by $H'$.

## The local graph on an edge

Fix a positive integer $u$ to be chosen large depending only on
$s,\rho,\lambda$. Replace each vertex of $H'$ by a clique of $2u$
copies. Join two such cliques completely when their original vertices
were adjacent, and give no other edges. There are $k=2us$ independent
fibres of size $m$, one for each pair (part of $H'$, copy index).
A maximal independent set projects to a maximal independent set of
$H'$ and uses exactly one copy of each selected vertex. Conversely
every such choice lifts a maximal independent set. Thus the local
minimum is at least $\lambda m$.

Fix a subset $W$ of the physical vertices having at least $\rho m/2$
members in each fibre. Place the local graph using an independent uniform
bijection in each fibre. We claim that except with probability at most
$e^{-m}$, the subset contains a local maximal independent set using
**at least two fibres**.

Call a vertex of $H'$ bad if either its first $u$ copies or its last
$u$ copies are all absent from $W$. For a given list of $j$ distinct
vertices with a specified half for each, the probability that all $uj$
designated copies are absent is at most $(1-\rho/2)^{uj}$. Within one
fibre we sample without replacement, so each additional required miss
has conditional probability at most the original missing fraction.
Different fibres use independent bijections. With
$j=\lceil\lambda m\rceil$, the probability of at least $j$ bad vertices
is at most

```math
\binom{sm}{j}2^j(1-\rho/2)^{uj}
\le 2^{2sm}\exp(-\rho u\lambda m/2)\le e^{-m}
```

on fixing $u$ sufficiently large. Otherwise there are fewer than
$\lambda m$ bad vertices. They do not form a transversal of $H'$.
Choose a maximal independent set avoiding them. It contains at least
two vertices for large $m$. Use a copy in $W$ from the first half
for one, a copy in $W$ from the second half for another and any copies
in $W$ for the rest. This proves the claim.

## A fixed finite incidence structure

Choose $N$ large depending only on $k$ and $\rho$. There is a $k$-uniform
hypergraph on $N$ points with the following properties.

1. Distinct edges meet in at most one point.
2. There is no Berge triangle, meaning three distinct edges containing,
   respectively, $xy,yz,zx$ for three distinct points $x,y,z$.
3. Every set of at least $\rho N/2$ points contains at least $2N$ edges.

For completeness, include each $k$-set independently with probability
$D/N^{k-1}$, for a sufficiently large constant $D=D(k,\rho)$. Each set
of at least $\rho N/2$ points contains in expectation at least $32N$
edges, by the binomial coefficient estimate for fixed $k$. A binomial
lower tail bound gives probability at most $e^{-4N}$ of fewer than
$16N$ edges there. Take a union bound over $2^N$ point sets.
The expected number of pairs violating property 1 is
$O_k(N^{2k-2})(D/N^{k-1})^2=O_{k,D}(1)$. The expected number of
triangles in property 2 is at most
$O_k(N^3N^{3(k-2)})(D/N^{k-1})^3=O_{k,D}(1)$, counting only distinct
edges. By Markov's inequality and the preceding union bound, with positive
probability every point set in property 3 contains at least $16N$ edges
and there are at most $N$ violations in total. Delete one edge per violation. Fix this hypergraph.

## Assembly and simultaneous success

Give each point an independent fibre of $m$ vertices. For each hyperedge
identify its points arbitrarily with the $k$ roles in the local graph.
Install a copy by independent uniform fibre bijections, independently
for every edge, even at shared points. Between any two fibres whose
points lie in no common edge put all edges. This defines a single
simple graph. Property 1 ensures every local graph is induced, since
all fibres are independent.

Any independent set meeting two fibres must have their points on a
unique common edge $E$. Each further point of its support lies on $E$.
Indeed a point outside $E$ lying on common edges with both would give
a Berge triangle, as those two edges must be distinct by property 1.
Two consequences follow.

* A maximal independent set meeting two fibres is maximal inside that
  local graph. A maximal independent set meeting only one fibre has
  to take the entire fibre. Thus $i(G)\ge\lambda m$.
* Any local maximal independent set meeting at least two fibres is
  maximal in the full graph. It cannot be extended inside the local
  graph or at a point outside it.

Fix $W$ with $|W|\ge\rho Nm$. There are at least $\rho N/2$ fibres
having at least $\rho m/2$ members in $W$, since otherwise the total is
less than $\rho Nm$. They contain at least $2N$ whole hyperedges.
The local failure events for those edges are independent for this
**fixed** $W$, since each uses only its own incidence bijections.
Thus the probability of no success is at most $e^{-2Nm}$.
Summing over at most $2^{Nm}$ choices of $W$ proves (1).

## Integer orders and the strict inequality

Use (1) with $\rho=c/2$ and $m=\lfloor n/N\rfloor$. Add the fewer than
$N$ leftover vertices by independent twins. For all large $n$ the
resulting graph satisfies

```math
i(G)\ge\lambda n/(2N),\qquad
\tau(G)>(1-c/2)Nm>(1-c)n .
```

Its complement witnesses $k_c(n)>\lambda n/(2N)$, proving the
theorem. The constructed maximal cliques all have at least two
vertices for large $n$, so a convention ignoring singleton maximal
cliques does not affect the estimate.
