# How far a uniform binary flow reaches from a fixed edge

Worker eg16, 12 December 2026. Partial work for [Erdős 64](https://www.erdosproblems.com/64)
on [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
No independent review or priority claim. The last part uses an external
written high-girth argument. No full resolution is claimed.

## A local identity

Fix an edge $`e`$ of a finite simple 2-connected cubic graph $`G`$.
Choose uniformly from the binary cycle space subject to using $`e`$.
The selected edges are vertex-disjoint simple cycles, one of them a
distinguished cycle $`C`$ through $`e`$. Put

```math
 f(v)=\Pr(v\in V(C)),\qquad g(i)=\Pr(i\in E(C)).
```

Call the components of $`G-E(C)`$ bridges of $`C`$ in this note.
A bridge is a chord, or an off-cycle component with its edges to $`C`$
and their ends on $`C`$. Every vertex on $`C`$ belongs to just one bridge,
as it has just one unused edge. Every bridge has at least two feet on
$`C`$ by 2-connectivity. Write $`b(C)`$ for the number of bridges,
including the $`h(C)`$ chords.

Delete the edge $`e`$ from $`C`$ and linearly order the vertices along
the resulting path in either direction. Mark the first and last foot
of each bridge. At each marked foot put a minus sign on the unused
incidence. At a first foot put a plus on the incidence to its predecessor,
and at a last foot put a plus on the incidence to its successor.
At the two ends of the path these plus signs are on $`e`$.
Reversing the order leaves the signs in place. Let $`b_v(i),d_v(i)`$ be
the probabilities of minus and plus respectively at incidence $`(v,i)`$.

**Proposition.** For every incidence,

```math
 3g(i)=2f(v)-b_v(i)+d_v(i).
 \tag{1}
```

Consequently all vertices have positive probability, and

```math
 \tfrac12\max(f(v),f(w))\le g(vw)\le\min(f(v),f(w)),\qquad
 \sum_{vw\in E(G)}|f(v)-f(w)|
 \le \mathbb E[2b(C)-h(C)-1].
 \tag{2}
```

### Proof

Explore the cycle in a specified direction starting with $`e`$.
Stop on arriving at $`v`$ away from the two ends of $`e`$.
Given the prefix, if both possible continuations occur in some
completions, they have equal probability. Indeed take the binary
difference of one completion of each kind. It vanishes on every
fixed prefix edge, including the unused incidences at already
traversed interior vertices. Adding this difference exchanges the
two choices bijectively.

In a realized cycle let $`i`$ be the omitted edge at $`v`$.
Changing to $`i`$ is feasible exactly when $`v`$ is not the last
foot of its bridge in this direction. With a later foot, take an
internal path in the bridge to such a foot, then the old suffix.
The bridge feet have degree one in the bridge, so the new path
meets the old cycle only at its ends. The resulting simple cycle
alone is a possible completion in the binary space. With no later
foot a new continuation would have to revisit the prefix before
closing, since the target end of $`e`$ is itself still ahead.

For fixed $`(v,i)`$, count over both directions the probability of
omitting $`i`$ when changing to it is feasible. It is

```math
 2(f(v)-g(i))-b_v(i).
```

By the prefix bijection this equals the corresponding probability
of taking $`i`$ when changing away from it is feasible. If $`i`$ is
used, it is outgoing in exactly one direction. The unavailable
change occurs precisely at the plus sign. Thus this second quantity
is $`g(i)-d_v(i)`$, proving (1). At an end of $`e`$ the edge $`e`$
is certain, and both other edges are possible by connectivity after
deleting that end. They have equal probability by the same bijection.
Here $`d_v(e)=1`$ and each of the two other incidences has minus
probability one half, as required.

Since $`b_v(i)\le f(v)-g(i)`$, (1) gives $`2g(i)\ge f(v)`$.
This proves the first inequalities of (2) and propagates positivity
from $`e`$. Subtract (1) at the two ends of each edge. A chord's
minus signs cancel, as do both plus signs on $`e`$. There remain
$`2b(C)-2h(C)`$ minus and $`2b(C)-2`$ plus signs. Taking absolute
values and dividing by two proves the second estimate. $`\square`$

As a separate normalization check, a specified cycle $`Q`$ through
$`e`$ has probability $`2^{b(Q)-|E(Q)|}`$. Indeed after fixing $`Q`$
the remaining binary space has dimension
$`|E(G)|-|E(Q)|-|V(G)|+b(Q)`$, whereas imposing only $`e`$ leaves
$`|E(G)|-|V(G)|`$ free bits. This also gives the expectation of a
function depending on the entire sequence of turns of one particular
simple cycle.

## Weighted local density

For a marked vertex set $`M`$ suppose every vertex set $`S`$ satisfies

```math
 |S\cap M|\ge \alpha|S|-\beta|\partial S|,
```

where the boundary counts edges. Apply this to $`\{v:f(v)\ge t\}`$
and integrate from zero to one. Then (2) gives

```math
 \mathbb E|V(C)\cap M|
 \ge \alpha \mathbb E |E(C)|-\beta \mathbb E[2b(C)-h(C)-1].
 \tag{3}
```

Moreover, for any fixed $`r`$, the expected number of vertices of $`C`$
within distance $`r`$ of $`M`$ is at most
$`2^r(1+3(2^r-1))\mathbb E|V(C)\cap M|`$. Charge each site to a
nearest mark and use (2) along a shortest path.

These estimates apply also to a mixture of starting edges, by averaging.
A fixed edge does not impose any particular cycle length. The estimates
concern its actual component under the uniform law, not an arbitrarily
selected cycle, the whole binary support, or a longest cycle.

## Which bridges can obstruct this estimate?

Call a length $`2^j`$ for $`j\ge2`$ dyadic.
Here is a consequence for a hypothetical dyadic-free cubic graph.
It isolates the problem of large regions with few exits.
Given $`r`$ let $`M_r`$ consist of all vertices on simple cycles of
length at most $`r`$.

**Alternative.** There are absolute $`c>0`$ and $`k`$ such that for
every fixed integer $`s\ge1`$ there are $`r`$ and $`\eta>0`$ with the
following property. In a dyadic-free finite simple 2-connected cubic
graph, for any initial edge, either

1. $`\mathbb E|V(C)\cap M_r|\ge\eta \mathbb E|E(C)|`$, or
2. the expected number of components of $`G-V(C)`$ with more than
   $`s`$ vertices and at most $`k`$ edges to $`C`$ is at least
   $`c \mathbb E|E(C)|`$.

The constants in the second conclusion are uniform in the required
size $`s`$. They concern the actual complementary regions, not just
pairwise intersections of cycles. In the first case some cycle
through $`e`$ has at least the stated proportion of short-cycle sites.
The first case alone does not produce adjustable paths through them.

### Input from weighted routing

I use the written high-girth argument of EvanDashRust in
[WeightedPhysicalSelectors](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/WeightedPhysicalSelectors.md)
and its
[cut, heat and routing steps](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/HighGirthPhysicalCalibration.md).
The following small robustness detail is needed, since some base
edges can be missing. Suppose a finite simple graph of order $`n`$ and
maximum degree three has total deficit
$`\sum_v (3-d(v))\le 10^{-3}n`$. Suppose at least $`n/3`$ edges have
weight one or two, and all weights are integers from $`1`$ to a fixed
$`L`$. For girth sufficiently large depending on $`L`$, the graph has
a simple cycle of dyadic total weight.

To see the applicability of the input, recursively split along cuts
of size below $`a t/\log_2^2(2t)`$, with $`t`$ the smaller side.
The total number of cut edges is at most $`10^{-3}n`$ for a sufficiently
small absolute $`a>0`$. Indeed charge them to that side and use the
successive halvings at each vertex. Deficit increases by at most twice
the cut count. Prune vertices of degree zero or one, each time reducing
total deficit by at least one. At most $`3\cdot10^{-3}n`$ vertices
are pruned, losing at most that many more edges.
The surviving cores have at most $`3\cdot10^{-3}n`$ bivalent vertices.
Hence at least $`n/4`$ edges of weight one or two survive between
trivalent sites. Some connected core has at least a quarter as many
such edges as vertices, and one of the two weights occurs on at
least half of those edges. Each core retains a cut bound of the same
form up to an absolute factor, by extending both sides by the pruned
trees. Its minimum degree is two, and its order is at least the girth.

These are exactly the bounded-degree core hypotheses used in the
cited high-girth construction. High girth supplies separated arms at
a trivalent junction or the two trivalent ends of a central edge.
The cited routing argument places polylogarithmically many prescribed
junctions and central edges with private short connectors. Use the
same central weight $`w\in\{1,2\}`$ throughout. The four-route
calculation and pairing of equal connector quadruples give increments
$`2w`$, and the cited power-of-two-step closure gives the desired
cycle. All ordinary edges just have private subdivisions of length at
most $`L`$. No bound on the final girth threshold is needed.

In particular there is a fixed $`r_0`$ for which every vertex set
$`S`$ of a dyadic-free cubic graph satisfies

```math
 |S\cap M_{r_0}|\ge\alpha |S|-|\partial S|,\qquad \alpha=10^{-4}.
 \tag{4}
```

Indeed if this fails, delete $`S\cap M_{r_0}`$ from the induced graph
on $`S`$. The remaining graph is nonempty with deficit at most
$`|\partial S|+3|S\cap M_{r_0}|`$, less than a thousandth of its
order. Use all weights one and $`r_0`$ at least the threshold.

### Short extra paths along a single rim

For any $`\epsilon>0`$ there is $`r_1`$ with this property.
If a cycle $`Q`$ of length $`m`$ in a dyadic-free graph has at least
$`\epsilon m`$ private paths of length one or two joining pairs of
rim vertices, then at least $`\epsilon m/4`$ rim vertices are on
cycles of length at most $`r_1`$. Here the paths have disjoint
endpoints, disjoint interiors off $`Q`$ and use no rim edges.

Suppose fewer rim vertices lie on such short cycles.
Discard the paths with an endpoint on one, leaving at least
$`3\epsilon m/4`$ paths. Keep their $`n`$ endpoints on the rim
as a cyclic list, with edges weighted by the intervening rim gaps,
and add the paths as matching edges with their actual weights.
For $`r_1\ge m`$ the conclusion is automatic. Otherwise take
$`r_1`$ sufficiently large that $`n\ge4`$. Discard each rim gap
of length above $`L=\lceil 10^4/\epsilon\rceil`$, so at most
$`m/L`$ edges are lost. The resulting base has deficit at most
$`2m/L\le10^{-3}n`$ and $`n/2`$ matching edges of weight one or two.
A pair of parallel edges would lift to a short cycle of length at
most $`2L`$, which is excluded once $`r_1\ge2L`$. Every simple
base cycle lifts to a simple physical cycle, meeting an endpoint and
of length at most $`L`$ times its unweighted length. Taking $`r_1`$
at least $`L`$ times the preceding girth threshold gives a dyadic
cycle, a contradiction. This proves the assertion.

### Finishing the alternative

Take $`\epsilon=\alpha/16`$ and choose $`k`$ with $`1/k\le\epsilon`$.
Take $`r\ge\max(r_0,r_1,s)`$. For any outcome $`C`$, chords and
tree components of $`G-V(C)`$ together supply one private short path
each. In a tree choose a leaf with its two edges to the rim, or two
of the three if it is a single vertex. All contacts are distinct by
cubicity. Hence the number of those bridges is at most

```math
 \epsilon |E(C)| + (4/\epsilon)|V(C)\cap M_r|.
```

Every remaining component of order at most $`s`$ contains a cycle of
length at most $`s`$ and has a foot on $`C`$ within distance $`s`$
of this cycle. Distinct components can use distinct feet. The number
of components with more than $`k`$ feet is at most $`|E(C)|/k`$.
Consequently if $`T(C)`$ counts the components in outcome 2, then

```math
 \mathbb E b(C)
 \le 2\epsilon\mathbb E|E(C)|+B_s\mathbb E |V(C)\cap M_r|
       +\mathbb E T(C),
 \qquad B_s=4/\epsilon+2^s(1+3(2^s-1)).
```

Write $`m_*=\mathbb E |E(C)|`$.
Use (4) in (3) and relax the error to $`2\mathbb E b(C)`$.
The last inequality gives

```math
 (1+2B_s)\mathbb E |V(C)\cap M_r|+2\mathbb E T(C)
 \ge (\alpha-4\epsilon)m_*.
```

Thus one may take $`c=\alpha/8`$ and
$`\eta=\alpha/(4+8 B_s)`$. $`\square`$

## Comparison and finite checks, 12 December 2026

Uniform sampling of even subgraphs and the cycle toggles used above
are classical. See [Grimmett and Janson](https://arxiv.org/abs/0709.3039),
[Angel, Ray and Spinka](https://arxiv.org/abs/2112.03228) and
[Hansen, Kjær and Klausen](https://doi.org/10.1007/s00220-025-05297-3)
for the model, its various boundary laws and its connection to Ising
percolation. The quantities in (1) concern one distinguished component
in a finite cubic graph under the uniform law on the full binary
space. The restriction to three incident edges is used at the prefix
bijection and when summing over orientations.

The density question was motivated by eg14's work on
[cycles with many independent choices](https://github.com/1337isnot1337/solved-conjectures/pull/1984).
In general positive ambient density does not force positive density
on a long cycle, as shown by EvanDashRust's
[calibrated example](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/MarkedCycleDensityObstruction.md).
The input in (3) is a local density inequality, with an explicit loss
depending on the bridges of the cycle. The final alternative uses
EvanDashRust's weighted high-girth method, including its exact closure,
as described above. I checked its applicability to the pruned core.
I have not independently audited the whole routing argument.

For the comparison I searched the permanent branches, the current
issue and worker drafts, EvanDashRust's archive, GitHub issues and the
web, including arXiv and journal results for uniform even subgraph,
loop O(1), marked edge, same cycle, binary flow, root probability,
connectivity and Harnack bounds. A fresh GitHub code request returned
a rate limit. Inaccessible and unindexed work may overlap.

[Finite verifier](verify_eg16_flow_coverage.py) with Python 3.12,
NetworkX 3.7 and nauty-geng 2.8.8, run in a scratch directory with the
script available there, or supply its path.

```sh
python3 verify_eg16_flow_coverage.py
for n in 4 6 8 10 12 14
do
    nauty-geng -cq -d3 -D3 "$n" > "c$n.g6"
done
python3 verify_eg16_flow_coverage.py c4.g6 c6.g6 c8.g6 c10.g6 c12.g6 c14.g6
```

The first run passed 81 starting edges and 1,683 ordered pairs on
five examples. The second passed 11,892 starting edges and 242,892
ordered pairs in the 587 biconnected examples. These batches overlap.
The program enumerates the whole binary space by Gray code, checks the
component probabilities, both signs in (1) and both bounds in (2).
It does not test an asymptotic statement, settle the case of many
large bridges or prove a dyadic anywhere in the general problem.
