# Chvátal’s toughness conjecture: alternating forests with crossing port sets

**Status:** a constructive cycle-lifting criterion for a split projection
with crossing neighborhoods, and a necessary crossing-load obstruction
in a smallest integer-tough counterexample under complete interfaces.
Not an unrestricted resolution, independent review, or priority claim.

## A directed crossing-load criterion

Let Q be split, with clique S and independent set I, order at least
three, and |S|≥|I|. Write B_u=N_Q(u)⊆S. For B⊆S write
P(B)=|{u∈I:B_u⊆B}| and σ(B)=|B|−P(B).
Suppose none of the B_u is empty. Give I any ordering. For each u
whose B_u is proper in S, count the earlier vertices v for which
B_v meets B_u but is not contained in B_u. If that count is at most
σ(B_u)−1 for every such u, Q has a Hamilton cycle.

Start with one singleton path per separator vertex. Treat both ends of
a singleton as two free incidences at that vertex; otherwise each path
has two distinct free endpoint vertices. At step u, choose two different
path components with free ends in B_u, and join those ends through u.
No cycle is created at an ordinary step, and the result remains a
spanning alternating forest on S and the independent vertices already
processed. Each inserted vertex consumes exactly two former free
separator incidences, both at its neighbors.

If B=B_u is proper, at most P(B)−1 previously inserted vertices
have neighborhood contained in B, and at most the stated crossing
count can consume incidences in B without being contained there.
Thus at most 2(P(B)−1+σ(B)−1)=2|B|−4 incidences of B have been
consumed. At least four are free; every component supplies at most
two, so the ordinary step exists. If B=S, all components are
available. Their number just before u is |S| minus the number of
already inserted vertices, so the only one-component case has
|S|=|I| and u is the last vertex. In that case attach u to both
ends of the existing spanning path to close a single cycle. Its
ends are distinct, since |S|=|I| and total order at least three.
When no such final closure was needed, the remaining components
are paths with ends in S; join them cyclically by clique edges.
A lone nontrivial path can be closed at its distinct ends; the
case without independent vertices is simply a complete graph.

The ordering test can be made constructive in polynomial time.
Make a directed dependency arc v→u when B_u is proper,
B_v∩B_u≠∅ and B_v⊄B_u. Give u threshold σ(B_u)−1 if B_u
is proper, and no restriction otherwise. Repeatedly find a vertex
whose in-degree in the currently retained set is at most its
threshold, and put it last among those retained. If the procedure
gets stuck, the retained set is a witness: each of its vertices
has in-degree at least σ(B_u) from within it, and none can be last
in a permissible order. Conversely every permitted order has
a valid last vertex in each restriction, so arbitrary valid
reverse-peeling choices cannot destroy existence of such an order.

When the order respects strict inclusion of neighborhoods, only
genuinely crossing neighborhoods (intersecting but incomparable)
can contribute to the bound; equal and disjoint pairs do not. The
criterion strictly contains the laminar rule and counts multiplicity
of demands rather than only distinct neighborhood sets.

## When a few exceptional neighborhoods cross

Suppose every proper B_u has σ(B_u)≥h for an integer h≥1.
If at most h−1 independent vertices can be discarded to make the
remaining neighborhoods laminar, then Q is Hamiltonian. Process
the exceptional vertices first, and the rest in inclusion order
(small sets first). Every proper B sees at most h−1 exceptional
earlier neighborhoods not contained in it, and none among earlier
nonexceptional neighborhoods for a nonexceptional vertex.
An exceptional vertex has fewer than h earlier vertices total.
Thus the criterion applies, including possible full-clique
neighborhoods. The statement concerns number of path demands, not
merely number of exceptional component labels.

## Consequence for separated shores

In the [split projection](SPLIT-PORT-DEMAND.md) of a smallest integer
t-tough counterexample with complete component interfaces to a clique
separator S, clone demands p_i satisfy p_i≤δ_t(H_i). For a proper
neighborhood B in the projection, remove B from the original
separator, plus the interior maximizing cuts of every component
whose boundary is contained in B. Those shores are cut off, and
the nonempty S−B is an additional component. Thus |B|≥
sum of their δ_t charges plus t, so σ(B)≥t. Also |S|≥|I|
from the all-component charge. If the directed test passes, the
constructed projected Hamilton cycle lifts through fixed shore paths,
contradiction. Therefore some nonempty family of path demands has
every member's directed in-load at least its surplus (in particular
at least t). In any order respecting inclusion, a failing
minimal-counterexample projection must encounter at least t earlier
genuine crossing demands at some proper boundary. It cannot be made
laminar by removing fewer than t path demands.

This gives a local crossing obstruction, not a proof that arbitrary
tough graphs have a clique separator or complete physical interfaces.
A dense crossing-load witness could still admit a Hamilton cycle;
the test is sufficient only. The argument uses actual alternating
paths, not just the two-slot allocation.

## Closing the forest without a clique separator

The same construction before the final closure never uses a
separator–separator edge. It applies to disjoint exterior paths,
not just single vertices: an exterior path can be inserted between
two free separator ends whenever both ends of that path see its
prescribed set B. All counts and the directed ordering test are
unchanged. If there are p such exterior paths and s>p separator
vertices, the ordinary steps give exactly s−p path components
whose ends are in the separator. With s=p the last insertion closes one
cycle without a separator–separator edge.

Two closures with missing separator edges now follow.

* **Dense separator.** If each separator vertex misses at most d
  others in the separator, and k=s−p≥2d+2, orient each resulting
  path arbitrarily, treating a singleton as both its own ends.
  Make a digraph on the k components with arc i→j for i≠j when
  the actual exit of i sees the actual entrance of j. The entrance
  vertices are distinct, as are the exits, so indegree and outdegree
  are each at least k−1−d≥k/2. This ensures strong connectivity:
  otherwise disjoint source and sink strongly connected components
  would each have more than k/2 vertices. The
  [Ghouila-Houri directed degree theorem, as stated by Kühn and Osthus](https://web.mat.bham.ac.uk/D.Kuehn/cyclesurvey3.pdf)
  gives a directed Hamilton cycle. Its arcs are actual separator
  edges; expanding the components gives the desired cycle. For
  k=2 a directed two-cycle also lifts to a simple graph cycle,
  unless both components are singletons and the total order is two,
  which is excluded.
* **Separate expanding reservoir.** Suppose instead that the set S
  used in the alternating forest is a protected boundary of an
  otherwise unused core A satisfying the local hypotheses of
  [flexible excursion routing](FLEXIBLE-EXCURSION-ROUTING.md),
  and 1≤s−p≤|A|/16. Use the forest components as the complete
  exterior excursions, with singleton forest vertices allowed.
  They have distinct active ports (within each nonsingleton
  path the two ends are different, and different paths are
  disjoint). The flexible routing lemma spans A and closes the
  forest in some cyclic order. It never needs edges between
  members of S. If there is only one component, it is a
  nontrivial path when at least one exterior path was inserted;
  this supplies the required two distinct active vertices.

For an application of the second item, take a separator in a
minimal integer-tough graph, let S be the union of the actual
component boundaries, and regard the rest of the original
separator as the potential reservoir. The separated-shore charges
give s≥p and the proper-set surplus, independently of whether S
is a clique. The extra hypotheses to verify are the crossing
order and the reservoir's actual protected expansion, not
a clique condition. This routing budget is the **surplus**
s−p rather than the boundary order. It can remain small even
when the boundary is large and has large independence number.

## A physical flow refinement of the crossing-load test

For the current proper boundary B, build a bipartite network from
the earlier crossing demands W to the actual vertices of B.
Each earlier demand v has supply capacity two; an edge to a
vertex of B∩B_v has capacity one; each vertex in B has capacity
two. Write f_B(W) for the maximum flow. The coarse bound in the
first criterion may be replaced by
```math
f_B(W)\le 2\sigma(B)-1.
```
Indeed the actual incidences consumed in B by those earlier
demands form a feasible flow: their two endpoints are distinct
and no vertex has more than two used incidences. Contained
earlier demands consume at most 2(P(B)−1). Thus at least three
incidences remain free, still touching at least two different
current path components. The rest of the proof is unchanged.
This can beat counting two for every crossing: many demands
may share the same touched vertices or intersect B in just one.

The reverse-peeling algorithm remains exact for this sufficient
test, using a local max-flow per candidate, since f_B(W) cannot
increase when W is restricted. In a failing smallest integer
tough example with complete interfaces, some retained set
therefore has flow at least 2σ(B)≥2t for every member. This means
at least t earlier-type demands and at least t actual touched
ports per surviving boundary, not merely many intersecting sets.
This negative certificate diagnoses failure of the greedy
construction, not non-Hamiltonicity for general input.
