# Chvátal’s toughness conjecture: path-cover charge of separated shores

**Status:** structural constraints on an order-minimal counterexample,
together with an obstruction to forcing the earlier sparse-core pockets
by toughness alone. Not a resolution, priority claim, or independent review.

For a nonempty graph H let π(H) be its minimum number of disjoint
spanning-cover paths (singletons allowed), and write
δ_t(H)=max_U (t·ω(H−U)−|U|), allowing U empty and allowing component
count one. This is a scaled version of the scattering-number
calculation; see [Chvátal's discussion of Jung's scattering number](https://kam.mff.cuni.cz/~chvatal/2024/wild%20graphs.pdf).
Allowing component count one ensures every maximum has at least one
survivor (at U=∅ the value is at least t; when H−U is empty the value
is nonpositive). For t≥1 this convention also ensures δ_t(H)≥1.

## Reduction from any separated shore

Fix t≥1 and suppose G is an order-minimal non-Hamiltonian t-tough
graph. Let A be nonempty, let B=N_G(A), and suppose R=V(G)−(A∪B)
is nonempty. Then
```math
\pi(G[A])\le \lceil\delta_t(G[A])\rceil
     \le |B|-\lfloor t\rfloor .
```
To see the second bound, choose U⊆A maximizing the expression and
delete B∪U. Its remaining graph has at least ω(G[A]−U)+1
components, the extra one coming from R. Therefore
δ_t(G[A])≤|B|−t. Now let s=ceil(δ_t(G[A])) and take the complete
join of G[A] with a new clique of s vertices. It is t-tough:
a disconnecting cut must delete the entire universal clique, after
which the definition of δ_t pays for the components in the shore.
It has fewer vertices than G since s≤|B|−1. If π(G[A])>s, it is
non-Hamiltonian, because deleting its clique from a Hamilton
cycle would leave at most s paths covering the shore. This would
contradict order minimality. If the new graph has fewer than
three vertices, the alleged inequality π(G[A])>s is already
impossible, since s≥1. No assumptions on edges at the physical
boundary were made.

For **integer t**, this gives a joint Hall-type charge. If S is any
separator with components A_1,...,A_q on deletion, q≥2, put
B_i=N_G(A_i)⊆S and p_i=π(G[A_i]). For any nonempty set J of
component indices, delete only the union of B_i over J and the
separate maximizers U_i in those components. The selected
components leave sum_i ω(G[A_i]−U_i) parts, and each unselected
component contributes at least one further part (it may join a
different unselected component through S, so for the local bound
use **one** extra part if J is proper). Consequently
```math
\sum_{i\in J}p_i\le \sum_{i\in J}\delta_t(G[A_i])
 \le \left|\bigcup_{i\in J}B_i\right|
      -t\,\mathbf{1}_{J\ne[q]}.
```
For J=[q] there are at least q remaining parts and no additional
one is needed. A second, global form comes from deleting all of S
instead, for which the unselected components really remain
mutually separate:
```math
\sum_{i\in J}p_i\le |S|-t(q-|J|).
```
In particular, every separator has an aggregate cover with at
most |S| paths, and the path units can get distinct single
representatives from their actual component-boundary sets by
Hall. This does not assign two actual path endpoints, and does
not claim that the representatives can be linked into a cycle.

## Complete joins and integer versus rational toughness

For finite nonempty F,H with total order at least three,
F∨H is Hamiltonian exactly when π(F)≤|H| and π(H)≤|F|.
Necessity follows by deleting either factor from a spanning cycle.
For sufficiency split minimum covers into equal numbers of
paths, possible precisely because the integer intervals
[π(F),|F|] and [π(H),|H|] intersect. Arrange the two covers
alternately around one cycle, using the join edges. The sole
total-order-two degeneracy was excluded.

In particular take a universal separating clique S of order s
and q≥2 components H_i outside S. Such a graph is t-tough
exactly when s≥sum_i δ_i, where δ_i=δ_t(H_i). Any separating
cut deletes S, and the maxima for all components can be
attained simultaneously leaving at least q components.
Conversely that inequality pays every possible cut.
It is non-Hamiltonian exactly when s<sum_i π(H_i).

It follows that **no order-minimal counterexample at integer t≥1
has a universal separating clique**. More generally for reduced
rational t=a/b≥1, such a clique in an order-minimal example has
q≤b. Let d_i=π(H_i)−δ_i. Non-Hamiltonicity gives sum d_i≥1.
If a nonempty proper subfamily has sum d_i≥1, joining that
subfamily to a clique of ceil(sum δ_i) vertices gives a smaller
t-tough non-Hamiltonian graph. It has fewer original shore
vertices and does not have a bigger clique: all other δ_i
are positive. Thus for a minimal graph each d_i>0 (discard a
nonpositive component), each d_i<1 (keep just that component
otherwise), and deleting any d_i makes the sum <1.
This is impossible for integer t. For rational t the positive
d_i are each at least 1/b, so q≥b+1 is impossible. If q=b≥2,
each d_i must equal 1/b (a larger one and any other b−2 terms
already reach one). Minimality also gives s=ceil(sum δ_i)
by shrinking the clique directly and sum π(H_i)=s+1 by the same
proper-subfamily inequality.

Finally, choose an edge-maximal graph among order-minimal
counterexamples (legal because adding edges cannot decrease
toughness). At integer t it has no complete-join decomposition
with a disconnected factor F. If π(H)>|F|, adding a missing
edge within disconnected F preserves the obstruction. Otherwise
π(F)>|H|, and the same argument forces H to be a clique.
That is the excluded universal clique separator. This uses
edge maximality only to justify the complete factor; the
universal-clique conclusion itself did not need it.

## Two additional minimality checks

If T is a class of at least two true twins (adjacent vertices with equal
closed neighborhoods), deleting one twin v from an order-minimal
counterexample cannot leave a t-tough graph. Otherwise a Hamilton cycle
of G−v could insert v on an edge incident with any surviving twin u,
since v sees both u and its neighbor on that cycle. A cut U witnessing
the failure of t-toughness in G−v must delete all remaining twins: if
u survived, restoring v would not join two different components
(all surviving neighbors of v already reach u), contrary to the
toughness of G. Hence W=U∪{v} contains T and satisfies
t·ω(G−W)≤|W|<t·ω(G−W)+1. At integer t this is an exact tight cut.

If G is also edge-maximal subject to non-Hamiltonicity and M is any
proper module (every outside vertex sees all or none of M), then
every missing edge within M must lower its minimum path-cover number
when added. Otherwise a Hamilton cycle after adding that edge has
some number r of maximal runs in M; an old path cover can be split
to exactly r because its minimum is unchanged. Reconnect those paths
at the same run positions, which is legal by the complete-or-empty
module interfaces, giving a Hamilton cycle before adding the edge.
In particular every traceable module of such a minimal
edge-maximal counterexample is a clique. These checks do not
assume any forbidden subgraph condition.

## Why toughness alone does not force an expander pocket

For arbitrarily large integer k, a sufficiently long cycle power
C_n^k is Hamiltonian, k-tough, and has **no** nonempty core A with
the earlier protected expansion and relative joinedness hypotheses
(d≥2 and |A|≥100(d+1)m). Vertices have their usual cyclic order
and are adjacent at cyclic distance at most k. If deleting U
leaves at least two components, then consecutive surviving
vertices within distance k are adjacent. Thus there must be
at least ω(C_n^k−U) gaps of at least k deleted vertices around
the cycle (the number of components is at most the number of
such gaps). Hence |U|≥k·ω. Two separated gaps of k deletions
give equality, so the toughness is exactly k.

If |A|≤8k+3 and n>(2k+1)(8k+3), some gap immediately preceding
an A-vertex v has at least 2k absent vertices. The vertex b at
distance k before v then has exactly one A-neighbor, v. Since
b is an actual boundary vertex, the small-set expansion
requirement fails on {b}. If |A|≥8k+4, divide the circular order
into consecutive arcs holding floor(|A|/2) and ceil(|A|/2) of the
A-vertices respectively. From the first arc discard the k original
cycle vertices nearest each end. The remaining A-vertices in that
arc and those in the second arc are anticomplete, each having at
least floor(|A|/4) vertices. Both are inside the core A, so they
violate relative m-joinedness. Thus simply raising toughness
cannot force such a pocket in all graphs. A structural argument
must use more (e.g. non-Hamiltonian minimality) or allow another
kind of region.

These deductions use elementary joins, cuts and Hall, not a new
toughness threshold. The known failure of independently gluing robust
torso cycles is documented in [the clique-separator checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/e2c063e60021ae366e7e454f147b1ae958c31e8b/research/chvatal-toughness/CLIQUE-SEPARATOR-OBSTRUCTION.md).
