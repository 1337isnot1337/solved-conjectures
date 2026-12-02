# Physical leaf covers are excluded at the global allocation minimum

In the assumed minimum counterexample, the physical saturated graph on
the pole-free flexible leaves has no perfect matching. Its maximum
matching leaves an even number of vertices unmatched, at least two.
The proof uses the exact pole normalization and known five-flow
theorems for graphs with small oddness or two nearly disjoint perfect
matchings.

This rules out the full-cover premise at the global minimum. The
[incomplete-cover routing bounds](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#4-a-physical-leaf-cover-leaves-at-most-two-open-chains)
remain relevant, with their explicit unmatched-leaf parameter.
No upper bound for that parameter, improving exchange or finite core
is proved here.

## 1. The exact minimum and the signed path counts

Use the [full allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
and its [pole normalization](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit).
The original graph $`G`$ is the simple cubic minimum nonflow graph,
in particular bridgeless and cyclically six-edge-connected.
The selected set $`A`$ is a bisection. Write $`S`$ for the selected
colour and $`U`$ for the unselected colour in the path counts below.
Let $`f_p,f_q\in\{0,1\}`$ be the flexible degrees at the positive
and negative correction poles.

Every pole-free flexible component is a path. At a selected internal
vertex the two flexible allocations are $`1,1`$; at an unselected
internal vertex they are $`2,2`$. Adjacent internal vertices therefore
have opposite colours. Except for a whole two-vertex path, each leaf
has the same colour as its neighbour: a selected leaf has flexible
allocation two, and an unselected leaf has allocation one.

Consequently every even-order pole-free path has equal numbers of
selected and unselected vertices, including the two-vertex case.
An odd-order path has at least three vertices. Its selected-minus-
unselected vertex count is three if both leaves are selected, and
minus three if both are unselected. Its leaf-count difference is
respectively two or minus two.

Let $`o_S,o_U`$ count these two odd-path types, and let $`Z_S,Z_U`$
be the two colour classes of the pole-free flexible leaves. PT2 gives
the positive-pole component colour difference $`1-3f_p`$: it is a
selected isolated vertex or an unselected two-vertex edge. The
negative-pole component contributes $`-1+3f_q`$. Summing over the
bisection gives exactly

```math
 o_S-o_U=f_p-f_q,\qquad
 |Z_S|-|Z_U|=2(f_p-f_q).
 \tag{PB1}
```

The [physical leaf graph](LEAF-MATCHING-BARRIERS.md#1-the-projection-retains-distinct-edge-objects)
$`(Z,E_{\rm leaf})`$ has the pole-free leaves as vertices and the
physical saturated edges with both ends in $`Z`$ as edges. These
edges are bichromatic. Thus a physical full cover requires
$`f_p=f_q`$. This is only a necessary condition.

## 2. The exact matching deficiency

The physical leaf graph is bipartite with maximum degree two, so its
components are even cycles and paths; an isolated vertex counts as a
one-vertex path. Even-order paths and even cycles have perfect
matchings. An odd-order path has maximum matching deficiency one,
with its unmatched vertex in the surplus colour.

Let $`j_S,j_U`$ count the odd-order components with selected and
unselected surplus, respectively. The minimum number $`u_{\min}`$
of unmatched vertices in a physical matching satisfies

```math
 u_{\min}=j_S+j_U,\qquad
 j_S-j_U=2(f_p-f_q).
 \tag{PB2}
```

In particular $`u_{\min}`$ is even and is at least two when the
pole types differ. If the pole types agree, all matching debt comes
in balanced pairs of opposite-surplus odd paths. Their number is
not bounded. Choosing another maximum matching in this same leaf
graph cannot join different components.

## 3. A full physical cover makes all nonpole cycles even

Suppose a physical matching $`N\subseteq E_{\rm leaf}`$ covers
all of $`Z`$. Every component of $`B=F\cup N`$ outside the two
pole components is then a cycle.

For any such cycle $`Q`$, its $`N`$ edges pair selected leaves
with unselected leaves. The sum of the leaf-count differences over
the constituent flexible paths is therefore zero. The path counts
in Section 1 show that its vertex-count difference is also zero:
odd paths contribute three or minus three, and even paths zero.
Thus

```math
 |V(Q)\cap A|=|V(Q)\setminus A|,
 \qquad |V(Q)|\text{ is even}.
 \tag{PB3}
```

The following two arguments exclude the two remaining pole choices.
They do not require a directed route completion or graphic closure.

## 4. Isolated poles reduce to oddness at most two

Suppose $`f_p=f_q=0`$. Replace each isolated cubic pole by a
triangle, distributing its three old incidences one per new vertex.
The resulting graph $`G^\triangle`$ is cubic and loopless. It is
bridgeless: every new internal edge lies on its triangle, and every
old edge lies on the lift of an old cycle of $`G`$.

The even cycles from PB3, together with the two new triangles, form
a spanning two-factor of $`G^\triangle`$ with precisely two odd
circuits. Hence its oddness is at most two.

[Steffen, arXiv:math/0607077v2, Theorem 2, printed page 2](https://arxiv.org/pdf/math/0607077v2)
states that a bridgeless cubic graph has a nowhere-zero five-flow
when

```math
 m_G^*\ge\frac52\omega(G)-3.
```

Here $`m_G^*`$ is the maximum, over minimum two-factors, of the
minimum cut size separating two odd circuits of that factor; the
source sets it to infinity when $`\omega=0`$. Bridgelessness gives
$`m_G^*\ge2`$, so the theorem applies when $`\omega\le2`$.
Therefore $`G^\triangle`$ has a nowhere-zero five-flow.
Contracting the two triangles preserves conservation and nonzero
values on every original edge, giving a five-flow on $`G`$,
a contradiction.

The stated v2 theorem and its page-5 proof opening were actually
read. The proof opening attributes its oddness-zero/two base case
to Jaeger (1988); that older book chapter was not independently
opened here. The v2 threshold above differs from the weaker v1
abstract, so the version is retained explicitly.

## 5. Reversed poles give two original perfect matchings

Suppose $`f_p=f_q=1`$. The two exceptional flexible components
are vertex-disjoint original edges $`e_p,e_q`$, one unselected
and one selected. All other vertices are covered by the even cycles
from PB3.

Choose the two alternating matchings of each even cycle. Put the
first matching of every cycle in $`M_1`$, the second in $`M_2`$,
and add both $`e_p,e_q`$ to each matching. These are perfect
matchings of the **original graph** $`G`$, and

```math
 M_1\cap M_2=\{e_p,e_q\},\qquad \mu_2(G)\le2,
```

where $`\mu_2`$ is the minimum intersection size of two perfect
matchings. [Steffen, arXiv:1306.5645v1, Theorem 1.2, printed page 2](https://arxiv.org/pdf/1306.5645v1)
gives a nowhere-zero five-flow for every cyclically six-edge-connected
cubic graph with $`\mu_2\le2`$. Its hypotheses apply directly
to $`G`$, giving the contradiction.

The adjacent Proposition 2.1 provides an alternative check:
$`\omega(G)\le2\mu_2(G)\le4`$. Indeed, every odd circuit of the
two-factor complementary to $`M_1`$ has an edge of
$`M_1\cap M_2`$ crossing its boundary, and each common edge
can meet at most two such circuits. The original graph then also
satisfies [Mazzuoccolo--Steffen, arXiv:1412.5398v1, Theorem 1.2](https://arxiv.org/pdf/1412.5398v1).
No conversion from weak oddness, or transfer of cyclic connectivity
to an expanded graph, is used in this case.

## 6. Consequence and the remaining matching problem

PB1 excludes mixed pole choices, and Sections 4–5 exclude both equal
choices under a full cover. Therefore

```math
 (Z,E_{\rm leaf})\text{ has no perfect matching},
 \qquad u_{\min}\ge2.
 \tag{PB4}
```

This holds for every witness at the full GI12 minimum with PT
normalization. The physical full-cover hypotheses of FR1 and PT6
are therefore impossible in the assumed minimum counterexample.
Those statements remain valid conditional routing theorems; their
incomplete-cover versions, retaining $`u`$, are the relevant ones
in this class.

For equal pole choices PB2 now requires at least one odd-order
physical leaf path of each surplus colour. It does not bound the
number of those components or their lengths. A tertiary objective
minimizing $`u_{\min}`$ can be used only after proving that an
exchange preserves both prior GI12 objectives. No such improving
exchange, upper deficiency bound or finite-core conclusion follows
from the present argument.

The [near-cover matching response](NEAR-COVER-MATCHING-RESPONSE.md)
retains the exact two-matching deficiencies for arbitrary physical
matchings. With reversed poles and exactly two unmatched leaves,
it gives oddness six, six separated marked circuits for every
even-component alternation, and a cyclic cut of size six to eleven.
It does not supply the missing upper deficiency bound.

The [allocation-exchange continuation](LEAF-DEFICIENCY-EXCHANGES.md)
gives an exact leaf replacement under a two-edge pole transport and
allows every perfect matching among balanced two-vertex flexible
components. Both preserve the two GI12 objectives. The latter move
reduces deficiency optimization to a joint pair of disjoint matchings,
with the external saturated incidences retained. Neither move is
proved to force an improvement or bound the unmatched count.

## Written-proof review

The coordinating and independent three-flow researchers read the
complete actual PB1–PB4 proof, reopened PT1–PT2 and the physical-cover
definition, and read the primary theorem statements and hypotheses
linked above. Both mathematical and source reviews passed. They checked
the exact signed counts, original-graph perfect matchings and the
bridgeless triangle expansion separately.

Both reviewers then read and passed the complete saved proof and all
three navigation diffs at the recorded physical hashes. Local proof
targets and scoped Markdown checks passed. The final change records
only those completed reviews. No numerical test or formal verification
is claimed.
