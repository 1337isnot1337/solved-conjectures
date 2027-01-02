# Saturated cycles exclude the clean internal case

Assume **both correction poles are reversed** at the full joint minimum
GI12. Then some ordinary flexible-internal vertex has a saturated
neighbor outside the internal set. Equivalently, the case $`X=Y`$
from the internal-rematching analysis is impossible.

The proof flips all saturated cycle components and then normalizes the
resulting flexible cycles. It preserves the entire negative family and
strictly reduces the number of flexible edges. It uses only the first
two objectives; later matching and pole objectives need not survive the
strict improvement. This is an actual structural exclusion, with no
upper bound on the remaining incidence debt or graph order.

Use the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
[PT2 profiles](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit),
and the [internal-rematching notation](INTERNAL-REMATCHING-FLOW-RETURN.md#2-the-fixed-physical-matching-domain).
The original cubic graph and the correction signs remain fixed.

## 1. The clean saturated decomposition

Write $`S=A`$, $`U=V(G)\setminus A`$ and $`F`$ for the flexible
graph. Let $`Y`$ be the ordinary flexible-internal vertices and
$`Z`$ the ordinary pole-free flexible leaves. Let $`P_0`$ consist
of all four vertices in the two separate pole components.

At reversed $`p\in U`$ the profile is $`(3,3,2)`$; at reversed
$`q\in S`$ it is $`(1,0,0)`$. Their ordinary partners are
respectively unselected with profile $`(1,3,3)`$ and selected with
profile $`(2,0,0)`$. Every ordinary internal vertex has profile
$`(1,1,0)`$ or $`(2,2,3)`$.

Every saturated edge is therefore bichromatic, with allocation zero at
its selected endpoint and three at its unselected endpoint. The saturated
graph has degree one at $`Y`$ and degree two at $`Z\cup P_0`$.
Let $`M_0`$ be its physical edges with both endpoints in $`Y`$,
and let $`X=V(M_0)`$.

Suppose $`X=Y`$. The saturated graph is exactly the disjoint union of
the matching $`M_0`$ on $`Y`$ and a physical 2-regular graph on
$`Z\cup P_0`$. Call its cycle components $`C_1,\ldots,C_r`$.
The original graph is simple, so these are genuine physical cycles;
no two-arc backtrack is used.

Every flexible degree is one or two, and both reversed poles have
degree one. With $`n=|V(G)|`$,

```math
                    |F|=\frac{n+|Y|}{2}.\tag{CE1}
```

## 2. Flip every saturated cycle simultaneously

At the first objective minimum, [GI8](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges)
says that every edge crossing some negative shore is a bridge in the
entire saturated graph. No edge of a $`C_i`$ crosses any negative shore.

Apply the saved GI7 operation simultaneously to all $`C_i`$, with an
arbitrary traversal orientation on each. Its exact edge update is

```math
 \text{old tail }0\longmapsto\text{new tail }3,
 \qquad
 \text{old tail }3\longmapsto\text{new tail }1.
```

The complementary heads become zero and two, respectively. Old selected
and unselected vertices alternate around each cycle. A selected vertex
gains five in its total, and an unselected vertex loses five. Thus every
vertex of $`Z\cup P_0`$ changes colour, while $`Y`$ keeps its
colour and the corrections $`+\mathbf1_p-\mathbf1_q`$ remain fixed.
Each physical cycle is balanced, so the new set $`A'`$ is a bisection.

The edges with old tail allocation three form a perfect matching of
each cycle and become flexible. All other cycle edges remain saturated.
Write $`N_C`$ for the union of these new flexible matchings. No old
flexible edge changes. Therefore

```math
                         F_1=F\cup N_C
```

has degree two at every vertex: each old leaf gains one flexible
incidence, and an old internal vertex gains none. Hence $`F_1`$ is
a spanning physical 2-factor. This comes before any optimization
comparison; the first operation may increase $`|F|`$.

GI7 and the absence of negative cuts on the chosen cycles give the exact
equality

```math
                    \mathcal B(A')=\mathcal B(A).\tag{CE2}
```

This is one actual simultaneous allocation update on disjoint physical
cycles. It does not combine independently chosen boundary states.

## 3. Separate and normalize the two pole cycles

After the first update, $`p`$ is selected with total three and $`q`$
is unselected with total six. Their unchanged old flexible incidences
are two at $`p`$ and one at $`q`$; their new flexible incidences
are one at $`p`$ and two at $`q`$. Both therefore have flexible
allocation multiset $`\{1,2\}`$, with their third incidences saturated.
Every ordinary vertex has flexible allocations $`(1,1)`$ if selected
and $`(2,2)`$ if unselected.

The negative family is nonempty in the counterexample. Choose one retained
negative shore $`T`$. By [GI6](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges),
it contains $`p`$, omits $`q`$ and is closed under all positive
allocation arcs. A flexible edge has positive allocation at both ends,
so it cannot cross $`T`$. Thus $`p,q`$ lie on **distinct** cycles
of $`F_1`$. No flexible cycle contains two exceptional poles.

On each pole-free cycle, perform an ordinary integral circulation in
either traversal direction: subtract one at every tail and add one at
every head. On the cycle containing $`p`$, choose the direction in
which its outgoing incidence has allocation one. Do the same independently
for $`q`$. These cycles are physical and disjoint, so all updates can
be simultaneous.

All current flexible allocations are one or two, making every update
feasible. Every vertex total, $`A'`$ and both correction signs remain
unchanged. At an ordinary selected vertex the outgoing allocation one
becomes zero and the incoming one becomes two. At an ordinary unselected
vertex the outgoing two becomes one and the incoming two becomes three.
Each ordinary vertex therefore retains exactly one flexible incidence.

At either exceptional pole, the outgoing one becomes zero and the
incoming two becomes three. Both flexible incidences disappear. The pole
cycles can be oriented independently because CE2 and GI6 separate them;
no assertion about simultaneously choosing directions at two poles on
a single cycle is needed.

The final flexible graph is an actual matching covering every vertex
except $`p,q`$. Consequently

```math
                       |F_2|=\frac{n-2}{2}.\tag{CE3}
```

This second stage keeps $`A'`$ fixed, so CE2 remains true literally.
The standard pole totals three and six are permitted by the full GI12
domain. No requirement that both final poles remain reversed is imposed.

## 4. The contradiction and remaining incidence debt

Both stages produce valid allocations with the same fixed correction
signs. The final negative family still has the original minimum size,
whereas CE1 and CE3 give

```math
               |F_2|-|F|=-\frac{|Y|+2}{2}<0.
```

This contradicts the second objective in GI12. Hence

```math
                               X\ne Y.\tag{CE4}
```

The earlier [clean-case count and Hall obstruction](INTERNAL-REMATCHING-FLOW-RETURN.md#7-the-clean-case-has-exactly-four-unmatched-leaves)
remain valid conditional implications. CE4 excludes their $`X=Y`$
hypothesis in the assumed source, independently of the Hall test.

The saturated graph has degree one at $`Y`$ and degree two elsewhere.
Each nontrivial saturated path has two endpoints in $`Y\setminus X`$;
the one-edge paths are precisely $`M_0`$. Thus $`|Y\setminus X|`$
is even, and CE4 implies $`|Y\setminus X|\ge2`$. This supplies a
physical nontrivial saturated path, with no upper bound on the number or
lengths of those paths. No fifth-objective improvement, finite core or
resolution of the five-flow conjecture is inferred.

## Written-proof review

The coordinating and independent three-flow reviewers read the complete
actual CE1–CE4 proof and reopened GI6–GI12, the pole profiles and the
internal-rematching inputs. Both passed the simultaneous cycle updates,
whole-family equality, separation of pole cycles, standard-pole
normalization and strict second-objective comparison. The coordinating
reviewer then completed the final actual saved-file and navigation review
and passed the package. No numerical test or formal verification is claimed.
