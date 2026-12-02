# Common bipartite closures have a uniform maximum-cut sector gap

**Reviewed partial research, December 1, 2026.**
The [common pairing theorem](SHORT-RECONNECTIONS-AND-BOUNDARY-CORRELATION.md#5-a-common-pairing-on-every-even-cut)
has a bipartite completion on every maximum cut. For an even cut
use the same physical port pairing on both shores; for an odd cut
use a common triple cap and pair all remaining ports. Both closures
are bipartite cubic. Nevertheless their perfect-matching flow sectors are
uniformly separated in the original wiring. The separation survives
every change of perfect matching, including all Kempe changes that
remain in these sectors. It is not a bound for their full five-flow
responses and does not prove an upper bound on the original order.

## 1. Many simultaneous bipartite completions

Let $`G`$ be a finite loopless cubic graph, and let $`U,W`$ be
complementary nonempty shores with an even cut of size $`p=2m`$.
Suppose each induced shore is a matching together with isolated
vertices. All port labels remain the labels of the original physical
cut edges. Repeated endpoints are allowed.

Write $`a_U=|E(G[U])|`$ and let $`z_U`$ be its number of isolated
vertices. Cubic degree counting gives
```math
 p=3|U|-2a_U,
 \qquad |U|=2a_U+z_U.
```
Hence $`|U|`$ and $`z_U`$ are even, and similarly for $`W`$.
Give the two ends of each internal matching edge opposite signs.
Give half the isolated vertices each sign. Denote the resulting
signs by $`\varepsilon_u`$ on $`U`$ and $`\eta_w`$ on $`W`$.
The signed sum of physical ports on each shore is zero: an
internal matching edge has two ports at each endpoint, while an
isolated vertex has three. This proves the two equalities
```math
 \sum_{i=1}^{p}\varepsilon_i=0,
 \qquad \sum_{i=1}^{p}\eta_i=0,                                  \tag{BP1}
```
where $`\varepsilon_i,\eta_i`$ are the signs at the two original
ends of port $`i`$.

Let $`n_{ab}`$ count the labels with joint sign $`(a,b)`$.
The two equations BP1 imply
```math
 n_{++}=n_{--}=s,\qquad n_{+-}=n_{-+}=t,
 \qquad s+t=m.                                                   \tag{BP2}
```
Pair the $`++`$ labels bijectively with the $`--`$ labels and the
$`+-`$ labels bijectively with the $`-+`$ labels. This gives
exactly $`s!t!`$ distinct perfect matchings of the physical labels.
Use any one of these same matchings $`M`$ to close both shores.
Every new edge joins opposite signs on each shore, as does every
old internal matching edge. Thus both closures are bipartite and
cubic; no new loop can occur. They need not be connected. **BP3**

Every component is bridgeless. If a shore of one component had
exactly one crossing edge, the signed degree sum would give
$`3(|A\cap V_+|-|A\cap V_-|)=1`$ or $`-1`$, impossible.
Each component has a perfect matching: for any subset of one
bipartition class its three incidences force its neighbor set to
be at least as large, so Hall's condition holds. Removing that
matching leaves even cycles, whose edges can be alternated in two
colors. In particular both closures are three-edge-colorable.
This argument does not use minimality or the five-flow conjecture.

There are at least
```math
       \lfloor m/2\rfloor!\,\lceil m/2\rceil!                    \tag{BP4}
```
common bipartite pairings for these signs, since $`s!t!`$ is
minimized when $`s,t`$ are as equal as possible. This lower bound
counts labeled pairings; distinct pairings may give isomorphic
closures.

## 2. The complete perfect-matching sectors

Orient each closure from its positive part to its negative part.
For every perfect matching $`F_U`$ in the first closure assign
canonical current $`3`$ to its edges and $`1`$ to all other edges.
This is a nowhere-zero $`\mathbb F_5`$-flow: the three canonical
values at each vertex are $`(1,1,3)`$ and sum to zero. Do the
same with any perfect matching $`F_W`$ in the second closure.
Include all nonzero global scalar multiples. Call precisely these
flows the perfect-matching sectors for the chosen bipartitions.
Other nowhere-zero five-flows are not asserted to belong to them.

For physical port $`i`$, write $`a_i,b_i\in\{1,3\}`$ for its
two canonical values. In the common outward convention of $`U`$
the boundary rows are
```math
       x_i=\varepsilon_i a_i,\qquad y_i=-\eta_i b_i.
```
The same closing edge is incident with the two ports of every
pair of $`M`$, so both canonical values and matching membership
are constant on that pair. Its two boundary entries are opposite.
For $`\lambda\in\mathbb F_5^\times`$, agreement in the original
wiring is exactly
```math
 x_i=\lambda y_i
 \quad\Longleftrightarrow\quad
 \frac{a_i}{b_i}=-\lambda d_i,
 \qquad d_i=\varepsilon_i\eta_i,\qquad
 \frac{a_i}{b_i}\in\{1,2,3\}.                                  \tag{BP5}
```
Agreement or disagreement occurs on both ports of a common pair
together. All arguments below range over every $`F_U,F_W`$ and
every common bipartite pairing constructed above.

## 3. Maximum-cut optimality forces a quantitative gap

Now suppose $`U,W`$ is a maximum cut of $`G`$. Such a cut always
has the induced form required above: a vertex with at least two
incident edges within its own side could be flipped to increase the cut.
Keep the even-cut assumption. Put
```math
 n=|V(G)|,\qquad k=|E(G[U])|+|E(G[W])|=3n/2-p,
 \qquad z=n-2k,\qquad p-n=z/2.                                  \tag{BP6}
```
Here $`z`$ counts all isolated vertices in the two induced shores.
Let $`p_+`$ and $`p_-`$ count the physical labels with $`d_i=+1`$
and $`d_i=-1`$. Combining the two signed shore partitions, or
negating all signs on $`W`$, gives cuts of $`G`$ of sizes
$`k+p_-`$ and $`k+p_+`$, respectively. Maximum-cut optimality
therefore gives
```math
                 p_+\ge k,\qquad p_-\ge k.                    \tag{BP7}
```

If $`\lambda=1`$, BP5 is impossible at every label with $`d_i=1`$,
because $`-1=4`$ is not an available ratio. If $`\lambda=-1`$,
it is impossible when $`d_i=-1`$. Thus either scalar gives at
least $`k`$ disagreeing physical cut edges.

If $`\lambda\in\{2,-2\}`$, BP5 requires a ratio of $`2`$ or
$`3`$. Exactly one of $`a_i,b_i`$ must then equal $`3`$.
Consequently every agreeing physical cut edge uses a perfect-matching
incidence at exactly one of its original endpoints. Different cut
edges use different such incidences: each vertex has exactly one
incident edge in its closure's perfect matching. There are only
$`n`$ vertices. At most $`n`$ physical cut edges can agree, so
at least $`p-n`$ disagree. This includes the cases where some
perfect-matching incidences are used by old internal shore edges.

We have proved the uniform projective Hamming bound
```math
 \min_{\lambda\in\mathbb F_5^\times}
       |\{i:x_i\ne\lambda y_i\}|
 \ge \min\{k,p-n\}.
                                                                    \tag{BP8}
```
Since disagreements come in common pairs, at least
$`\lceil\min\{k,p-n\}/2\rceil`$ pairs disagree. No independence
of port coordinates or random-flow assumption is used.

In an actual five-flow counterexample both entries of the minimum
in BP8 are positive. If $`k=0`$, the original graph is bipartite
cubic and three-edge-colorable by the preceding Hall argument.
If $`p=n`$, then $`z=0`$: all internal shore edges form one
perfect matching of $`G`$, and the cross edges form a two-factor
of even cycles. This again three-edge-colors $`G`$.
For completeness any such coloring gives a five-flow directly:
orient the even cycles on colors $`1,2`$ and on colors $`1,3`$
to get integer circulations $`c_{12},c_{13}`$ with unit absolute
values on those cycles. The flow $`c_{12}+2c_{13}`$ is nonzero
on every edge modulo five. Hence either exceptional case is
excluded by the original absence. **BP9**

## 4. A shared triple cap handles every odd maximum cut

Retain a maximum cut, now of odd size $`p`$. The induced shores
are still matchings and isolated vertices. Each shore has odd order
and an odd number of isolated vertices, by the degree calculation
in Section 1. Give opposite signs to the ends of each internal
matching edge. Among the isolated vertices on each shore choose
one more positive than negative. The two physical port-sign sums
now both equal three. Thus, with the joint-sign notation of BP2,
```math
 n_{++}=s+3,\qquad n_{--}=s,\qquad
 n_{+-}=n_{-+}=t,\qquad p=2s+2t+3.                            \tag{BP10}
```
Indeed subtracting the two sign-sum equations gives
$`n_{+-}=n_{-+}`$, and either equation then gives
$`n_{++}-n_{--}=3`$.

Choose three of the $`s+3`$ physical $`++`$ labels. Leave them
unpaired. On each shore attach these same three ports to one new
negative cubic vertex. Pair the remaining $`++`$ labels bijectively
with the $`--`$ labels and the $`+-`$ labels with the $`-+`$
labels, using the same physical pairing on both shores. There are
exactly
```math
                        \binom{s+3}{3}s!t!                    \tag{BP11}
```
such labeled common decompositions for the chosen signs. Original
vertices retain their cubic degrees; each new vertex has degree
three. Every edge joins opposite signs. There are no loops, though
several cap edges may have the same original endpoint. Both closures
are bipartite cubic, possibly disconnected, so the bridge, Hall and
three-edge-coloring arguments of Section 1 apply unchanged.

Choose any perfect matching in each entire closure. Give its edges
canonical current three and every other edge current one, as in
Section 2. Restrict to the original vertices, keeping all physical
port values and discarding the two new cap vertices. The original
vertex equations still hold. The three unpaired values on either
side sum to zero because they are exactly the three currents at
its cap, with their signs reversed. Thus these are genuine boundary
responses of the original shores. On those three ports, the
canonical values are a permutation of $`(3,1,1)`$ on each side.

BP5 remains the agreement equation on every original cut edge.
Combining the two signed partitions of the original vertices again
gives cuts of sizes $`k+p_-`$ and $`k+p_+`$. The cap vertices
do not belong to these tested cuts of $`G`$. Maximum-cut optimality
therefore still gives BP7, so scalars $`1,-1`$ leave at least
$`k`$ physical port disagreements.

For scalars $`2,-2`$, each agreeing port again has canonical value
three at exactly one original endpoint. This uses that original
vertex's unique perfect-matching incidence even when its closure
edge joins a new cap vertex. Different agreeing cut edges cannot
use the same original endpoint. The supply is still exactly
$`n`$ original vertices, not $`n+2`$. Hence there are at most
$`n`$ agreements and at least $`p-n`$ disagreements. Consequently
the common quantitative bound is valid in both parities:
```math
 \boxed{\min_{\lambda\in\mathbb F_5^\times}
       |\{i:x_i\ne\lambda y_i\}|
       \ge\min\{3n/2-p,p-n\}.}                                \tag{BP12}
```
This is a count of physical cut edges. On an odd cut, disagreements
on the three capped ports need not occur in pairs, and the paired
disagreement assertion following BP8 is not applied to them.

The two entries in BP12 are positive in the actual counterexample,
by exactly the original coloring arguments of BP9, which do not
use parity. Its maximum-cut shores also have at least two vertices.
Indeed the matching-and-isolate ledger gives $`p\ge n`$; a
singleton shore would have $`p=3`$ and hence even $`n\le3`$.
The resulting two-vertex cubic graph consists of three parallel
edges and has a five-flow. In the odd case both shore orders are
odd, so each is at least three, and each capped closure has fewer
vertices than $`G`$. This size observation is not needed to obtain
their flows: the explicit bipartite construction already does so.

## Scope and review

For every maximum cut of the actual original counterexample,
BP3--BP4 or BP10--BP11 supply many simultaneous bipartite closures,
while BP9 and BP12 separate all their perfect-matching sectors in
the original wiring.
Changing any perfect matching, or any three-edge-coloring used to
choose it, cannot remove this gap. A successful change must leave
these specified sectors on at least one shore, or use a different
cut or bipartition outside the argument. Full closure flows can
have different repeated canonical values at different vertices;
they remain uncontrolled here. The closures may be disconnected,
and the claimed sectors use one global scalar on each entire shore,
not independent scalars on its components.

There is no bound on $`k,z,p`$ or $`n`$, no inherited
criticality of the closures, and no new claim about full support
overlap. This differs from the abstract six-port tensor obstruction:
the gap is forced directly by maximum-cut optimality and physical
cubic incidences, for all the displayed pairings and flow choices.
The author read the complete written argument. An independent reader
read all BP1--BP9 and reopened the actual SR11--SR12 physical-pairing
interface at SHA-256
4adb69a6becb934ffe5b4158c442f4e7e55911b3c0336b981360d58623c94230.
That review checked the parity and pairing count, both scalar cases,
the matching-incidence bound and the two degenerate flow constructions.
The subsequent conversion changes only status, the relative source
link, review information and the phrase about incident edges needed
for the loopless multigraph scope. No numerical enumeration or new
external theorem audit is used.

The coordinating researcher proposed the odd-cut completion and its
original-incidence bound. The author checked and read the entire
BP10--BP12 addition, the revised scope and navigation. The same
independent reader checked every saved addition and navigation line
at SHA-256
3537781aa7777506462f6a09f12005c74038762a07c16c4d68538c581a891d31,
including the triple-cap count, original-vertex incidence bound and
the odd unpaired-port exception. The earlier complete BP1--BP9
review remains applicable. The author read this final receipt delta.
