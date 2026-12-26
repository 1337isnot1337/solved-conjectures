# At most four two-defect sets for one five-flow magnitude assignment

Let $`G`$ be a connected simple cubic graph of girth at least nine, cyclically at least six-edge-connected, without an ordinary five-flow. The edge magnitudes of a hybrid row specify, on each physical edge, either $`\{1,-1\}`$ or $`\{2,-2\}`$ modulo five. Fix all those magnitudes, and consider all rows with exactly two reciprocal vertices. The possible unordered defect pairs have one of the following forms.

- There are no pairs.
- Starting with one pair, either defect can independently be moved across at most one specified incident edge. This gives exactly one, two or four pairs.
- There are exactly two pairs. They use the four outer vertices of two three-edge paths having the same middle edge. Each pair contains one outer vertex on each side.

Consequently if one magnitude assignment supports two distance-three pairs with different middle edges, the original graph has a five-flow. The same follows if one magnitude assignment supports five distinct two-defect sets. A smallest counterexample satisfies the graph hypotheses and has a two-defect row for **every** three-edge path. Thus its sets of magnitude assignments supporting such paths would have to be disjoint for different middle edges. [Prescribed paths and minimum-counterexample hypotheses](AN-EXACT-DOUBLE-ENDPOINT-ROOT-AT-EVERY-MINIMUM-FIVE-FLOW-OBSTRUCTION.md).

## Comparing two rows on the same physical graph

Each hybrid site has outward triple $`(a,a,-2a)`$ if ordinary and $`(a,a,2a)`$ if reciprocal, up to permutation. The unique incidence of the minority magnitude will be called exceptional. To pass between any two hybrid rows with the same magnitudes, each edge is either kept or negated. At each site its two repeated incidences must be kept or negated together. Conversely that local requirement on the sign changes suffices to produce a hybrid row. The defect bit toggles at exactly those sites seeing both kinds of change. At such a site the minority sign-change bit is on its exceptional incidence. In particular, a single edge can be negated by itself exactly when exceptional at both ends. Such edges are disjoint.

The same test can be run directly in the binary cut space of the physical graph. Write $`p(v)`$ for the exceptional edge at site $`v`$. From one reference defect set $`U`$, another prescribed set $`V`$ is attainable at the same magnitudes exactly when
```math
          \sum_{v\in U\mathbin{\triangle} V}\mathbf{1}_{p(v)}
             \quad\text{belongs to the binary cut space of }G .
```
Indeed writing $`D_v`$ for the indicator of the symmetric difference and $`a_v`$ for the majority change bit, the flip on an incidence $`(v,e)`$ must equal $`a_v+\mathbf{1}_{e=p(v)}D_v`$ modulo two. Its two endpoint values agree exactly when the displayed vector is the cut with vertex potential $`a`$. This proves both directions and constructs the physical sign changes. In particular one can compute the binary class of each $`p(v)`$ modulo cuts using a fundamental cycle basis. The attainable two-site sets are exactly the pairs of sites whose two classes add to the reference syndrome $`\sum_{u\in U}\mathbf{1}_{p(u)}`$ modulo cuts.

Write $`B`$ for the symmetric difference of the two defect sets. Let $`A`$ consist of the sites at which a majority of the three incident edges were negated. Each vertex of $`B`$ has one incident edge whose change disagrees with its local majority. An edge crossing $`\delta(A)`$ supplies exactly one such disagreement. An edge internal to a shore supplies zero or two. With $`k`$ the number of internal edges giving two, we have the exact identity
```math
                          |B|=|\delta(A)|+2k .
 \tag{1}
```
A nontrivial cut of width at most four has a forest shore by cyclic connectivity. A nonempty induced forest shore on $`v`$ vertices in $`c`$ components has width $`v+2c`$ by cubic degree. In particular no cut has width one or two, and a four-cut has a shore consisting of two adjacent sites.

Fix any attainable pair $`U=\{s,t\}`$. Its vertices are at distance at least three since a [path of length one or two repairs both defects](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#moving-nearby-defects-back-to-ordinary-vertices). If another pair $`V`$ meets $`U`$ in one site, then $`|B|=2`$. By (1) the majority is constant and the two differing sites are joined by one edge exceptional at both ends. Negating only that edge moves the defect between them. If the pairs are disjoint and the majority is constant, (1) gives two disjoint such edges. Neither edge can join $`s`$ to $`t`$, or join the two sites of $`V`$, by their distances. Both moves can be performed independently since the exceptional edges are disjoint. Each of $`s,t`$ has at most one such edge, and all these moves really give two-defect rows.

The only other possibility is $`|B|=4`$ and a four-cut. Write $`x,y`$ for the adjacent sites on its two-vertex shore. The four outer neighbors are distinct by girth. All four members of $`B`$ are ends of those cut edges, since $`k=0`$. Neither feasible pair can use $`x`$ or $`y`$ because each of these is at distance at most two from all six sites. Each pair must therefore join an outer neighbor of $`x`$ to an outer neighbor of $`y`$. The two middle sites are uniquely determined by either pair, by girth. All four cut edges are exceptional at their outer ends, since their disagreement in (1) is there. None can be exceptional at its inner end: negating that edge in the row with its outer end defective would move the defect to within distance two of the other one. Thus none of the four outer sites has an incident edge exceptional at both ends. A change with constant majority cannot move either defect of either row. A further four-cut comparison with the first pair has the same two middle sites and must use the two remaining outer neighbors. This proves the classification.

For the assertion about middle edges it remains to treat independent single-edge moves. Two distance-three pairs obtained by moving only one end would give adjacent sites both at distance three from the common end. The two paths and that edge lie in a tree, since their union has at most seven edges, and vertices of equal depth in a tree cannot be adjacent. If both ends move, the two paths and the two moving edges again lie in a tree, by the bound of eight edges. In a tree, moving each end of a three-edge path to a neighbor outside that path increases its length to five. Moving an end inward would by itself give a two-defect row at distance two and repair the graph. Hence the independent moves can give at most one distance-three pair.

## Counting the distinct magnitude assignments required at a minimum

Fix a middle edge $`e`$ and let $`F_e=F_{H_e}(5)`$ be the ordinary count after deleting it and suppressing its two ends. At a smallest counterexample the four choices of outer neighbors support $`F_e/4`$ hybrid rows each. A fixed magnitude assignment and a fixed defect set give exactly two rows if feasible, differing by global negation. Indeed $`B=\varnothing`$ in (1) forces all three change bits to agree at every site and hence all edges to agree by connectivity. Thus the four paths use $`F_e/2`$ incidences between paths and labeled magnitude assignments. There are at most two incidences per magnitude assignment, and any repeated assignment lies in the four-cut alternative.

In the [private-row bijection](AN-EXACT-DOUBLE-ENDPOINT-ROOT-AT-EVERY-MINIMUM-FIVE-FLOW-OBSTRUCTION.md#prescribing-the-two-reciprocal-sites), the two original outer triples are independent and uniform on twelve possibilities before matching their requests for the central current. At an outer site its arm on the path is exceptional in the resulting row exactly when the two unchanged off-path currents were equal. This holds in four of the twelve private triples. In that class the four central requests occur once each by multiplication by the four units. Over all twelve triples the four requests occur three times each. Hence among the $`36`$ compatible pairs of triples exactly four have both arms exceptional, a fraction $`1/9`$. This same fraction holds for the corresponding hybrid rows on that path and for their pairs modulo global negation.

Every repeated magnitude assignment requires both outer arms exceptional on both of its paths. At most $`F_e/18`$ of the incidences therefore belong to repeated assignments. Dividing that number by two bounds the excess of the incidence count over its number of distinct assignments. At a smallest counterexample the number of distinct labeled magnitude assignments supporting distance-three pairs consequently satisfies
```math
   \#\{\text{such assignments on }G\}
             \ \ge\ \frac{17}{36}\sum_{e\in E(G)} F_e .
 \tag{2}
```
Disjointness across middle edges justifies summing their contributions.

The bound also gives a scalar test on the original graph. For each feasible magnitude assignment, each monochromatic component is a path or an even cycle. In each of the two magnitudes the degree at a site is one or two, and every physical vertex is a path endpoint in exactly one magnitude. There are therefore $`n/2`$ path components in total. Alternating two designated edge colors in each connected component independently produces at least $`2^{n/2}`$ proper four-edge-colorings for this assignment, with different magnitude assignments disjoint. Since the branching polynomial at one counts all proper edge-colorings with four labeled colors, (2) forces
```math
       P_G(1)\ \ge\ \frac{17}{36}\,2^{n/2}
                       \sum_{e\in E(G)}F_e .
 \tag{3}
```
Indeed (2) and (3) hold for any graph under the opening hypotheses, allowing $`F_e=0`$, since the private-row comparison needs only failure of the original flow wherever $`F_e>0`$. A strict reverse inequality in (3) certifies an ordinary five-flow. The bounded number of defect placements concerns a fixed magnitude assignment. A universal overlap theorem for the assignments attached to different middle edges remains open. [The four-coloring identity](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#positive-coefficients-in-a-different-coordinate). [Exact sign-change and endpoint-role checks](verify_private_zero_hybrid_trees.py).

## A bounded physical region for any minimum number of defects

The comparison also gives a size bound without classifying individual arrangements. Fix any feasible magnitude assignment on a connected simple cubic graph. Let $`U`$ be the defect set of one of its rows minimizing the number of defects and put $`q=|U|\ge1`$. Suppose every cut of width at most $`2q`$ has a forest shore. Every other minimum row, up to global negation, differs from the chosen row on at most $`4q`$ physical edges. Each connected component of these changed edges meets $`U`$. In particular all minimum rows can be recovered by examining only the radius-$`4q`$ neighborhoods of these $`q`$ vertices. The number of possible minimum defect sets for the fixed magnitudes is at most
```math
                         3^{8q}\binom{9q}{q} .
 \tag{4}
```
The bound depends only on the number of defects. For two defects the preceding classification gives the sharper constant four.

Indeed for a second minimum row with defect set $`V`$, use global negation if needed so that the majority-flipped shore $`A`$ of (1) is empty or a forest. Write $`w=|\delta(A)|`$ and $`b=|U\mathbin{\triangle} V|\le 2q`$. If $`A`$ is empty the changed edges are $`b/2`$ disjoint edges. Otherwise $`A`$ has $`c`$ components, $`w-2c`$ vertices and $`w-3c`$ internal edges. The total number of changed edges is at most
```math
                   (w-3c)+w+(b-w)/2\le 2b\le4q .
```
The last summand bounds the changed edges in the complementary shore, because each such change disagrees with both local majorities.

Each connected component of changed edges can be negated on its own, preserving the repeated-incidence rule. Its contribution to the difference in the number of defects must be nonnegative by minimality of $`U`$. These contributions sum to zero and hence all vanish. If a nonempty component contains no toggled site, all incidences at each of its vertices changed, forcing the component to be the entire graph by connectivity. That case was removed by global negation. Thus each changed component contains equally many lost and gained defects, at least one of each. In particular each meets $`U`$. The support bound therefore both confines the changes to the claimed neighborhoods and pairs the old defects with the new ones within distance $`4q`$.

Assign each nonempty changed component to one vertex of $`U`$ in that component. Doubling its changed edges gives a closed walk starting at that vertex of length twice the number of edges in the component. Use empty walks at all other vertices of $`U`$. The total length is at most $`8q`$. Ordered walk lengths have at most $`\binom{9q}{q}`$ choices, and at each step there are at most three choices in the actual graph. The walks recover the union of changed edges and hence the new defect set. This proves (4).

More generally, for an integer $`p\ge q`$ assume every cut of width at most $`p+q`$ has a forest shore. All rows with at most $`p`$ defects can have at most $`\lfloor(p-q)/2\rfloor`$ changed components disjoint from $`U`$ after global negation. Each such component only adds defects and adds at least two. A single toggle is impossible by (1) on the change restricted to that component, since a cut of width one cannot have a forest shore in a cubic graph. All other components have nonnegative net change by minimality. The same edge count bounds the total changed edges by $`2(p+q)`$. Consequently there are at most $`C^{p+q} n^{\lfloor(p-q)/2\rfloor}`$ such defect sets, with an absolute constant $`C`$: choose one additional start in the graph for each component missing $`U`$ and apply the same walk count. In particular, under the corresponding cut hypothesis, allowing just one more defect still confines every change to a region of size bounded solely in terms of $`q`$ around the original defect sites.
