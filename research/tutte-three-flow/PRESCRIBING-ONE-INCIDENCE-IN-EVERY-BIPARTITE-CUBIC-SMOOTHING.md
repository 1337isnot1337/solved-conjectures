# A connected bipartite cubic smoothing with one prescribed incidence at every site

Let $`Q`$ be a connected finite loopless quintic multigraph. Before choosing a flow, prescribe one incidence $`a_v`$ at each vertex, independently and arbitrarily. Choose one further incidence $`t_v\ne a_v`$ at each site. Split these two incidences onto a new degree-two vertex, leaving the other three at the original vertex. Suppress the degree-two sites; a component made entirely of them counts as a detached circuit.

**The original graph admits a nowhere-zero ternary flow if and only if there is a choice of the additional incidences for which the split graph is connected and the suppressed cubic graph is bipartite.** In particular every native edge is used by the trails of this one spanning cubic graph. Given any original flow and any prescribed incidences, such a choice can be constructed in polynomial time. The prescribed incidence need not be the flow's minority. [Parity detection with a planted minority profile](DETECTING-EVERY-QUINTIC-THREE-FLOW-BY-COLOURING-PARITIES-OF-FIFTEEN-VERTEX-CELLS.md#separating-all-feasible-minority-profiles).

## What the split counts

Represent the binary cographic space by edge vectors modulo cuts. Write $`e_i`$ for the class of the physical edge at an incidence $`i`$. After splitting the selected pairs at $`p`$ sites, denote the rank of their $`p`$ vectors $`e_{a_v}+e_{t_v}`$ by $`r`$. If the split graph has $`c`$ components containing original vertices and $`b`$ components made entirely of degree-two sites, then

```math
                       r=p+1-c-b.
```

The native binary cycle space has dimension $`|E|-|V|+1`$. Its elements are unchanged edge coordinates after the split precisely when the bits at every selected pair agree: this is evenness at the new site, and the original site then remains even as well. The rank of these extra equations is $`r`$ by cycle-cut orthogonality. The split graph has the same edges, $`p`$ extra vertices and $`c+b`$ components, proving the formula. Thus the selected vectors are independent exactly when the split graph stays connected, including every detached circuit in the component count.

For a complete choice, the minority profiles in the box $`\prod_v\{a_v,t_v\}`$ have cardinality zero if the suppressed cubic graph is nonbipartite, and otherwise

```math
                           2^{c+b-1}.
```

On a chosen pair the minority and majority outward values are opposite. A physical flow with its minority in the pair therefore passes through the degree-two vertex. The remaining three currents are all equal at each cubic site. Such a flow on a connected cubic component exists precisely when its sites can alternate signs across every edge, in which case the two global directions are the possibilities. This criterion also excludes a loop at an original site. Each detached circuit separately has two directions. Conversely every such assignment lifts uniquely through every trail. In the original connected graph the minority profile determines the flow up to a single global reversal, giving the displayed count. In particular an odd box count is exactly one and characterizes a connected bipartite smoothing.

## Constructing the smoothing from any given flow

Let $`m_v`$ be the minority in the supplied flow. Fix a sign for the majority at one site. The other majority signs can be assigned consistently exactly when

```math
                       \sum_v e_{m_v}=\mathbf{1}
```

in the cographic space, where the right side is the class of the all-ones edge vector. Indeed the two outward signs on an edge must be opposite. The two minority bits at its ends therefore add, modulo two, to one plus the difference of the majority bits. Connectedness also gives uniqueness up to reversal.

At the sites where $`m_v\ne a_v`$, form the differences $`e_{m_v}+e_{a_v}`$. If some nonempty subcollection sums to zero, change the minority from $`m_v`$ to $`a_v`$ on that subcollection. The same cographic equation certifies the new profile, and the number of disagreements decreases. Repeat until the remaining differences are independent; each dependence is found by binary linear elimination. Reconstruct the resulting physical flow by propagating the majority signs. Split the pairs at the remaining disagreement sites, taking $`t_v=m_v`$. They preserve this flow, and the rank formula gives a connected split graph.

At any still unprocessed vertex $`v`$, the prescribed $`a_v`$ is now the minority. The current split graph carries a nonzero flow, so the edge at $`a_v`$ belongs to a binary cycle. Among the five incidences at $`v`$, some incidence $`t_v`$ is omitted by that cycle: its binary degree there is even and it uses $`a_v`$. The cycle witnesses independence of the new pair equation from the preceding ones. Since the added incidence is a majority, splitting it with the minority also preserves the flow. This argument uses the split graph before suppression, so no special convention for loops of an intermediate suppressed graph is needed. Continuing gives independent pairs at every vertex, a connected split graph, and a bipartite cubic smoothing by the component count. The reverse implication follows by orienting the bipartite cubic graph from one class to the other and lifting along its trails.

There is also a parity proof of existence for every prescribed $`a`$. At one site the four pair indicators for $`\{a,t\}`$, $`t\ne a`$, form a basis of the even-weight binary functions on the five minority choices. They therefore span each avoidance indicator used in the [fifteen-site parity test](DETECTING-EVERY-QUINTIC-THREE-FLOW-BY-COLOURING-PARITIES-OF-FIFTEEN-VERTEX-CELLS.md). A nonzero avoidance parity implies a nonzero box parity for some choices $`t`$, which is exactly the connected bipartite case above.

## An Eulerian choice of prescribed incidences

In the complete graph on $`0,1,2,3,4,5`$, choose the outgoing incidences of the directed Hamiltonian cycle in that order, closing at zero. Choosing the incoming incidences as partners detaches that cycle and leaves two triangles joined by a matching. Even preserving connectivity does not force bipartiteness: partners at the six vertices given by edges $`02,01,02,03,04,15`$ give a connected nonbipartite smoothing. Replacing just the last partner by $`35`$ gives a connected bipartite smoothing for the same prescribed arms. Thus starting with an Eulerian factor does not remove the need to choose the partners. The existence of successful partners on all five-edge-connected quintic graphs remains equivalent to the three-flow problem.

[Exact component, box-count and prescribed-arm checks](verify_prescribed_quintic_smoothing.py).

## Every mandatory arm can have its vertex's majority Klein colour

Suppose the quintic graph $`Q`$ has at least four vertices and $`Q-e`$ is connected with a nowhere-zero three-flow for an edge $`e=uv`$. For any prescribed arms avoiding $`e`$ at its two ends, there exists a connected bridgeless cubic smoothing respecting **all** the arms that has a proper three-edge-colouring. It can be obtained by subdividing two edge occurrences of a connected bipartite cubic graph and joining their subdivision sites by the original edge $`e`$. In particular, $`Q`$ has an ordinary nowhere-zero Klein four-flow in which each prescribed arm carries the colour appearing three times at its vertex.

If a quintic graph minimizes vertex count among all four-edge-connected counterexamples to Tutte's three-flow conjecture, it satisfies this simultaneous Klein-colour requirement for every arm prescription. It satisfies the stronger cubic statement for every edge avoided at both ends. There is always such an edge since there are $`5n/2`$ physical edges and only $`n`$ prescriptions. Contracting the edge in a minimum graph gives a smaller four-edge-connected graph with a three-flow. Opening the contraction, the two original sites must each have zero ternary divergence, since otherwise inserting a nonzero value on $`e`$ already supplies a three-flow of $`Q`$. Connectivity remains after deleting this nonbridge. The unprescribed bipartite cubic routing and its two-defect conclusion were obtained earlier. [Routed trails at a critical edge](THE-MINIMUM-NUMBER-OF-MONOCHROMATIC-ROUTED-TRAILS.md#partial-ternary-flows-and-the-two-defects-at-a-critical-edge).

On $`Q-e`$, each of $`u,v`$ has two incoming and two outgoing incidences. At $`u`$ split its prescribed arm with an opposite-sign partner so that the split graph stays connected. Otherwise both candidate pairs would be cuts. A simple cycle through the prescribed edge would then contain that incidence and both of its opposite-sign candidates at $`u`$, an impossibility. Such a cycle exists since the ordinary nowhere-zero flow excludes bridges. The split preserves that flow, hence the same argument applies at $`v`$. At this point both original roots and their split copies have degree two. At all remaining quintic sites use the closest-profile construction above with the four degree-two sites retained. Its cut-switch step respects conservation at each bivalent site: any switch there reverses both incidences. The resulting connected split graph carries a nowhere-zero three-flow. Suppress all degree-two sites. There are still at least two cubic sites, and each is a source or sink in the induced ternary orientation. The resulting cubic graph $`L`$ is therefore connected and bipartite.

Retain instead the original degree-two sites $`u,v`$ and insert $`e`$ between them. This is the required connected cubic smoothing $`C`$ of $`Q`$. Every old edge is on a cycle before insertion, and $`u,v`$ are connected there, so every edge of $`C`$ is on a cycle. In particular $`C`$ has no loop: in a connected cubic graph on at least four vertices a loop forces a bridge at its owner. If the two retained sites lie on the same edge occurrence of $`L`$, the two subdivisions preserve bipartiteness and the joining edge fits the alternating path. Otherwise assign opposite colours to $`u,v`$, retaining the bipartition of $`L`$ on the other vertices. There is precisely one edge joining two positive vertices and one joining two negative vertices. These two edges have distinct endpoints.

In this latter colouring the two parts have the same size, by summing cubic degrees. Call the two internal edges $`aa'`$ and $`bb'`$, respectively. They belong to a common perfect matching. Indeed, after removing all four endpoints, suppose some positive set $`X`$ violates Hall's condition and write $`N`$ for its original negative neighbours. The $`3|X|`$ incidences from $`X`$ are all cross edges. If $`N`$ contains $`j`$ deleted negatives, those negative sites have combined cross capacity $`3|N|-j`$. A deficiency $`|N|-j\lt |X|`$ is therefore possible only for $`j=2`$ and $`|N|=|X|+1`$. In that case exactly one cross edge leaves $`X\cup N`$, and neither monochromatic edge crosses, contradicting bridgelessness. Hall now supplies the common matching. Its complement consists of even cycles and gives the other two edge colours. If $`C`$ is bipartite to begin with, the ordinary cubic bipartite edge-colouring theorem suffices.

Use the three nonzero Klein group elements as these edge colours, carrying each along its entire original trail. Each site has a residual triple of three different nonzero colours and a through-pair of equal nonzero colours, giving zero total in the Klein group. The required arm belongs to this pair, so its colour occurs exactly three times. In a minimum counterexample every such connected cubic smoothing would be nonbipartite, because a bipartite smoothing supplies an ordinary three-flow. Its minimum edge bipartization number is then exactly two: one monochromatic edge of a cubic graph is impossible by the signed degree sum.

Consequently at least $`(5/3)^n`$ distinct majority-incidence profiles of actual Klein flows are required in any such minimum. Each profile covers exactly $`3^n`$ arm prescriptions and all $`5^n`$ prescriptions must be covered. The Klein flows in this statement are on the original graph. [Independent puncture, cubic matching and physical Klein-colour checks](verify_mandatory_klein_colours_at_a_puncture.py).

### Two simultaneous exchange rectangles on the native vertices

In a minimum counterexample the same Klein colouring extends the [two common-basis tests at the puncture](LIFTING-A-KLEIN-FLOW-BY-THREE-COMMON-SIGN-BASES.md#a-one-exchange-construction-at-every-puncture). Let $`B`$ be the positive vertices of the cubic colouring constructed above, with $`u`$ positive and $`v`$ negative. The two monochromatic cubic edges have endpoints $`\{u,p\}`$ and $`\{v,q\}`$ and carry colour three. Give $`e`$ colour one. The other arm of each of $`u,v`$ therefore has colour two; write its other end as $`x,y`$, respectively. These are edges of the smoothed graph, each carried by a specified physical trail. In a minimum the two chosen edge occurrences of $`L`$ are distinct, as the common-edge case gives a three-flow. In particular none of $`p,q,x,y`$ is $`u`$ or $`v`$.

The first two colours realize divergence $`+1`$ on $`B`$ and $`-1`$ elsewhere on the original graph. Orient each associated matching edge from positive to negative and carry it along its trail. At a site where the same colour traverses a through-pair its two contributions cancel. In colour three orient each crossing edge likewise, and orient the two monochromatic edges independently. The positive sets thereby realized include all four choices

```math
                 B- i+j,\qquad i\in\{u,p\},\quad j\in\{v,q\}.
```

Here subtraction of a vertex deletes it from the set and addition inserts it. Interchange the endpoint signs, writing $`B'=B-u+v`$. The old colour-three edges now cross at $`u,v`$, and the only monochromatic edges have colour two with ends $`\{v,y\}`$ in the positive part and $`\{u,x\}`$ in the negative part. Thus colours one and three both realize $`B'`$, and colour two realizes all four sets $`B'-i+j`$ for $`i\in\{v,y\}`$ and $`j\in\{u,x\}`$. Both rectangles use the same physical Klein flow and preserve every originally prescribed majority incidence.

Any positive deficient shore $`S`$ for colour three at $`B`$ must contain both $`u,p`$ and avoid both $`v,q`$. Indeed its sign excess exceeds the colour cut by at least two, by parity. Each of the four feasible single exchanges can lower that excess by at most two, with equality only if the corresponding deleted vertex lies inside and the inserted one outside. For every exchange the cut is therefore exactly saturated. In the displayed orientations every crossing has the same direction, so the entire physical trail $`up`$ stays inside $`S`$ and the entire physical trail $`vq`$ stays outside. Likewise every positive deficient shore for colour two at $`B'`$ contains the entire trail $`vy`$ and avoids the entire trail $`ux`$. A deficient physical bond exists in each case by the [common-basis cut criterion](LIFTING-A-KLEIN-FLOW-BY-THREE-COMMON-SIGN-BASES.md#the-only-bonds-that-can-obstruct-a-third-color). Common-basis existence for the three colours would solve the original instance.

### Keeping one colour while rerouting the other two together

Fix the phase $`B`$ above, let $`F`$ be its failed colour, and let $`U`$ be the union of its other two colours. Orient $`U`$ with integer divergence $`2\sigma_B`$, using the two matching orientations above. Consider all shores with positive deficit $`g(S)=\sigma_B(S)-d_F(S)>0`$. Write $`I`$ for their intersection and $`O`$ for the complement of their union. Then the **complete** set of one-exchange repairs of $`F`$ is

```math
                       (B\cap I)\times (O\setminus B).
```

Each displayed exchange for the bad matching gives a feasible bisection for $`F`$, so the maximum of $`g`$ is two. Every positive deficit equals two by parity. The lower end of a successful swap must belong to every positive deficient shore, and its upper end must belong to none. Conversely choose $`i\in B\cap I`$ and $`j\in O\setminus B`$. The swap fixes every deficient shore. It could create a new violation only at a previously tight shore $`T`$ containing $`j`$ and excluding $`i`$. For any positive deficient $`S`$, both $`S\cap T`$ and $`S\cup T`$ are nondeficient by their membership of $`i,j`$. This contradicts supermodularity of $`g`$, since $`g(S)+g(T)=2`$. Hence $`F`$ admits every swap in the rectangle.

For a pair in this rectangle a full native ternary flow retaining $`F`$ with signed divergence $`\sigma_{B-i+j}`$ and the remaining edges with twice that divergence exists **if and only if** $`U`$ contains two edge-disjoint directed paths from $`i`$ to $`j`$. Reversing the two paths changes the integer divergence of $`U`$ to $`2\sigma_{B-i+j}`$. Adding the repaired orientation of $`F`$ gives integer divergence $`3\sigma_{B-i+j}`$ on the original graph. Conversely comparing the initial and proposed orientations of $`U`$ gives a directed set of reversed edges with divergence $`2(\mathbf1_i-\mathbf1_j)`$. Its decomposition contains the two paths. Their colours can change at physical vertices. Thus in a minimum **every pair** in the whole rectangle is separated by a directed cut of $`U`$ with at most one outgoing edge. The same holds at $`B'`$ with its own failed colour.

The replay checks both phases of 1,054 two-error configurations. Among 5,033 swaps in their complete repair rectangles, 2,217 give the required native divergence by rerouting the union even though the three original colour classes cannot realize that same signed bisection individually. [Physical cut and orientation replay](verify_mandatory_klein_colours_at_a_puncture.py).
