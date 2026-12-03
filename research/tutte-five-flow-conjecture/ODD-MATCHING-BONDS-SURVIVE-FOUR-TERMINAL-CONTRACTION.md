# Odd matching bonds survive the four-terminal contractions

In a smallest cubic five-flow counterexample $`G`$, fix an edge $`e=uv`$ and any perfect matching $`M`$ containing $`e`$. Let $`S_1,S_2`$ be the two sets of tested edges for the [four-terminal interior](TWO-FOUR-TERMINAL-OBSTRUCTIONS-COVER-THE-INTERIOR.md) $`H=G-\{u,v\}`$. For **at least one** of the two sets there is a bond of $`G`$ with these properties:

- Every crossing edge lies in $`M\cap S_i`$. In particular the same physical cut edges survive the contraction of all untested edges of subsystem $`i`$.
- The bond has odd size, and both shores contain an odd circuit of $`G-M`$. Its width is at least the smallest odd integer at least the cyclic edge connectivity of $`G`$.
- One shore avoids $`u,v`$ and all four owners of their other incident edges. It is a union of whole circuits of $`G-M`$.

If $`u,v`$ lie on different circuits of $`G-M`$, both sets $`S_i`$ have this property. For each qualifying index $`i`$, every perfect matching of $`G`$ meets $`M\cap S_i`$, since every perfect matching meets an odd cut. Which indices qualify can be read directly from the two paths in $`H-(M\setminus\{e\})`$.

## When an even subgraph on a contraction extends to a four-flow

Let $`P`$ be a bridgeless cubic graph with a perfect matching $`D`$, and $`F=P-D`$ its complementary 2-factor. Let $`U`$ be any set of edges to contract. Identify each connected component of the spanning subgraph on $`U`$, remove the edges of $`U`$, and retain the other physical edges, allowing loops. Call this graph $`J`$. The indicator of the surviving $`F`$ edges is a binary circulation on $`J`$, since incidence sums on a contracted component cancel internally. This circulation is the first coordinate of a nowhere-zero $`\mathbb F_2^2`$-flow on $`J`$ **if and only if**
```math
         \text{every connected component of }F\cup U
               \text{ has an even number of vertices}.                \tag{MB1}
```
Equivalently, each component must contain an even number of odd $`F`$ circuits.

To prove this, give second coordinate one to every surviving $`D`$ edge. These are exactly the edges where the first coordinate is zero. On the remaining edges, those from $`F`$, one must realize the resulting binary vertex divergences. This is possible exactly when the prescribed sum vanishes on every component of the image of $`F`$, counting isolated vertices too. It can then be solved on a spanning forest. Those components pull back to the components $`A`$ of $`F\cup U`$. The sum prescribed on an image component is $`|\partial_D A|\bmod2`$. Since $`D`$ is a perfect matching, this is $`|A|\bmod2`$. This proves (MB1) and constructs the second coordinate whenever the test passes.

For a family of disjoint cycles proposed for contraction, (MB1) has an equivalent connectivity test. Shrink each circuit of $`F`$ to a point, marking the points from odd circuits. A selected contraction cycle joins all the points it visits. The first coordinate extends precisely when all resulting components contain even numbers of marks. Thus simultaneous contraction can repair odd components even when none of the selected cycles repairs them on its own.

For an example with two disjoint contraction cycles, take a cubic multigraph on four vertices $`A,B,C,D`$ with double edges $`AB,CD`$ and single edges $`AC,BD`$. Replace each vertex by a triangle, attaching its three incidences to distinct triangle vertices. The six external edges form a perfect matching and the four triangles form $`F`$. The two $`AB`$ edges and a triangle edge at each end form a four-cycle, and the $`CD`$ pair gives a disjoint four-cycle. Contracting just one four-cycle leaves the other two triangles as separate odd components in (MB1). Contracting both pairs the four odd triangles and extends this particular first binary coordinate.

## The bond in the original cubic graph

For $`i=1,2`$ let $`P_i`$ be $`H`$ with two wires added according to the pairing $`13|24`$ or $`14|23`$, before any contractions. The matching $`D=M\setminus\{e\}`$ is perfect in each $`P_i`$ and contains no wire. In $`H-D`$ the four port owners have degree one, every other vertex has degree two, and hence the ports are joined in two paths in addition to disjoint circuits. At most one of the two wire pairings closes the paths separately. Every other pairing joins them into one circuit containing all marks. If $`u,v`$ are on different circuits of $`G-M`$, the original paths join $`12`$ and $`34`$, so **both** wire pairings join them into one circuit.

Choose any pairing joining the paths. Write $`U_i=E(H)\setminus S_i`$ and $`F_i=P_i-D`$. Contracting $`U_i`$ in $`P_i`$ gives the [two-wire closure](FOUR-FLOW-AND-DENSITY-OBSTRUCTIONS-ON-THE-TWO-WIRE-CLOSURE.md) of core $`i`$, which has no four-flow. Therefore by (MB1) the components of $`F_i\cup U_i`$ include at least two odd components: the total order of $`P_i`$ is even. All four ports belong to the same component since their circuit lies in $`F_i`$.

Shrink the components of $`F_i\cup U_i`$ to get a connected multigraph. Its nonloop edges are original edges of $`D\cap S_i`$. Root an arbitrary spanning tree at the component containing all ports. Some proper descendant subtree has odd total physical order. Otherwise every nonroot component would have even order by subtracting its child subtree sizes, and even total order would force the root component even as well. The selected subtree and its complement are both connected. Their preimages give connected shores of $`P_i`$. The selected shore avoids every port. It remains connected in $`G`$ since neither wire touches it. Its complement remains connected on restoring $`u,v`$, since the two added vertices and the original spokes together connect all four ports. Thus the same crossing edges form a bond in $`G`$.

The selected shore is a union of circuits of $`G-M`$, since no $`F_i`$ edge crosses and it contains no port. Odd order forces an odd circuit there. All crossing edges are in $`M`$, so its complement is also a union of $`G-M`$ circuits, again of odd order. Finally the width is odd by counting matching incidences on the selected shore. This proves the stated physical properties.

There is a second intersection consequence valid for **both** indices, even when only one pairing joins the two paths. For any two perfect matchings $`M,L`$ of $`G`$ both containing $`e`$, the set $`(M\cap L)\setminus\{e\}`$ meets each $`S_i`$. If it missed $`S_i`$, then $`L\setminus\{e\}`$ would be a perfect matching contained in $`F_i\cup U_i`$, forcing every component there to have even order and producing the excluded four-flow by (MB1).

The result supplies a cut in the original graph for every choice of the matching through $`e`$. Its width has a lower bound from cyclic connectivity. An upper bound on the sizes of the two four-terminal cores remains open.
