# Switching all four ternary layers on the original graph

Two edge-disjoint spanning trees give a nowhere-zero pair of ternary circulations on every four-edge-connected graph. Take any such pair $(x,y)$ and write $A=x$, $B=y$, $C=x+y$ and $D=x-y$. In each layer partition the support into disjoint edge sets on each of which the restriction is a circulation. One can use the whole support, or decompose it further into sets with exactly two opposite nowhere-zero flows. Choose a sign independently on each part and add the four switched circulations. There are exactly three nonzero summands on each edge. Their sum survives in the ternary field precisely when their three signs include both values. [The spanning-tree construction and the conserving partitions](AVERAGING-ALL-FLOWS-ON-A-CONTRACTED-QUINTIC-EDGE.md).

## One cut tests all the sign choices

Make a directed multigraph with one vertex per part of $B,C,D$. Denote the vertices of the last kind by $D'$ and label them by the negative of their switching sign. The other vertices are labelled by their switching sign. Whenever $A$ is present on a physical edge, record one arc, colored by that edge's part of $A$. Use the actual parts containing the edge in the following rule.

| Missing layer | Arc |
| --- | --- |
| $B$ | $C\to D'$ |
| $C$ | $D'\to B$ |
| $D$ | $B\to C$ |

When $A$ is absent, record the triple of vertices $B,C,D'$ containing the physical edge. A switch giving an original nowhere-zero three-flow exists **if and only if** there is a cut of this multigraph with the following two properties.

* Every recorded triple meets both sides of the cut.
* For each color, all of its arcs crossing the cut point in the same direction. Different colors may have different directions.

To see this, use $-1<+1$ on the vertex labels. At an edge where $B$ vanishes, the base currents in $A,C,D$ are proportional to $(1,1,1)$. Keeping the sign of the $A$ part forbids the pair $C=+1$, $D'=-1$. Reversing it forbids the opposite pair. When $C$ vanishes, $A,B,D$ are proportional to $(1,-1,-1)$, and when $D$ vanishes, $A,B,C$ are proportional to $(1,1,-1)$. These give exactly the other two arcs in the table. At a missing $A$ the base currents in $B,C,D$ are proportional to $(1,1,-1)$ and the triple must split. Thus the switches on $A$ orient each color as a whole, and all vertex labels must be nondecreasing along the resulting arcs. The two cut conditions are necessary and suffice to choose every $A$ sign independently.

In a vertex-minimum counterexample among four-edge-connected graphs, for every nonloop edge $h$ there is a ternary circulation with sole zero $h$. Contract $h$, take a full flow by minimality and lift. The two endpoint imbalances must both vanish, since nonzero imbalances could be corrected by a nonzero value on $h$. Take any such flow for $A$. The graph now has just one recorded triple. Consequently **every** choice of color-class reversals must put the three vertices of that triple in the same strongly connected component. Otherwise an upper set in the condensation separates two of them and gives the required cut. This holds for every second circulation $B$ nonzero at $h$, including the unit circulation of any simple cycle through it.

## An integer obstruction containing two prescribed physical edges

Let $M$ have one row per physical edge and one column per part of each of the four original layers, with the current on that part represented by $-1,0,1$ in the native edge orientation. Choose an inclusion-minimal subset $U$ of rows on which no switches satisfy every row. In the submatrix on $U$ discard unused columns, giving $M_U$ with $d$ columns. Three statements hold.

1. Every real matrix with the same locations and signs of entries as $M_U$ has column rank $d$.
2. Over the ternary field $M_U$ has nullity at least two. Every nonzero order-$`d`$ minor of the literal integer matrix is divisible by nine, and its integer cokernel contains a subgroup isomorphic to $(\mathbb Z/3\mathbb Z)^2$.
3. The rows of $U$ include all four missing-layer types. For any prescribed distinct edges $h,k$ of a minimum graph, take $A,B$ to be any respective circulations with sole zeros $h,k$. Every such $U$ then contains **both** prescribed edges.

For the first claim suppose a sign-preserving real matrix has a nonzero kernel vector $v$. Give the columns in its support the signs of their coefficients. Every row touching these columns already has switched entries of both signs, since its real weighted sum is zero. At least one row is touched. The untouched rows admit a satisfying signing by minimality, and only use columns outside the support. Combining the two signings contradicts the choice of $U$.

For the second claim assign constant coefficients on the parts of each layer in the fixed order $A,B,C,D$. The relations $A+B-C=0$ and $A-B-D=0$ give two kernel vectors modulo three on the retained columns. They are independent even after restriction to the three columns of any one retained row. Indeed any two of the four distinct coefficient pairs $(1,1),(1,-1),(-1,0),(0,-1)$ are linearly independent in the ternary plane. The two divisibility conclusions follow from Smith normal form and the full rational column rank.

For the last claim freeze every piece of a given layer to the same switch. The four possible row types, up to multiplying a whole row by $-1$, are the rows of
```math
  \begin{pmatrix}
  0&1&1&-1
  \\ 1&0&1&1
  \\ 1&-1&0&-1
  \\ 1&1&-1&0
  \end{pmatrix}.
```
Any two rows overlap on two columns and agree in sign on one of these and disagree on the other. Whole-layer signs making a chosen type fail consequently make all other types pass. This proves that $U$ contains every type. Circulations with distinct sole zeros have nowhere-zero ordered pair, so the specialization to $h,k$ follows. In its directed graph the arc from $C$ to $D'$ occurs only at $k$. Before any color reversals every directed cycle must traverse that single arc. Deleting the arc leaves only paths of length at most two, of the form $D'\to B\to C$. Thus the common strongly connected component of the triple at $h$ consists of the two ends of the arc at $k$ and exactly the $B$ parts adjacent along two-arc return paths between those ends. In particular the $C,D$ parts at $h$ must also contain $k$, and the $B$ part at $h$ meets both a missing-$`C`$ and a missing-$`D`$ edge on those return paths. The containment of both marks in the sum and difference is also visible in the [earlier two-support switching test](SWITCHING-TWO-PUNCTURE-FLOWS-ON-THEIR-COMMON-EDGES.md#two-private-zeros-force-two-rigid-physical-blocks).

If $|U|=d$, the number of perfect matchings in the bipartite incidence graph of rows and columns is a positive multiple of nine. In this square case all nonzero terms in the determinant expansion have the same sign. Otherwise make the entries of one perfect matching large while keeping every other entry of magnitude one. Its term dominates for sufficiently large magnitude. Doing this for matchings of opposite determinant signs and interpolating in the same sign pattern would give a singular real matrix, contradicting the first claim. The literal entries have magnitude one on this incidence graph, hence the absolute determinant counts its perfect matchings. [Helton, Klep and Gomez on sign patterns and determinant terms](https://igorklep.codeberg.page/files/HeltonKlepGomez-21Mar09.pdf).

In particular, any two-coordinate flow and conserving partitions for which every nonzero square minor of the physical matrix avoids divisibility by nine yield an original nowhere-zero three-flow. More generally one may discard any freely satisfiable rows by the real-kernel argument before testing the remaining matrix. Four-edge-connectivity supplies the initial pair. It remains open whether one can always choose the pair and partitions so that all rows can be satisfied. [Exact checks of the cut test and the minimal obstruction](verify_four_layer_ternary_cuts.py).
