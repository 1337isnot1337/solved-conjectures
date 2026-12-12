# A simultaneous private-flow span can miss every full row

There are arbitrarily large connected simple bipartite cubic graphs admitting a simultaneous choice of one five-circulation with a unique zero at each edge whose linear span contains no nowhere-zero flow. On the basic torus example the entire space of null-homologous flows is spanned by private witnesses, and adding any direction of nonzero period gives a nowhere-zero row. This example also separates the behaviors of different four-socket sectors.

## All periods of the eleven-cycle triangulation

Take the third power $`T`$ of the eleven-cycle, with sites the integers modulo eleven and edges oriented from $`i`$ to $`i+1,i+2,i+3`$. Use the triangles $`(i,i+1,i+3)`$ and $`(i,i+2,i+3)`$, oriented oppositely. This is the triangular lattice on the square grid with one consistent diagonal, quotiented by the kernel of $`(j,k)\mapsto j+2k\pmod{11}`$. Its cellular torus dual $`Q`$ is connected, simple and bipartite cubic with 22 vertices and 33 edges. Write $`A_i,B_i`$ for the two faces based at $`i`$. The neighbors of $`A_i`$ are $`B_i,B_{i+1},B_{i-2}`$. The six nonzero ordered differences among the offsets are distinct modulo eleven, excluding four-cycles. The six triangles around a primal vertex form a dual six-cycle. Thus the dual has girth six. Orienting dual currents by the primal edge signs identifies conservation with the cocycle equation at each triangle. The primal graph occurs in Thomassen's classification of the 6-critical toroidal graphs. [Thomassen, Theorem 12.1](https://www.sciencedirect.com/science/article/pii/S0095895696917220/pdf).

Write the three edge increments as $`x_i,y_i,z_i`$. Conservation gives $`z_i=x_i+y_{i+1}=y_i+x_{i+2}`$. Thus $`y_i-x_i-x_{i+1}`$ is constant, say $`d`$, and
```math
  y_i=x_i+x_{i+1}+d,\qquad z_i=x_i+x_{i+1}+x_{i+2}+d,
  \qquad a=\sum_i x_i.
```
Every choice of the eleven $`x_i`$ and of $`d`$ gives a physical circulation. The neutral space $`W`$ with $`a=d=0`$ consists exactly of ordinary vertex-potential differences on $`T`$: integrate the unit steps around the cycle and use $`d=0`$ for the two others. Hence $`W`$ has codimension two, and $`(a,d)`$ are coordinates on homology. There is no nowhere-zero point of $`W`$, since no five colors cover eleven sites of independence number two. Three independent sites would have three cyclic gaps of length at least four.

The following private potentials have their only monochromatic edges respectively at $`(0,1),(0,2),(0,3)`$. Translate them cyclically to witness every edge.
```text
00123041234
01023140234
01203140234
```
The rotations of the first string alone have rank ten after taking differences, as checked in the verifier. Thus the simultaneous choice of 33 witnesses spans exactly $`W`$.

Every one of the other 24 period classes contains a nowhere-zero flow. For $`d=0`$ and $`a\ne0`$ take $`x_i=a`$ throughout. For $`d\ne0`$ scale to $`d=1`$. Start with all entries one and change any $`k=0,1,2,3`$ of positions $`0,3,6`$ to four. The modified sites are cyclically separated by at least three. Neither a consecutive pair nor a triple sums to four, and the totals are $`1,4,2,0`$. For total three take all entries four and change the same three positions to two; again the pair and triple sums avoid four. This proves the one-direction escape from $`W`$.

For a neutral private potential normalize the endpoints of its monochromatic edge to zero and read the two third vertices of the incident triangles. Their values determine the spoke amplitudes up to fixed orientation signs. At lengths one and two all sixteen ordered pairs occur. At length three only the twelve unequal pairs occur. The third vertices are adjacent, and all twelve are realized. In fact on $`z_0=0`$ at arbitrary period the spoke coordinates $`x_0,y_0`$ obey $`y_0-x_0-d=x_1\ne0`$. Thus a single equal-pair witness at a length-three edge certifies escape from $`W`$ and supplies a nowhere-zero row together with the displayed neutral family. All private rows collectively span the entire physical cycle space: a private witness occurs in each of the 25 periods at each edge. [Exact private sectors, periods and rank](verify_private_torus_periods.py).

## Unbounded connected graphs

Take a connected simple six-edge-critical graph $`H`$: it is six-chromatic and deleting any edge permits five colors. The join of a triangle and an odd cycle gives arbitrarily large examples. Deleting an edge within a part saves one color there. For a deleted cross edge use the same color only at its ends, two colors on the other triangle sites and two other colors on the remaining path. Thus each chosen edge can be made the unique monochromatic edge of a five-color potential.

Index copies of $`Q`$ by the edges of $`H`$ in any order, and connect them in a path by cubic vertex sums. At each join remove a cap vertex from each copy and join the three pairs of incident half-edges. In an interior copy use the two triangles of the first orientation based at 0 and 5; their three primal vertex sets are disjoint. After removing their interiors, the torus is a connected surface with boundary, so the remaining faces are connected across shared edges. This also holds for an end copy with one removed face. Every new wire has distinct endpoints and no two connect the same pair, since the original cap neighbors are distinct. The resulting graph is connected, simple and cubic. Bipartitions of copies can be reversed successively to give a bipartition of the whole graph. It is bridgeless since a regular bipartite graph is a union of perfect matchings and every edge here lies on an alternating cycle.

Restrict the joint locally conserving assignments by the following linear equations. For some potential $`c:V(H)\to\mathbb F_5`$, the copy indexed by the oriented edge $`ij`$ must have period $`(c_j-c_i,0)`$. Require opposite outward currents at the paired incidences of every join. The resulting physical flows form a linear subspace by linearity of the local conditions, matching and projection. Every potential on $`H`$ has a monochromatic edge. A nowhere-zero global row would therefore restrict to a nowhere-zero local row in a neutral copy, impossible.

At any nonzero $`a`$ the class $`(a,0)`$ supports two cap extensions at any cap of the first orientation. Every nonzero triple summing to zero occurs with all edges nonzero. Every triple with exactly one zero and sum zero also occurs with that edge the only zero of the copy. The finite transfer below checks both assertions at $`a=1`$; scaling and cyclic translation cover the remaining choices.

For a prescribed interior edge use its copy as root and take a controller potential whose sole monochromatic edge indexes that copy. Give the neutral root a row with precisely the chosen zero. Proceed outwards. Each adjacent copy receives only one prescribed cap, and its actual outgoing cap is passed to the next copy. For a prescribed joined wire, take either adjacent copy as neutral root and place its sole zero on the corresponding old cap edge. The nonneutral neighbor accepts the one-zero triple and has its only zero on the very same physical wire. The profile at each other join is nonzero. This gives private rows at every physical edge in one subspace with no nowhere-zero point, whereas the bipartite graph itself has a three-edge coloring and hence a five-flow. The long assemblies have cyclic cuts of width three. Their order grows with the number of controller edges. This establishes a limitation for arbitrary selected private witnesses and leaves the high-connectivity case open.

## Reproducing the cap check

For each $`(a,d)`$ build the eleven $`x_i`$ sequentially. A new choice completes its unit edge and the pair and triple ending there when enough coordinates have appeared. Stop a prefix after two different edges vanish. Choose the final entry by the total $`a`$ and check all wrapped pairs and triples directly. This exhausts the nowhere-zero and single-zero rows. At $`(1,0)`$ there are exactly 529 nowhere-zero rows, and each of the 24 full or single-zero cap triples occurs with the required support. At $`(0,0)`$ the private counts for a fixed edge of each length are 360, 288 and 168 respectively. [Reproducible integer checks](verify_private_torus_periods.py).
