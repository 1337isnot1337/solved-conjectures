# Few other-color sockets bound a triangle-tree shore at three-edge connectivity

Let $`S`$ be a shore with a spanning triangle-tree $`T`$ in a globally vertex-minimum simple quintic counterexample. Its ordinary exterior $`X=G-S`$ is assumed three-edge-connected; it may have arbitrarily many cuts of width three. Fix one proper color $`i`$ of $`T`$. If at most $`b`$ exterior sockets belong to the other two colors, **the order of $`S`$ is bounded by a function of $`b`$ alone**. This extends the [four-edge-connected complement bound](TWENTY-TWO-VERTICES-IN-A-TRIANGLE-TREE-SHORE-WITH-FOUR-EDGE-CONNECTED-COMPLEMENT.md) to a class of exteriors having genuine minimum three-cuts. All socket counts use the original physical edges, allowing multiple sockets at one site.

## Five nested face cuts test all three residues

Use the [exact triangle-coordinate response](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md). Each face $`f`$ of $`T`$ labels one edge of the tree $`D_i`$ joining a color-$`i`$ site to an opposite edge. Deleting it partitions the color-$`i`$ sites. Whenever both sides have positive socket load, choose a potential $`\psi_f`$ which takes values zero and one on the two sides, in either specified order, and satisfies $`B^{\mathsf T}\psi_f=\pm e_f`$. Indeed a solution with right side $`e_f`$ exists by column independence of the triangle matrix $`B`$. The alternating face path between any two sites of color $`i`$ shows that the solution is constant on either side and takes different values across the edge. A translation and a possible negation normalize it. In any missed demand $`d=Bz`$, the scalar $`\psi_f\cdot d`$ is zero at a covered face and nonzero at an uncovered face.

Take nested edge cuts of $`D_i`$ and orient their color-$`i`$ site sets increasingly as $`A_j`$. Use the normalization $`\psi_j=1`$ on $`A_j`$ and zero on the other sites of color $`i`$. Suppose five anchors $`a<b'<c<d<e`$ in this order have the same covered status and agree on the values of their potentials at every other-color socket. Assume each of the four successive color-$`i`$ differences contains at least four sockets and at least four sockets lie outside all four differences. The letters in this test index anchors.

Replace the shore by five independent cap sites, one for each difference and one for all remaining sockets. Join difference sites one and three by an edge, and sites two and four by another. In any exterior flow of the replacement, the four successive sums are $`t,s,-t,-s`$ for $`t,s\in\{1,-1\}`$. The values of the five potential moments therefore differ from one common constant by

```math
0,\quad t,\quad t+s,\quad s,\quad0 .
```

The contribution of every other-color socket is constant across the five moments. The displayed values visit all three residues for either relative sign. Hence the five moments can neither all vanish nor all avoid zero. The exterior demand is realized in the original shore by the exact response theorem. This reduction needs only $`|S|>5`$.

If the replacement were four-edge-connected, its flow would contradict minimum order. A cut keeping $`X`$ intact pays at least four boundary edges per cap on the other side. A cut splitting $`X`$ pays at least three there. At width below four it is exactly an ordinary three-cut and crosses no other edge. In particular each socket block is intact and the added edges keep blocks one and three together, and two and four together. Each shore of an ordinary three-cut has an original socket by four-edge connectivity of $`G`$. Orienting the terminal split away from the residual block, the three possible traces are the first and third differences, the second and fourth differences, or the union of all four.

## Forty anchors are impossible

All ordinary three-cuts in $`X`$ are compatible. Indeed two crossing minimum cuts of width three force all four corner widths to equal three by the two cut-sum inequalities. Both diagonals of the four corners are empty, and comparing the corner widths and the two cuts then forces one of those cuts to have even width. Rooting the cuts away from a fixed ordinary site therefore gives a laminar family. [Minimum-cut argument](EQUIPARTITIONS-FORCED-BY-SPLITTING-OFF-AN-EVEN-BOUNDARY.md#joining-one-set-of-sockets).

Suppose there are forty potential anchors of the same status and other-color data, separated by at least four sockets per gap and with four sockets outside the entire strip. Fix a color-$`i`$ representative from each of the 39 gaps and one original socket outside, rooting at that outside socket's ordinary end. If the reserved sockets are of several colors any of them suffices. Native three-cut traces on the 39 gap labels are laminar, even when some labels share their ordinary owner. A laminar family on 39 labels has at most $`2\cdot39-1=77`$ distinct nonempty sets, as can be seen by adding the singletons and organizing the family by inclusion.

Every choice of five anchors requires a trace as in the preceding test. On the gap labels the last possibility is one contiguous interval, fixing the first and last chosen anchors and covering at most $`\binom{38}{3}`$ choices. Either of the first two possibilities gives two separated nonempty intervals. Their four endpoints fix four of the chosen anchors, covering at most 40 choices for either possibility. Since $`\binom{40}{5}/\binom{38}{3}=78`$ and $`80<\binom{38}{3}`$, the 77 available traces cannot cover the choices. This excludes forty such anchors.

## A linear bound in the other-color socket count

Write $`b`$ for the number of other-color sockets, $`d_i`$ for the color-$`i`$ socket load, and $`J=30000`$. An explicit bound is

```math
d_i\le 6(b+1)(J+1)(1+4^{J+2}).
```

For each other-color socket at a vertex $`v`$, mark a color-$`i`$ neighbor $`r(v)`$ in $`T`$. Such neighbors exist since every edge and site is in a face. If there are no such marks, mark an arbitrary color-$`i`$ site. The number $`q`$ of distinct marks is at most $`b+1`$.

For a face $`f`$, let $`r_f`$ be its color-$`i`$ site. On each component of $`D_i-r_f`$, all other-color socket owners whose chosen neighbors lie in that component see a single affine function of their proper color, valued in $`\mathbb F_3`$. To see this, every face except $`f`$ has zero sum of its three potential values. On three proper colors identified with $`\mathbb F_3`$, these values specify an affine function because their sum is zero. Two faces sharing an edge agree on two colors and specify the same function. Around a color-$`i`$ site distinct from $`r_f`$ the incident triangles are connected through shared edges, since its link in a triangle-tree is a tree. Across an opposite-edge node of $`D_i`$, all incident faces share that edge. These propagation steps connect the faces through all of the selected neighbors in one component. Every edge from a socket owner to its selected neighbor is in one such face.

In $`D_i`$, take the minimal subtree spanning the positive color-$`i`$ sites and the marks. Suppress its unmarked zero-load degree-two nodes and call the result $`R`$. If $`d_i=0`$ the bound holds directly. Every site has socket load at most three, and $`R`$ has maximum degree at most four. Indeed, a site of $`T`$ is in $`\deg_T(v)-1\le4`$ faces, and an opposite edge is in at most four faces because its endpoints have degree at most five. Each edge of $`R`$ is represented by a path in $`D_i`$ on which any face-edge gives the same split of retained marks and positive sites.

Let $`K`$ be the minimal subtree of $`R`$ joining its marks. Marked nodes and branching nodes of $`K`$ together number at most $`2q`$, because every leaf of $`K`$ is marked. They divide $`K`$ into at most $`2q-1`$ segments. Consider either one segment, or a path into an attached component of $`R-K`$ starting from its attachment and ending at a leaf. For consecutive edges along either path, the intervening node contributes at least one new color-$`i`$ socket to the growing side. Indeed, an unmarked zero-load internal node of $`R`$ has degree at least three. Its off-path branch contains no mark and must contain a positive site by minimality of $`R`$. Other internal nodes of these paths already have positive load.

Away from the ends of a segment, deleting the red site $`r_f`$ of any original face-edge selected on the segment leaves the marks in two fixed groups, the two segment directions. On a hanging path they form just one group on the attachment side. This follows by lifting the path from $`R`$ to $`D_i`$ and using the absence of off-path marks. Each nonempty group lies in a single component of $`D_i-r_f`$. Consequently at most two affine functions determine all the other-color values of a normalized potential, for a total of at most $`2\cdot9^2=162`$ possibilities including the covered status. The two groups are indexed by the fixed path directions.

If a segment or hanging path has at least $`J`$ edges, discard its first and last five edges and select every fourth remaining edge. For each select one representative original face-edge. Their growing sides form nested anchors, with at least four color-$`i`$ sockets between consecutive anchors, and at least four outside the whole strip. Discarding the end edges also keeps every selected $`r_f`$ away from ends and attachments. There are more than $`40\cdot162`$ anchors. Forty have the same status and other-color data, contradicting the trace count.

Thus $`K`$ has at most $`2q(J+1)`$ nodes. At most four off-tree components attach per node, each of depth at most $`J`$ and order at most $`4^{J+1}`$. Multiplying the resulting order bound for $`R`$ by three gives the displayed load bound. Finally, the physical socket count satisfies $`p=d_i+b\ge |S|/2+7`$ by the [face-disjoint chord bound](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md). Thus the order of the shore is at most linear in $`b+1`$. This leaves the regime of unbounded socket loads spread across different proper colors.

[Exact checks of anchor traces, affine propagation and routed chord systems](verify_three_cut_triangle_tree_anchors.py).
