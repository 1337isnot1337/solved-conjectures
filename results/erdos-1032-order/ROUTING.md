# Implementing the color conditions with graph edges

This is the second part of the [proof](PROOF.md). We construct a single finite simple graph for each choice of the parameters. In particular, the choices of active copy, array and address are made by a coloring of that graph.

## Section 1. A finite table of allowed colors

We use a standard property of direct powers of a triangle. Here is a proof to specify exactly which vertices can be assigned colors.

For a nonempty finite set $`S`$, let $`Q(S)`$ have as vertices all functions from $`S`$ to the three colors. Two functions are adjacent when they differ everywhere. The three constant functions form a triangle. Normalize any proper three-coloring to give them their own colors.

**Table lemma.** Every normalized coloring evaluates all functions at one common point of $`S`$.

Identify the colors with $`\mathbb Z/3\mathbb Z`$. Fix a color class and write $`f`$ for its indicator. For any function $`w`$ with no zero coordinates, $`x,x+w,x-w`$ form a triangle. Thus

```math
f(x)+f(x+w)+f(x-w)=1.
```

Let $`M`$ average translations by such $`w`$. Averaging the identity gives $`M(f-1/3)=-(f-1/3)/2`$. In one coordinate the averaging operator fixes constants and multiplies mean-zero functions by $`-1/2`$. Products of basis functions from the separate coordinates form a basis, with eigenvalue $`(-1/2)^j`$ when $`j`$ factors have mean zero and the rest are constant. Only $`j=1`$ contributes. Thus $`f`$ is a constant plus a sum of functions of single coordinates.

At most one summand can vary. Otherwise choose two positive increases, one in each of two coordinates, keeping the others fixed. Each increase of a zero-one function must be one, so their sum is impossible. The average of $`f`$ is $`1/3`$ and it therefore specifies one value of one coordinate. Two classes specifying different coordinates would meet. Normalization now gives the lemma.

If $`\pi:S'\to S`$ is onto, the functions $`f\circ\pi`$ give an induced copy of $`Q(S)`$ in $`Q(S')`$. We can glue such graphs by identifying just that copy. Evaluations agree there exactly when their chosen points agree under $`\pi`$, since all functions are available. Conversely compatible evaluations give a proper coloring of the union.

### The choices used here

Start with the table on four points specifying the active copy. For each copy attach a table refining these points. Replace the point where this copy is active by the finite list of possible choices of destination array and ordinary or special mode. Leave the other three points single. The list is fixed independently of the sizes, since the number of array types is fixed. The array for adjusting the order has one choice and each square array has one. Each control array has two.

For each binary digit needed in this copy attach a further table to this last one. Give each active point two lifts recording the value of that digit and leave the other points single. Use separate tables for different digits, identified only along the previous table. We thus have arbitrary independent digits when active. Outside the active role every vertex belonging to these tables has a prescribed color for each of the three other roles. In particular we can use a control whose value is **any specified function** of role, finite array choice and at most one specified digit. Values for the three inactive roles can be prescribed independently.

All vertices of all the tables are controls. The four-point table is common to the copies. Other controls belong to the copy to which their table was attached. We may use any vertex of the common table in any copy. All uses refer to the very same vertex when the functions have been identified. No edges other than the table edges are added between controls.

## Section 2. Forcing a selected output

For each copy and each destination array in the next copy, construct two sets of outputs for the left side and two for the right. Each output is a separate vertex. Connect it to the ordinary positions it addresses as specified in [Sections 4 and 5](PROOF.md#section-4-blocks-and-addresses). For example a left output of a square array is adjacent to all vertices at its position in its row. On shortened rows take the image of the position. There are no edges of this kind to controls.

### First output on a side

Write $`z=a`$ for the left side and $`z=b`$ for the right side. The normal output is $`c`$ and the selected output is $`z`$. Let $`w`$ be the third color. Take a full binary tree with one leaf per nominal address on that side. The number is a power of two. Its leaves are the first outputs. Subdivide every tree edge once. We call the original vertices nodes and the new vertices subdivision vertices. Use these edges to controls.

- Each node is adjacent to a control of active color $`w`$, so it can take only $`c,z`$. Pin the root with one further neighbor. In the active role the root must be $`z`$ if this array is chosen and $`c`$ otherwise. The further neighbor takes the other of these two colors.
- At depth $`k`$ the two child edges are labeled zero and one. The subdivision vertex on such an edge has a control neighbor of active color $`w`$ when its label matches digit $`k`$ of the address, and $`c`$ otherwise. A matching edge therefore requires equal node colors, since the intervening vertex must also use $`c,z`$. On a nonmatching edge that vertex can use $`w`$ between **any** two node colors.

The chosen path propagates the root color to the selected leaf. Conversely the remaining leaves may independently be given either value. Indeed keeping only matching edges among the original tree edges partitions the nodes into paths, each ending at just one leaf. Give every path the value of its last leaf. On matching edges use the other node color at the subdivision vertex, and on all nonmatching edges use $`w`$. This also explains why several nominal positions in a shortened row can be given the selected value together.

An address in a square array concatenates row bits with left position bits or column bits with right position bits. Use independent strings on the two sides. In a control array use the **same block bits** in both trees, followed by independent position bits. In a special choice the ordinary left leaves can all take $`a`$, since the left root has that value. In the last array the left bits select the row and nominal position, while the right bits select just a position. Digits for an unchosen array can take any values, since its roots and leaves can all use $`c`$.

### Second output on a side

These are individual vertices with two control neighbors each. When active the controls use the two colors other than the prescribed output, forcing the second entry of the relevant pattern. It is $`b`$ for left destinations and $`a`$ for right destinations, except that the right second output for the selected special control array is $`c`$. This prescription does not depend on the position.

For each set of first outputs or second outputs for one array and side, call the set together with its tree, if present, a **family**. There are a fixed finite number of families, even as the trees grow. Their noncontrol vertices are all distinct. A tree node has a fixed excluded color $`w`$ in role $`A`$. A subdivision vertex has a single excluded color that is a function of just the corresponding digit, with possibilities in $`\{w,c\}`$. Each second output has a fixed color that it avoids throughout role $`A`$, since it takes at most two values. In each case call one such excluded color the vertex's $`d`$ and fix a two-element set $`D`$ containing all its possible values. For nodes use the same set within a tree, and for subdivision vertices use $`\{w,c\}`$.

These prescriptions use just the tables in Section 1. In particular no table with an entire address as its set of columns is needed.

## Section 3. The three other roles

Fix a family. All destinations of its outputs have the same side and array type. We prescribe colors separately in each role. The freedom to specify the color of every control neighbor in each inactive role independently follows from Section 1. In a tree all nodes, including the root and leaves, are treated alike for the following prescriptions. For a family of second outputs treat those outputs as nodes without subdivision vertices.

**Role $`T`$.** The next copy is in role $`I`$. Let $`v`$ be the fixed color of the addressed side there. Name the two other colors $`u,t`$ in either order. Give the nodes default color $`u`$ and the subdivision vertices default color $`v`$. All control neighbors of nodes take $`v`$ and all control neighbors of subdivision vertices take $`u`$. This includes the extra neighbors at the root and at the second outputs. Any independent set of these nodes and subdivision vertices may change to $`t`$ without a conflict. In particular, every output still avoids $`v`$.

**Role $`P`$.** The next copy is in role $`A`$. Specify a two-element set $`J`$ of available colors for each output in this family.

- For a left destination in a square array take $`J=D`$ of the destination. For a right destination take any $`J`$ containing the color outside that $`D`$.
- For other destinations take any fixed two-element set. Make the choices identical for the two output families going to the same side of the same array.

Write $`p`$ for the color outside $`J`$. Give subdivision vertices color $`p`$, and give all nodes colors in $`J`$, independently. Give the nodes' control neighbors color $`p`$ and the subdivision vertices' control neighbors any color in $`J`$. Thus the required freedom at the outputs holds even after accounting for the internal edges.

**Role $`I`$.** The next copy is in role $`P`$. When the destination is the left side of a square array, give every node the color excluded on that side in role $`P`$. For the right side choose any color other than its prescribed color. At a destination in another kind of array, avoid the prescribed fixed color of its ordinary vertices on that side. In all cases use the same color at every node of the family. Give the subdivision vertices any one different color. Give each control neighbor a color different from the vertex it constrains.

We now know the square array required by each vertex of the family. Its default and exception in role $`T`$ determine $`a,c`$ and hence $`b`$. Its color in role $`I`$ determines $`i_L`$ and we choose any other $`i_R`$. Its permitted colors in role $`P`$ are contained in a fixed pair, namely $`J`$ for nodes and any pair containing the chosen color for subdivision vertices. The remaining color determines the right color in that role. Finally use its set $`D`$ from Section 2. Take these choices uniform for nodes of a family and uniform for subdivision vertices of a family.

There is no recursion in this assignment. The destination list already has one array for each tuple. The family that sends to a given destination is now itself placed according to its own tuple, which can differ from that of its destination. The choices also specify every edge to a control. For example, the neighbor of a subdivision vertex is the table vertex with the specified digit-dependent active value and the three specified inactive values. A single table vertex can be reused wherever its function agrees. Coincident edges, if any, count just once.

## Section 4. Accounting for controls

Let $`m=2^h`$, let $`s`$ be the smallest power of two with $`s^2\ge h`$, and set

```math
K=C s^2,\qquad r=F s
```

with fixed powers of two $`C,F`$ to be chosen. The largest number of leaves in a tree is at most

```math
m \max\{K,r,s^2\}.
```

Each copy needs only $`O(h)`$ independent digits. For example take two strings of $`2h`$ bits each in each copy. For all sufficiently large $`h`$ these suffice for any array. In a control array take the block number from the first string and use it on both sides, with separate bits for the positions. In other arrays the two strings may be read independently. The choice of which digits a tree reads is fixed for that tree.

The sizes of the tables for a single digit are bounded by an absolute constant. Indeed the size of the finite list of arrays and modes is independent of $`h,C,F`$, and the block number is encoded by **digits**, not added to the finite list. Thus a constant $`C_1`$ independent of $`C,F`$ bounds the number of control vertices in one copy, including the common table, by $`C_1 h`$. Choose $`C\ge C_1`$. Every control can be assigned to a block in the array for its triple of colors in roles $`T,I,P`$, one control per block. In each copy assign the common controls as well. Fill unused control slots by repeating an appropriate common control. Such a control always exists because the common table contains every function on the four choices of active copy. For each triple, its values at the three corresponding inactive choices can be prescribed arbitrarily.

Every control therefore has at least $`m`$ distinct marked neighbors. Each extra occurrence of a control uses a different right side. All the incident edges in a slot can be selected by the special mode for that triple.

## Section 5. Fitting the trees into the arrays

It remains to place the vertices of the output families. Every one must occupy a left position of its type. We must also obtain agreement of the excluded colors at occupied positions with the same row and index in a square array in role $`A`$.

For each tree keep the nodes of each depth together as a batch, and separately keep the subdivision vertices at that depth **of each child label** together. The latter distinction ensures that the active excluded color is identical throughout the batch, even though it may depend on a digit. For a family of second outputs take one batch. All vertices of a batch have the same type and the same expression for their excluded color $`d`$.

There are at most $`C_2 h`$ batches in a copy for large $`h`$, since the number of trees is fixed and each has depth at most $`2h`$. The total number of vertices of the families in a copy is at most

```math
C_3 m(K+r+s^2).
```

Indeed each full binary tree with $`q`$ leaves has $`2q-1`$ nodes and $`2q-2`$ subdivision vertices. The number of families is independent of $`C,F,h`$, so $`C_2,C_3`$ can be absolute constants.

In each square array distribute the batches of its type as follows.

1. A batch of size at least $`m/r`$ uses its own rows, filling at most $`\lceil\text{size}/(mr)\rceil`$ rows. A row has $`r`$ blocks with $`m`$ positions each. There are only $`O(\log h)`$ such batches in total. For each tree the level sizes are powers of two growing geometrically up to at most $`m\max\{K,r,s^2\}`$, and there are at most three batches at a level. The implied constant may depend on the fixed $`C,F`$. All occupied positions of one such row use the same expression for $`d`$.
2. For the smaller batches, place up to $`r`$ batches per new row, one batch per block. Give them disjoint position sets within the row. Their combined size is at most $`m`$, so no index in this row is occupied by family vertices in two different blocks.

The number of rows needed in any one array is at most

```math
\frac{C_3(K+r+s^2)}{r}+O(\log h)
+\frac{C_2 h}{r}+1.
```

Choose $`F`$ large enough that $`F^2\gt 2(C_3(C+1)+C_2)`$. Since $`s^2\ge h`$, this bound is at most $`r=Fs`$ for all sufficiently large $`h`$. Fill every unoccupied position with a new vertex.

Within each block that has any family vertices, there is a single batch. Use its excluded color for $`d_B`$. For an empty block choose any element of the type's set $`D`$. The two placement rules give exactly the agreement required in [the proof](PROOF.md#section-4-blocks-and-addresses). All filler positions, including the entire right sides, now exist and the arrows can be drawn.

## Section 6. Vertex count and completeness

There are four copies and a constant number of arrays per copy. A square array contributes $`2mr^2`$ vertices. A control array contributes $`2mK`$ ordinary vertices, and all controls together cost $`O(h)`$. An array used for the order adjustment contributes at most $`2ms^2`$ vertices. The output families are already included in the square arrays. Thus the total is $`O(mh)`$ as required.

For precision, the entire edge set consists of the edges of the control tables, the complete bipartite blocks including the control occurrences, the subdivided tree edges, the stated edges to controls, and the two incoming output edges per nominal ordinary position. In particular there are no extra vertices between a leaf and a destination. The four local colorings and the [check around the cycle](PROOF.md#section-6-closing-the-cycle-of-color-conditions) cover all of these edges.

[Main proof](PROOF.md) · [Verification and prior work](REVIEW.md) · [Overview](README.md)
