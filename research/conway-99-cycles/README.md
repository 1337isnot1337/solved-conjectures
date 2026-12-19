# Pentagons and hexagons through the same path

Research for [Conway's 99-graph problem, #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352). **Existence remains open in this work.** The two local formulas below explain why some joint integer tests still admit the prism-free count assignment. The graphs counted are induced and unoriented. No automorphism assumption is made.

Work in a strongly regular graph with parameters $(n,k,1,2)$. The target has $(n,k)=(99,14)$. A **tip** of an edge is its unique common neighbor. Around each vertex its neighbors are paired by a matching, so the mate of a neighbor is the tip of the corresponding edge.

## 1. The two count formulas

Fix a nonedge $xy$ with common neighbors $a,b$. They are nonadjacent, as otherwise they share two neighbors on an edge. Delete $a,b$ from the two neighborhoods to give disjoint sets $X,Y$ of size $k-2$. Let $F$ consist of the edges between these sets. The four mates of $a,b$ at $x,y$ are called special. They have degree one in $F$ and everyone else has degree two. Indeed, count common neighbors with the other root and subtract those already provided by $a,b$. Thus $F$ has $L=2k-6$ edges. No edge joins two specials associated with the same common neighbor since its neighborhood induces a matching.

Each edge $e=uw$ of $F$, with $u$ in $X$, specifies an induced path $x,u,w,y$. Use the following integers.

* $p_e$ counts its special endpoints in $F$.
* $h_e$ is one if neither endpoint is special and their mates within $X,Y$ are joined, zero otherwise.
* $l_e$ counts other edges meeting $e$ in $F$ whose far endpoint is special.

**Path formula.** The numbers of pentagons and hexagons containing that path are respectively

```math
C_e=2-p_e,\qquad H_e=L-9+4p_e+h_e+l_e.
```

For a pentagon one can close through $a$ or $b$, losing a choice for each special endpoint. To form a hexagon one needs a second edge of $F$, with no repeated endpoint, mate adjacency or extra cross edge. Starting with $L$ choices, discard the following.

1. The original edge and those meeting it cost $3-p_e$.
2. The edges incident to an internal mate cost $4-2p_e-h_e$. These are new exclusions, since two mates already have their common neighbor at the root.
3. The edges causing a cross chord cost $2-p_e-l_e$. Each other edge meeting $e$ gives one continuation at its far end unless that end is special. The two continuations cannot coincide since a four-cycle in $F$ gives two points in one wing three common neighbors including its root. A continuation cannot use a forbidden mate either, since the two mates would share another neighbor.

This proves the formula. At the target the constant term is 13. In particular a path with two, one or zero pentagon completions has respectively 13–16, 17–18 or 21 hexagon completions.

For the second formula put $B=2k^2-21k+55$. Let $t$ count the edges of $F$ joining two specials, and $q$ count the unordered pairs of disjoint triangles whose two cross edges leave $x,y$ unmatched. Thus $2q$ is the sum of $h_e$. Let $s_a$ count pentagons $x,a,y,w,u$ where the tip of $uw$ sees $a$. Define $s_b$ analogously.

**Nonedge formula.** The number of hexagons in which $x,y$ are opposite is $B-t+q$. The number containing $x,a,y$ in succession is $B-t+s_a$. Here $B=153$ at the target.

For opposite vertices sum $H_e$ and halve. The sums of $p_e,l_e$ are $4,4-2t$, since for the latter each special contributes once unless its only neighbor is also special.

For consecutive $x,a,y$ write the cycle as $x,a,y,w,v,u$. Delete the special associated with $a$ in each wing. Among the remaining $(k-3)^2$ choices of $u,w$ discard $L-2$ adjacent pairs. Each remaining pair has two choices for $v$ before excluding chords to $x,y,a$.

Write $t_1$ for the indicator that the special of $b$ at $x$ sees the special of $a$ at $y$, and $t_2=t-t_1$. There are $2(k-4)+t_1$ choices with a chord to $x$. In fact, for the $k-4$ ordinary choices of $u$, its mate supplies $v$ with two choices for $w$, losing exactly $1-t_1$ choices to the deleted special in $Y$. The special of $b$ at $x$ supplies $v=b$ once. All counted pairs are nonadjacent by uniqueness of the triangle on $uv$. The analogous count for $y$ has $t_2$, with one overlap at $b$.

There are $k-4-s_a$ choices with a chord to $a$, disjoint from both previous sets. Take any neighbor $v$ of $a$ other than $x,y$ and their mates there. Its other common neighbors with $x$ and $y$, besides $a$, supply unique $u,w$ in the two reduced wings. Neither can be $b$ since $a,b$ already have both common neighbors. The choices that give adjacent $u,w$ correspond exactly to the $s_a$ marked pentagons. Thus the count is

```math
2((k-3)^2-(L-2))-4(k-4)-t+1-(k-4-s_a)=B-t+s_a.
```

## 2. The overlap along three edges

Write $P$ for the number of triangular prisms. Put $D$ equal to the number of the following configurations. At a point $o$ choose two of its matched pairs $r,r'$ and $s,s'$. The other common neighbors of $r,s$ and of $r',s'$ are opposite corners of the corresponding four-point cell. Count that diagonal once if its corners are adjacent, and test the other diagonal as well. This is the cell-diagonal statistic in the [source comparison](SOURCES.md).

Let $I$ count pairs of one pentagon and one hexagon whose common vertices induce a three-edge path. Let $J$ count those with an additional edge between the vertices outside this path, one in the pentagon and two in the hexagon. At the target,

```math
I=2\,278\,584-84P-4D,\qquad J=266\,112+48P+8D.
```

For each nonedge write $d_2$ for the number of path components of $F$ of length two and $d_3$ for the number of length-three components whose two end specials correspond to the same common neighbor. Then

```math
\sum d_2=\sum d_3=2D.
```

Indeed a length-two component between the two specials at $x$ has its middle point in $Y$. That point and $y$ form a diagonal at $x$. Each such diagonal occurs with either corner chosen as $y$. For a length-three component with both ends associated with $a$, pair $x,y$ with their mates $x',y'$ at $a$. Its internal points are the other common neighbors of $x',y$ and of $x,y'$. Their adjacency is a diagonal at $a$. Conversely the two label pairs for the opposite diagonal, $x,y$ and $x',y'$, give the two choices of nonedge. The claimed edges are components since the endpoints are special and the two interior degrees are exhausted.

Now $I$ counts the products $C_e H_e$. The fifth point cannot belong to the hexagon, since that would give a chord. For a fixed nonedge the sums of $p_e^2$ and $p_e l_e$ are respectively $4+2t$ and $2d_2$. Therefore the contribution to $I$ is

```math
2(L-9)(L-2)+24+4q-12t-2d_2.
```

To count $J$, mark the *second* edge of the hexagon in $F$ with one of its special endpoints. This chooses the fifth point of the pentagon, subject to its not being blocked at the first edge. Initially the count is $\sum_e p_e H_e$. For either $a$ or $b$ the two incident specials specify different edges of $F$, one at each wing. These edges can be used together except when their two other endpoints are adjacent, precisely the length-three exception counted by $d_3$. There is no internal mate conflict because special points have no mates inside their wings. Subtract $4-2d_3$ to remove blocked choices, allowing both orders. Thus the contribution to $J$ is

```math
4L-24+8t+2d_2+2d_3.
```

Each prism supplies six incidences to $\sum t$, two diagonals for each of three squares. Each square has two directions for joining the triangles on opposite edges, giving either a prism or a pair counted by $\sum q$. Thus with $N=n(n-1-k)/2$ nonedges one has $\sum q=N-3P$. Summing proves the claimed formulas, and the nonedge formula gives the known hexagon count $`213\,444-3P`$.

As a check on the meaning of $D$, call an edge of a pentagon marked when its tip sees the opposite vertex. Two nonconsecutive marks would supply two extra common neighbors of one diagonal. Their tips would be distinct, since a vertex cannot see three consecutive points of a pentagon. This violates the common-neighbor count. Two consecutive marks give exactly a cell diagonal at their shared vertex, and each such diagonal gives two pentagons by choosing the neighbors of the shared vertex on different axes. Concretely, if the diagonal joins corners labelled $rs$ and $r's'$, use labels $r,s'$ or $s,r'$ on the pentagon.

## 3. Checks and scope

The global formulas alone lose the path information. The two possible induced graphs on a union counted by $I$ have seven vertices. With no cross edge there are two choices for the pentagon, with a cross edge only one. At the [Davis prism-free order-ten point](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/research/grids-and-triangles/triangle_projector_order_ten.md), the counts of these two types (262, 291) are 1,004,778 and 268,056. Type 307 has count 243, giving $D=243$. Hence $`I=2\,277\,612`$ and $`J=268\,056`$, in agreement with direct substitution. The [moment check](MOMENTS.md) keeps more local information. The [pentagon extension](PENTAGONS.md) excludes particular eleven-vertex assignments and links one extremal configuration to a 22-point coclique.

The [integer contact inequality](INTEGER.md) rejects the archived count assignment using 23 counts through order ten. A change of 25 minimum-degree-three-or-higher counts at order ten passes this inequality, the opposite-edge test and all 48 archived cuts while preserving every count through order nine.

The [dense ten-set bound](JOINT.md) tests joint contacts at pentagon–hexagon overlaps. The [two-root packing inequality](CROSS.md) shows that even when each of two roots admits its own integral packing, the two can require incompatible uses of the same eleven-vertex counts. A separate [triangle transport identity](PARITY.md) fixes the product of the permutation signs around all triangles. See the [source notes](SOURCES.md).

Run `python3 check.py` for the nine-vertex rook control. To check all eight 243-vertex examples, pass the original [Djematene supplementary ZIP](https://zenodo.org/records/25077279/files/srg243_eight_supplement.zip) as its sole argument. The checker validates the parameters on every pair and counts all path completions directly. The numerical checks concern actual controls with degrees 4 and 22. There is no claimed example of degree 14.

The argument is a research note without independent mathematical review or formal verification.
