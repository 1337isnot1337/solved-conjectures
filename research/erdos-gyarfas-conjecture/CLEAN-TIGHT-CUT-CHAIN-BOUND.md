# Clean tight-cut chains have at most sixteen original vertices

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** This strengthens the [clean two-cap classification](CLEAN-TWO-CAP-BRACES.md) in the four-isolated-center branch. Direct self-audit only; neither independent review nor a resolution. No priority claim.

Use the multigraph retract $B$ of the original matching-covered component $K$, with the parallel copies retained. Assume that $K$ has no 4- or 8-cycle, and every conformal cycle in $K$ has length two modulo four. Consider any strictly nested sequence of nontrivial tight shores of $B$ whose consecutive difference intervals contain no cluster roots and, after capping and simplifying, are braces. Call these *clean* intervals. Then the total number of ordinary original vertices in the consecutive clean intervals is at most sixteen. This is a bound on a chain of clean factors in an unrestricted-size graph, not a search up to a target graph order.

## 1. Thin factors and their direction

The preceding classification gives either an alternating six- or ten-rim with two caps, or a four-vertex simplified brace (a square) with just two ordinary vertices. In the latter case there are two possibilities, by the colors of the caps.

- In a **same-color thin factor** the two ordinary vertices are of the other color, have no internal edge, and each sends at least one of its three edges to each capped shore. The shared cut sizes are therefore 2 and 4, 3 and 3, or 4 and 2. There is no cap-to-cap edge and no edge bypasses the interval.
- In an **opposite-color thin factor** each ordinary vertex sends two edges to its respective capped shore and the two ordinary vertices are adjacent. Their internal edge has no duplicate because they are unchanged ordinary vertices. The cap-to-cap side of the square has $p$ copies, all representing edges that bypass the interval. The two cuts have the same size $p+2$ with $1\le p\le3$. On a run of these factors, orient all crossing edges from earlier to later: at each factor two incoming edges meet one ordinary vertex, and the other ordinary vertex sends two forward; the orientation of the color pair relative to the order stays the same.

## 2. Rims cannot occur next to any other clean factor

A rim is not adjacent to a thin factor. At a six-rim shared cut of size three, some ordinary vertex in the thin factor receives two edges from the rim. At a ten-rim only an opposite-color thin factor can meet its size-five cut, and one of its ordinary vertices again receives two rim edges. These joins form a two-edge return outside the rim between two different same-color rim vertices. In the six-rim there is a two-edge path between them in the rim, giving a square. In the ten-rim they are either adjacent in the five-position attachment group (two-edge rim path, giving a square) or nonadjacent (six-edge rim path, giving an 8-cycle). This does not use any bypass edges.

Two neighboring six-rims give the 8-cycle in the preceding note. Two neighboring ten-rims also fail: if their identification fails to preserve attachment adjacency, use the preceding ordinary 8-cycle. Otherwise choose a pair adjacent in both rims, and use the short two-edge return in the left rim and the long eight-edge return in the right. Together with the two joining edges these form a simple **12-cycle**. It is conformal: the first rim complement is a seven-vertex path, whose two endpoints are neighbors of its outer cap; match one endpoint to that cap and pair the other six consecutively. The second rim complement is a singleton matched to its outer cap. This gives a matching on the interval minus the cycle, with both outer cap edges chosen. In the real graph extend independently to the exterior shores using a matching containing each chosen edge, available by matching coveredness and tightness. There is no edge joining the two exterior shores since such an edge would bypass a rim. The resulting matching on $B$ minus the cycle lifts through all contracted clusters to $K$ minus the cycle. Its length twelve contradicts the conformal cycle assumption. Hence a clean run containing a rim consists of that single rim, with at most ten ordinary vertices.

## 3. Same-color thin factors and boundary changes

Two same-color thin factors sharing a size-four cut would have two vertices each, each with two edges across. Simplicity of these original edges forces the complete bipartite square there, a contradiction. If they share a size-two cut, they must each have size four on their other side; therefore neither has a third same-color thin neighbor there. Accordingly any run of at least three consecutive same-color thin factors uses only internal cuts of size three. Label the two vertices in block $i$ as $a_i$ and $b_i$, with $a_i$ having two edges to the left and one to the right. Thus $b_i$ has one to the left and two to the right. The simple three-edge adjacency between two consecutive blocks is forced: $a_i$ joins $a_{i+1}$, and $b_i$ joins both $a_{i+1}$ and $b_{i+1}$. Five such blocks would give the 8-cycle
```math
a_2,\ a_3,\ a_4,\ a_5,\ b_4,\ b_3,\ b_2,\ b_1,\ a_2 .
```


At a boundary from a same-color thin factor to an opposite-color thin factor, call the two exits of the former $u,v$ and the input and output vertices of the latter $b,a$. The two incoming edges at $b$ must be from $u$ and $v$, because repeated edges are forbidden and no edges bypass the same-color factor. Now the active edges past the opposite-color factor are the two from $a$ and at least one leftover from $u,v$. All three possible source pairs among $u,v,a$ already have the common neighbor $b$. A second opposite-color factor would join two of these sources to a common new vertex, forming a square. A next same-color thin factor must route the two edges from $a$ to distinct vertices; some leftover edge from $u$ or $v$ then shares one of those recipients, also making a square. By reversal, whenever both types occur, the only possible opposite-color factors in this run are its two terminal factors. With at most four same-color factors this gives at most six thin factors altogether.

## 4. Pure opposite-color runs

For a run of pure opposite-color factors all cuts have one fixed size $d$ in 3, 4, 5. Model the active crossing edges as $d$ stubs with named sources. At the beginning represent each entering stub by a separate external label, even if several could come from one real vertex. These labels participate in incidence choices but not in the recorded graph; thus the starting model relaxes all exterior constraints and cannot manufacture a cycle that touches the exterior.

At the next factor choose two stubs with different sources and join their sources to its input vertex if they are internal. The new input and output vertices are joined by their internal factor edge. The output source creates two new stubs; the unused $d-2$ remain active. No actual run is lost by this procedure: the cuts stay consistently oriented, same-source internal repeats would violate simplicity, and treating the initial labels as distinct only relaxes the constraints. Edges beyond the end of the run are irrelevant.

When both chosen sources are internal, the only new cycles at that step go through the new input and both chosen edges: the new output is still a leaf in the built graph. Thus 4- and 8-cycles arise precisely when the source vertices have a simple path of length two or six in the preceding graph. The [exact replay](verify_clean_thin_runs.py) explores these choices with full original-vertex adjacency. The surviving prefix counts, starting at length zero and ending at the first empty level, are:

- Width 3: 1, 3, 3, 0.
- Width 4: 1, 6, 18, 30, 24, 12, 0.
- Width 5: 1, 10, 60, 240, 690, 1440, 1680, 360, 60, 0.

So a pure run has at most eight factors, or sixteen original vertices. Together with the rim and mixed cases this proves the bound. The remaining obstruction is that branching factors, or factors containing affected vertices, are not controlled by this argument.
