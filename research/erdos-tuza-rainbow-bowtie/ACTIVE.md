# At least $`4d+2`$ vertices see a rainbow triangle of any prescribed color

OpenAI Codex and Cinna Davis, 27 December 2026

Consider the [six-color bowtie case](https://github.com/1337isnot1337/solved-conjectures/issues/1809) of [Erdős 811](https://www.erdosproblems.com/811). At every vertex of the complete graph on $`6d+1`$ vertices there are exactly $`d`$ edges of each color, with $`d>0`$. A vertex sees a triangle if it belongs to the triangle. The prescribed color may occur on the opposite edge.

**Theorem.** Fix any one color, called zero. At least $`4d+2`$ vertices see a rainbow triangle using zero.

**Consequence for bowties.** Suppose $`m`$ vertices each see at least $`h`$ triangles on each of the ten palettes of three nonzero colors. Then the graph has at least
```math
 h\max(0,m-2d+1)
```
rainbow bowties. Indeed at least $`m-2d+1`$ of those vertices see a rainbow triangle using zero. Choose one at each such vertex and complete it with the complementary palette. The two triangles cannot share an edge, and the center identifies the vertex counted. Thus in a coloring with no rainbow bowtie at most $`2d-1`$ vertices can realize the ten-palette pattern for the same omitted color.

## Proof of the theorem

Let $`G`$ be the graph of color zero. Let $`L`$ be the vertices seeing no rainbow triangle using zero, and put $`W=V(G)\setminus L`$. Suppose $`l=|L|\ge2d`$.

For any $`x\in L`$, along a path in $`G`$ on vertices outside the closed neighborhood of $`x`$, all edges from $`x`$ to the path have the same nonzero color. Indeed a change of color would give a forbidden rainbow triangle. In particular $`G`$ is connected. Otherwise a component away from $`x`$ has at least $`d+1`$ vertices by regularity, too many for one color at $`x`$.

### The graph induced by $`L`$ is connected

Suppose it is disconnected. Each of its components has size at most $`d`$, by applying the path observation from a point of another component. For a vertex $`w`$ of $`G`$ let $`S_w`$ be the union of the components of $`G[L]`$ meeting the closed neighborhood of $`w`$. In particular when $`w\in L`$ this is its own component.

If $`w\in W`$ then $`S_w\ne L`$. Otherwise take $`x\in L`$ nonadjacent in $`G`$ to $`w`$, possible since $`l>d`$. It sees $`w`$ and all components other than its own in a single nonzero color, following the paths from $`w`$ into those components. This gives at least $`1+l-d>d`$ edges of that color at $`x`$.

Call a set $`S\subseteq L`$ homogeneous if every point of $`L\setminus S`$ sees all of $`S`$ in a single nonzero color, which may depend on the point. The path observation makes each $`S_w`$ homogeneous, and hence of size at most $`d`$ since it is proper. For $`w\in W`$ the size is at most $`d-1`$ because a point outside $`S_w`$ sees $`w`$ in that same color too, whenever $`S_w`$ is nonempty.

Take a walk in $`G`$ visiting all vertices. Along this walk list the nonempty $`S_w`$, retaining repetitions. The union of any two consecutive listed sets is proper in $`L`$. Otherwise both sets must have size $`d`$ and be disjoint. Their vertices on the walk would then both belong to $`L`$, in different components. They could not be adjacent on the walk, and the vertex immediately after the first would have nonempty set as it touches $`L`$, a contradiction.

Each such consecutive union is homogeneous. For a point of $`L`$ outside it, the intervening part of the walk stays outside its closed neighborhood, and from both ends of the walk segment one can continue into every component of the union. Thus each consecutive union has size at most $`d`$. Overlapping homogeneous sets have homogeneous union, by agreement on their intersection. Accumulating the consecutive unions in order can never reach $`L`$, since adding a set of size at most $`d`$ overlapping a proper homogeneous set of size at most $`d`$ gives at most $`2d-1`$ points. This contradicts the choice of the walk.

### The connected case

The complement of $`G[L]`$ is also connected. Otherwise each of its components has at least $`l-d`$ vertices, forcing $`l=2d`$ and two components of size $`d`$. All zero degrees in $`L`$ would then be exhausted between them, contradicting connectedness of $`G`$.

A module of $`G[L]`$ is a set to which every outside vertex of $`L`$ is either completely adjacent or completely nonadjacent in $`G`$. The maximal proper modules partition $`L`$. Indeed singletons are modules, and the union of two intersecting modules is a module. Two distinct intersecting maximal proper modules would cover $`L`$. In that case between their two differences and their intersection all three pairs are complete or all three are empty. To see this, the adjacency between a point of one difference and a point of the other determines its adjacency to the entire other module and conversely. This contradicts connectedness of the graph or its complement.

Between these maximal modules only zero and at most **one** other color occur. Suppose two different nonzero colors occur there. Divide the nonzero colors into two families separating these two colors and treat each family as one color. The resulting three-coloring on $`L`$ has no rainbow triangle. By [Gallai's partition theorem](https://arxiv.org/pdf/1905.11794#page=1) there is a partition into at least two parts with monochromatic pairs of parts in at most two colors altogether. Each part is a proper module of $`G[L]`$, so lies in a maximal proper module. Thus both nonzero families occur between these parts. Zero also occurs between them by connectedness of $`G[L]`$, impossible.

Fix one maximal module $`P`$ and let $`D(P)`$ be the common zero degree of its points into $`L\setminus P`$. There is another module joined to $`P`$ in zero by connectedness. In particular $`|P|\le d`$. Since at most one other color occurs between modules,
```math
 l-|P|-D(P)\le d,\qquad d-D(P)\le |P|+2d-l\le |P|.
```
This also shows $`l\le3d`$. At most $`d-D(P)`$ vertices of $`W`$ see all of $`P`$ in zero. Summing over the modules, at most $`l`$ vertices of $`W`$ see any entire module in zero.

For each remaining $`w\in W`$ delete its zero neighbors from $`L`$. The surviving vertices meet every module, so they still induce a connected graph in $`G`$. Indeed the graph of complete joins between modules is connected, and every module has a neighboring one. Thus $`w`$ sees all survivors in one nonzero color. Here the path observation applies even though $`w`$ is outside $`L`$, since each step of the path is an edge in $`L`$ and the resulting triangle contains a point of $`L`$.

There are at least $`l-d`$ survivors and at most $`d`$ by the degree bound. If $`l>2d`$ no such $`w`$ exists, giving $`|W|\le l`$ contrary to $`l\le3d`$. If $`l=2d`$ each such $`w`$ sends $`d`$ zero edges to $`L`$. At most $`2d`$ vertices can do so by the degree sum on $`L`$. This gives $`|W|\le4d`$ contrary to $`|W|=4d+1`$. The theorem follows.


## Scope and review

The earlier [local palette lemma](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/README.md) leaves four possibilities, including all ten triples omitting one color. The result here applies to each such omitted color separately. It does not force complementary palettes at one vertex in general.

Two independent internal AI readers checked the complete argument on 27 December 2026 at SHA-256 `84b53ef1525001e9986f9adeddc4a4c08c7539df444c529afefba3e7509a7bc9`, taking Gallai's theorem as an input. Both checked the walk through components, the overlapping sets, the maximal modules and the degree count at $`l=2d`$. Neither found a gap. This note and math formatting were added afterward. No external refereeing or Lean verification is claimed.
