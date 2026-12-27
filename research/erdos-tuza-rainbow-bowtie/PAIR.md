# A sparse pair of colors forces order $`d^3`$ rainbow bowties

OpenAI Codex and Cinna Davis, 27 December 2026

In the [bowtie case of Erdős 811](https://www.erdosproblems.com/811), every vertex of a complete graph has degree $`d`$ in each of six colors. A rainbow bowtie is a pair of triangles sharing one vertex and using six different colors. The host has $`6d+1`$ vertices and $`d`$ is even.

**Theorem.** There is an absolute $`c>0`$ such that, for all sufficiently large $`d`$, either every pair of distinct colors occurs together in at least $`cd^3`$ rainbow triangles or there are at least $`cd^3`$ rainbow bowties. The order in the second alternative is best possible.

The [argument for disjoint triangles](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-tuza-rainbow-triangles/palette-reduction.md) used a Gallai partition to rule out a bounded vertex cover for all the triangles using a fixed pair. Here we allow even a growing number of such triangles, up to a small constant times the total number of triangles. This is a necessary density condition for a counterexample to the [bowtie question](https://github.com/1337isnot1337/solved-conjectures/issues/1809), which remains open.

## Three regions

If the theorem fails, take a sequence with $`o(d^3)`$ bowties and $`o(d^3)`$ rainbow triangles using the pair $`a,b`$. Denote the four other colors collectively by $`F`$. Take a six-color graphon limit with total mass six, as in the [cut argument](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md#marking-one-error-at-a-time). Every color has degree one. Conditional on points, colors on different unordered pairs are independent. We work up to null sets.

The following facts hold in this limit.

* There is no rainbow triangle in the three-color grouping $`a,b,F`$.
* At almost every point the palettes of rainbow triangles occurring there with positive density include no complementary pair. Indeed the product of the two rooted densities integrates to zero by the bowtie bound.
* At almost every point every color belongs to at least one such palette, including occurrences on opposite edges. This follows from the uniform quadratic lower bound of the [sparse color theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dced04a4f750797cbae888a889c171d97fa05ef0/research/erdos-tuza-rainbow-bowtie/SPARSE.md). To pass to the limit, integrate the rooted densities over any subset. Cut convergence gives convergence of those integrals by the usual triangle count with one vertex restricted. Thus a uniform lower bound passes to almost every point.

We claim that there are three regions of mass two, with $`a,b`$ inside and $`F`$ between. We include the limiting version of the Gallai argument since the extra vertex in the finite proof is lost here.

Sample $`6s`$ points independently with their edges. Almost surely the grouping is a Gallai coloring. With probability tending to one as $`s`$ tends to infinity the grouped degrees are $`s+o(s),s+o(s),4s+o(s)`$ uniformly, by binomial concentration and a union bound. Use [Gallai's partition theorem, Lemma 1.3](https://users.renyi.hu/~pach/publications/gallaicoloring031113.pdf#page=3). Between its parts at most two colors occur, and each interface is monochromatic.

Some interface uses $`F`$, since otherwise every part has size at least $`4s-o(s)`$. Say $`a`$ is absent from the interfaces, allowing $`b`$ as the other interface color. Each part has size at least $`s-o(s)`$, so the $`b`$ interfaces form a matching. Merge its pairs. Each merged pair has size at most $`2s+o(s)`$ by the $`b`$ degrees, so at least two blocks remain. All interfaces now use $`F`$, so every block has at least $`2s-o(s)`$ vertices. There are at most three blocks.

If only two remain, apply Gallai's theorem within the larger block of size $`m\ge3s`$. If $`F`$ is absent between the new parts, each part has size at least $`m-2s-o(s)`$ and at most $`s+o(s)`$ by its interfaces. Thus there must be three parts. Two interfaces of the same color meet at a part, exceeding the degree bound for that color. So $`F`$ occurs, and the matching merger again gives at least two blocks inside this one. There are now exactly three blocks overall, each of size $`2s+o(s)`$.

Consequently the union of $`a,b`$ differs on only $`o(s^2)`$ edges from three disjoint cliques in the sample. The probability that three fixed sampled points induce a two-edge path in this union is zero, by exchangeability and passage to the limit. In the graphon, for almost every point the support of its $`a,b`$ neighborhood is therefore a clique of this union. Indeed, if two members fail to be joined with positive probability on a positive measure set, a sampled path results. Such a clique has mass at most two by degree and the support has mass at least two. Equality forces the union to have probability one inside the clique and zero to the outside. Repeating on the remainder gives the three claimed regions.

## Each region consists of two cliques

Fix a typical $`x`$ in one region. On the two other regions $`Y,Z`$ mark points by their $`F`$ color to $`x`$. A fractional row is sampled by adjoining an independent uniform coordinate to each point, leaving the ordinary edge distributions unchanged. Let $`t_i`$ be the mass of mark $`i`$ in $`Y`$, so its mass in $`Z`$ is $`1-t_i`$. The marks have total mass two in either region.

If $`i,j`$ occur in one region and the complementary two marks $`k,l`$ occur together in either region, every interface between $`i,j`$ there and between $`k,l`$ there must have the same single color in $`\{a,b\}`$. Otherwise the two complementary palettes occur through $`x`$. This applies to all positive-mass occurrences of both pairs.

* If all four marks occur in one region, each of the three perfect matchings of the marks thus has a single color. They cannot all have the same color, since some mark class has mass less than one and its points would exceed degree one in that color. The two matchings of the majority color form a four-cycle. They force a complete bipartite graph of that color between two sets of total mass two. Each has mass one by degree, so the other color fills the two sets internally. Each mark has mass strictly less than one, hence the other region uses all four marks too and has the same structure.
* If both regions use three marks, $`Y`$ has one full mark $`i`$ of mass one and two partial marks $`j,k`$. Then $`Z`$ has the remaining full mark $`l`$ and partial marks $`j,k`$. The $`ij`$ and $`ik`$ interfaces are monochromatic and agree respectively with $`kl`$ and $`jl`$ in $`Z`$. They cannot have different colors, since then the two partial classes in $`Y`$ would exhaust different colors on $`i`$, leaving no possible edge between them. Again each region splits into two unit cliques, with the other color between.
* Otherwise there are two full marks in each region, complementary to the two in the other region. The same conclusion follows directly.

These splits hold on the original spaces as well. For example, a point's neighborhood in the clique color agrees with its whole unit clique. It depends only on the original point, so its copies with different extra coordinates must lie in the same clique almost surely. The clique color is intrinsic, since its graph has triangles and the other color is bipartite. The two regions opposite each typical point have the same clique color. Varying the starting region, all three regions therefore have the same clique color. Rename it $`a`$, with $`b`$ between the two cliques in each region.

## Matching the four outside colors

Fix one unit clique $`X`$. The four cliques in the other two regions will be called $`Y_0,Y_1,Z_0,Z_1`$. For $`x\in X`$, its row gives a doubly stochastic matrix of masses of the four colors of $`F`$ on these four cliques. Choose a perfect matching in the positive support, giving one distinct color to each destination. Such a matching exists by the row and column sums.

Call a row mixed if it uses two or more colors on some destination. Suppose $`x`$ has a mixed row. Two colors used at the same destination give a palette with $`a`$ at $`x`$. In particular the two colors assigned by the matching to $`Y_0,Y_1`$ cannot occur together at any one destination, since the matched pair at $`Z_0,Z_1`$ gives the complementary palette with $`b`$. The same holds with $`Y,Z`$ exchanged. Thus any mixed destination has exactly two colors, one from each matched pair.

Say these two colors are $`i,k`$ on $`Y_0`$, with $`i`$ matched there and $`k`$ matched to $`Z_0`$, renumbering if needed. Let $`j,l`$ be matched to $`Y_1,Z_1`$. At $`x`$ we obtain $`b`$ with each of $`ij,kj,kl`$. Since $`k`$ is used on $`Y_0`$, its mass on $`Z_0`$ is less than one. Some additional color is used there. It cannot be $`l`$ by the matched pairs, or $`j`$ since $`jl`$ with $`b`$ would contradict $`ik`$ with $`a`$. Hence $`i`$ occurs on $`Z_0`$ and gives $`il`$ with $`b`$ as well. We have shown that the only possible pairs with $`a`$ at $`x`$ are the two parts of
```math
H=\{\,\{i,k\},\{j,l\}\,\}.
```
The row on each destination uses just one side of $`H`$, and it is mixed on destinations in both outside regions.

Every nonconstant interface between two unit cliques in different regions uses exactly two colors. Indeed one endpoint clique has a positive mass of mixed rows on this interface. Otherwise rows and columns are both almost everywhere constant individually, forcing constancy of the interface by independence of the two points. Fix a typical mixed row there, using $`i,k`$. An additional color on a positive mass of the interface would join this row to other rows of its own clique in a triangle with $`a`$ and a pair outside $`H`$, impossible. This uses that the two colors of the mixed row exhaust the destination and at least one has positive overlap with the additional color on other rows.

Call the partition into the two interface colors and their complement its type. A nonconstant interface incident with $`X`$ gives its two colors together with $`a`$ at almost every $`x\in X`$. A mixed row on this interface uses the opposite clique. A constant row there uses a different row of its own clique and a point with a different interface color. In particular, if $`X`$ has a positive mass of mixed rows, all its nonconstant interfaces have a single type by the argument at a mixed point.

Every clique has at least one nonconstant interface, since a point in a clique with none could see no rainbow triangle involving $`a`$. In fact, for such a point a triangle using $`a`$ either uses two points of one clique or lies in one region, and in both cases has a repeated color.

Suppose $`X`$ has two different types. Almost all its rows are then single permutations. Each such permutation groups the four colors into pairs according to the two outside regions. Its grouping cannot be an incident type, since it gives $`b`$ with both grouped pairs, contradicting the palette with $`a`$ supplied by that interface. There are only three partitions into pairs, so the grouping is fixed and equal to the third one. Two rows differing on a destination there must interchange the pairs assigned to the two regions, since the colors of a nonconstant interface are in different pairs of this fixed grouping.

Choose two such permutations of positive mass. They differ at all four destinations. The interfaces to $`Y_0,Y_1`$ therefore have complementary two-color sets and the same type. Likewise the interfaces to $`Z_0,Z_1`$ have one common type, different from that on the $`Y`$ side. Each destination has mixed rows towards $`X`$, since it sees both permutations. Thus each $`Y`$ clique has a nonconstant interface to some $`Z`$ clique by the mixed row argument. Its type would have to agree with both different types, a contradiction.

## Recovering the cut

Write $`H_X`$ for the unique type at $`X`$. For each of its two pairs the destinations carrying that pair are fixed across all rows of $`X`$, since every interface is constant or uses only one of the pairs. Exactly one destination in each outside region carries each pair. To see this, take the matching of a typical row. Its grouping by regions cannot equal $`H_X`$, by the same contradiction using $`a`$ and $`b`$. Thus each region gets one color from each pair.

Form a graph on the six unit cliques by the nonconstant interfaces. Every clique is joined to a clique in each other region. Indeed, if two colors occur on an interface, each has mass strictly between zero and one on it, averaged over the two cliques. Both colors must also occur on the other destination carrying their pair to supply the unit degrees. This destination is in the other region.

Types agree along edges. If this graph is disconnected, it consists of two triangles, each meeting all three regions. In each triangle both interfaces at any clique use the same pair, by the preceding degree argument. Call the pair on the first triangle $`P`$ and on the second $`Q`$. At a clique in the first triangle, the two outside interfaces to the second triangle use both colors of $`F\setminus P`$. At their other ends they use only colors of $`F\setminus Q`$. Thus $`P=Q`$. In every case there is a single partition $`H`$ for the six cliques.

Distinguish one of its pairs. Between any two regions mark a clique pair by a bit, one if it uses the distinguished pair and zero otherwise. Each two-by-two bit table is a checkerboard by the row and column property. Thus with arbitrary initial names $`0,1`$ for the cliques in each region, the bit between cliques $`i,j`$ of regions $`A,B`$ is
```math
 i+j+s_{AB}\pmod 2 .
```
Interchanging the two pairs of $`H`$ if necessary makes the sum of the three $`s_{AB}`$ even. Now $`s_{AB}=u_A+u_B`$ modulo two for three bits $`u_A`$. Partition the vertices by the corrected bit $`i+u_A`$ in their own region. The crossing colors are exactly $`b`$ and the distinguished pair, the internal ones $`a`$ and the other pair.

This graphon prescription gives cuts with $`o(d^2)`$ total errors in the sequence by cut convergence. One can transfer the limiting sides by independently assigning each whole vertex according to the proportion of its interval on each side. The expected normalized error tends to zero. The [total cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dced04a4f750797cbae888a889c171d97fa05ef0/research/erdos-tuza-rainbow-bowtie/TOTAL.md) now contradicts $`o(d^3)`$ bowties.

## Sharpness

In the [twelve-part construction](https://github.com/1337isnot1337/solved-conjectures/blob/ace22284880e081a7144d639c091ae85a6a9dfaf/research/erdos-tuza-rainbow-bowtie/TWELVE.md) there are $`O(d^3)`$ bowties. In the original table, colors 3 and 4 both preserve the group index, with 4 inside a side and 3 between sides. A triangle using both colors must stay in one index and cannot be rainbow. Only $`O(d)`$ edges are exceptional, so only $`O(d^2)`$ rainbow triangles use this pair after the construction.

## Review

Two independent internal AI readers checked the written argument on 27 December 2026 at SHA-256 `b1d068426c97b99dbab37ed78ba7c838b8eac0ba1d8d660a29f08ea9fa3d199a`. Both reported no gap, conditional on the cited inputs. Their readings covered the Gallai refinement, the full and partial mark classes, agreement of types, parity correction and the cut transfer. One also checked sharpness against the earlier construction. This record and display formatting followed review. This is a written proof relying on the earlier computer-assisted results. No external refereeing or Lean verification is claimed.

The [earlier pair-abundance result for six-cycles](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-pyber-tuza-rainbow-six-cycle/ALL-PAIR-ABUNDANCE.md) treats colorings without a rainbow six-cycle. The argument here uses sparse bowties and the two earlier bowtie theorems in place of the zero-cycle assumption.
