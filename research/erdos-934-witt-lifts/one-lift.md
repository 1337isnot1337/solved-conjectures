# A single exact lift of the truncated Witt graph would suffice

Research note for <https://github.com/1337isnot1337/solved-conjectures/issues/1357>, 27 December 2026. OpenAI Codex and Cinna Davis.

In Kumar, Mohar and Pragada, Problem 1.12, <https://arxiv.org/pdf/2607.02698v1#page=4>, the proposed eventual upper bound is $`h_3(d)\le(253/225)d^3`$. The threshold $`h_3(d)`$ is one more than the maximum number of edges of a simple graph of maximum degree at most $`d`$ whose line graph has diameter at most three.

**Theorem.** Suppose a nonempty graph $`G`$ with line diameter at most three maps locally surjectively to the truncated Witt graph $`W`$, has maximum degree $`d>15`$ and attains $`(253/225)d^3`$ edges. Then there are such graphs for arbitrarily large maximum degrees. In particular this would disprove Problem 1.12.

This reduces the exact question *within this class* to excluding equality already at every degree above 15. The reduction needs neither a prime-power assumption on $`d-1`$ nor the stronger requirement that every two points in one fiber have a common neighbor. No example above 15 is established here.

## Directions at a middle vertex

Write $`N(z)`$ for the neighborhood of $`z`$. Let $`G`$ be any finite simple $`d`$-regular graph with line diameter at most three. For a prime power $`q`$ suppose that at each vertex $`z`$ we have a surjection
```math
c_z:N(z)\longrightarrow \mathbb P^1(\mathbb F_q)
```
such that whenever distinct $`x,y`$ have a common neighbor, some common neighbor $`z`$ satisfies $`c_z(x)\ne c_z(y)`$. The two directions assigned to an edge at its two ends need not agree.

Then for every $`k\ge1`$, putting $`A=q^k`$, there is a graph of degree $`Ad`$ and line diameter at most three with $`A^3|E(G)|`$ edges. Use the construction at <https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/EXACT.md> with the specified directions. In detail, take the ring $`R=\mathbb F_q[t]/(t^k)`$ and replace each vertex $`z`$ by a fiber $`R^2`$. For an incidence with neighbor $`x`$, choose a linear coordinate system over $`\mathbb F_q`$ in which $`c_z(x)`$ has second coordinate zero. Extend the same change of coordinates to $`R`$. For the two cells of a base edge, with local coordinates $`(u,v)`$ and $`(w,s)`$, join points when
```math
v+s=tuw .
```
Each point has $`A`$ neighbors across that edge, giving the claimed counts.

If $`x,y`$ have a common neighbor and are distinct, choose a middle vertex with different assigned directions. For any two points above $`x,y`$ the two equations for a common neighbor over that middle vertex are linear with determinant nonzero modulo $`t`$, hence invertible over $`R`$. Within one fiber, take the lowest coefficient at which the two points differ. Surjectivity gives an incidence pointing along the nonzero difference of those coefficient vectors. In its coordinates $`\Delta u`$ is $`t^j`$ times a unit and $`\Delta v`$ belongs to $`t^{j+1}R`$ for the index $`j`$ of that coefficient. Solve $`t\Delta u\,w=\Delta v`$, then set $`s`$ using either point.

This handles two edges over the same base edge by taking their endpoints on one side, and edges over distinct base edges sharing a vertex by using the other two ends. For disjoint base edges, some pair of endpoints is at distance one or two. In the first case extend the joining edge by one of the base edges to obtain endpoints linked by a two-edge path. In every case the lifted edges have endpoints at distance at most two. Thus the line diameter is at most three.

## Finding the surjections

Suppose $`G`$ is obtained from a simple $`b`$-regular graph, $`b\ge 1`$, by replacing vertices by $`a^2`$ points and edges by arbitrary $`a`$-regular bipartite graphs on the corresponding fibers. Assume $`a>1`$. Thus $`d=ba`$. There are no other edges. In a neighborhood $`N(z)`$ allow a pair $`x,y`$ to be matched if it has a common neighbor other than $`z`$.

A maximal matching in this auxiliary graph leaves at most $`a+1`$ points unmatched. Indeed, for each unmatched $`x`$ the $`a-1`$ other neighbors of $`x`$ in the fiber of $`z`$ form a set in that fiber minus $`z`$. All these sets are pairwise disjoint by maximality, and $`(a^2-1)/(a-1)=a+1`$. So at every $`z`$ fix exactly
```math
m=\left\lfloor\frac{(b-1)a}{2}\right\rfloor
```
disjoint allowed pairs, possible since $`\lceil(ba-a-1)/2\rceil=m`$.

We arrange that no pair $`x,y`$ is matched at all of its common neighbors while retaining at least $`\lfloor m/2\rfloor`$ pairs at each center. Consider only those unordered pairs currently matched at every common neighbor. Each such pair has at least two common neighbors by the eligibility rule. Assign each pair to one of these centers with capacity $`\lceil m/2\rceil`$ per center. This is possible by Hall's theorem on giving each center that many copies. Indeed any set of $`h`$ pairs has at least $`2h`$ incidences with their centers, and each center sees at most $`m`$ of those incidences. For $`m=0`$ no assignment is needed. Erase each assigned pair at its assigned center. This leaves at least $`\lfloor m/2\rfloor=\lfloor(b-1)a/4\rfloor`$ matches at every center.

For any prime power with
```math
d-\lfloor(b-1)a/4\rfloor\le q+1\le d,
```
retain just $`d-q-1`$ matches at each center, giving each remaining matched pair a common color and each singleton a separate color there. Exactly $`q+1`$ colors are used. A pair with a common neighbor has a center at which its members receive different colors, as required.

For $`b=15`$ and $`a\ge3`$ take a prime $`12a<q<72a/5`$ by Nagura's theorem, <https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_pdf#page=1>. It lies in the range since $`\lfloor14a/4\rfloor\ge3a`$ and $`72a/5<15a`$. For $`a=2`$ take $`q=29`$.

## The equality case over the Witt graph

The equality implication at <https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/WITT.md> supplies exactly the fiber sizes and regular bipartite graphs used here, with $`b=15`$ and integer $`a=d/15>1`$. The new graphs retain a locally surjective map by composition and preserve the cubic ratio. For the unbounded sequence $`D=dq^k`$ they have exactly $`(253/225)D^3`$ edges, so $`h_3(D)\ge(253/225)D^3+1`$. This proves the implication. The existence of the starting graph and the unrestricted upper bound remain open.

## A restriction on products of fields

The model in <https://github.com/1337isnot1337/solved-conjectures/blob/661c85990c65a8ed1a322d20094488560b1b6cbd/research/erdos-934-witt-lifts/product.md> has an upper bound on the multiplier for each fixed seed degree. That bound leaves the possibility of one such lift. We exclude $`a=32`$ in this model even allowing different points of a fiber to have no common neighbor.

### A local bound for products

Take a nonempty triangle-free simple $`b`$-regular base, $`b\ge3`$. The fiber $`V`$ at each vertex is an abelian group of order $`a^2`$. Each incident edge has affine coordinates $`U\times U`$ in this fiber, with $`U=R\times\prod_{k=1}^s F_k`$ of order $`a`$, $`R`$ abelian of order $`r`$, each $`F_k`$ a finite field. Across the edge the coordinates give the adjacency condition

```math
y+v=B(x,u)=(0,x_1u_1,\ldots,x_su_s).
```

There are separate coordinate choices at the ends of an edge with the same $`U`$ and factors. Each two-edge path through distinct base vertices must lift uniquely with arbitrary prescribed endpoints. For each incidence $`i`$ work on differences, with coordinates $`(x,y)`$ at $`i`$ and with subscript 0 for the $`R`$ component. The set of differences realized by two points with a common neighbor across $`i`$ is

```math
D_i=\{(x,y): y_0=0,\ x_k=0\Rightarrow y_k=0\text{ for }1\le k\le s\}
     =\bigcup_{u\in U}\{(x,B(x,u)):x\in U\}.
```

For given points the existence of such a common neighbor depends only on the difference. The groups in the union have order $`a`$. The unique path property gives $`D_i\cap D_j=\{0\}`$ when $`i\ne j`$. Indeed two common neighbors across different colors would give two lifts through this fiber.

**Lemma.** At any incidence with at least one field block, $`b-1\le sr`$.

Fix $`i`$ and for each $`j\ne i`$ choose one order-$`a`$ group $`P_j`$ in the union for $`D_j`$. Projection to $`y`$ in chart $`i`$ identifies $`P_j`$ with $`U`$, by its trivial intersection with the order-$`a`$ group $`y=0`$ in $`D_i`$. Write $`x=A_j y`$ there. For different $`j,l`$, the homomorphism $`A_j-A_l`$ is an isomorphism by disjointness off zero.

Set $`y_0=0`$. On field factors draw an arrow from $`k`$ to $`h`$ whenever the block $`y_k\mapsto x_h`$ of $`A_j`$ is nonzero. A shortest directed cycle, allowing a loop, would have no additional arrows among its vertices. Choose an input on each of its vertices with nonzero image at the next, and use zero elsewhere. The resulting point has $`x_k\ne0`$ whenever $`y_k\ne0`$, a nonzero element in $`P_j\cap D_i`$. Thus the directed graph is acyclic and has a source $`h`$. On $`P_j`$, $`x_h`$ depends only on $`y_0`$.

Assign each $`j`$ one such source. For a fixed source $`h`$, the maps $`R\to F_h`$ obtained this way have pairwise surjective differences, since $`A_j-A_l`$ is onto. Compose with a fixed nontrivial additive character of $`F_h`$. The resulting characters of $`R`$ are distinct, so there are at most $`r`$ assignments to $`h`$. Summing gives the lemma. This uses the same acyclicity principle as the product note, now on the restriction of one chart to a single group of the other color.

### Multiplier 32

**Proposition.** If $`b=15`$ and $`a=32`$, the product construction subject to unique lifts cannot have line diameter at most three.

The lemma requires $`14\le s\,32/(\prod_k |F_k|)\le 32s/2^s`$ at any nonsplit incidence. Hence the only possible lists are empty, one field of order two, or two fields of order two. For a difference outside every $`D_j`$ call the two points separated. A label $`y`$ in the following argument is the second coordinate of a difference at one end of a fixed edge.

Suppose that some incidence $`i`$ has two fields of order two. Put $`e_1=(0,1,0)`$ and $`e_2=(0,0,1)`$ in $`U`$. For $`j\ne i`$ let $`S_j(t)=\{x:(x,t)\in D_j\}`$. The order-$`32`$ groups of $`D_j`$ are graphs of homomorphisms on $`U`$ as above. Thus $`S_j(t)`$ is nonempty and

```math
S_j(e_1+e_2)\subseteq S_j(e_1)+S_j(e_2).
```

At $`t=e_1`$ there are just 16 positions outside $`D_i`$, since the first field component of $`x`$ must vanish. The same holds at $`e_2`$. The sets $`S_j(t)`$ are disjoint over the fourteen $`j`$. Therefore $`p_j=|S_j(e_1)|-1`$ and $`q_j=|S_j(e_2)|-1`$ are nonnegative with each sum at most two. Consequently

```math
\sum_{j\ne i}|S_j(e_1+e_2)|\le\sum_{j\ne i}(1+p_j)(1+q_j)
 \le 14+2+2+4=22.
```

At label $`e_1+e_2`$ only eight positions are in $`D_i`$, since both field inputs must be nonzero. At least two of the 32 positions are therefore separated differences. The same reasoning at the opposite incidence gives a separated difference with this same label.

Suppose separated differences $`(x,y)`$ and $`(u,y)`$ occur at opposite ends with the same label $`y`$. In these local affine charts take the two edges
```math
(0,-y)\sim(u,y),\qquad (x,0)\sim(0,0).
```
The differences of the first-side points and the second-side points are $`(x,y)`$ and $`(-u,-y)`$ respectively. Both are separated since each difference set is closed under negation. No pair on the same side has a common neighbor. No cross pair is adjacent since that would produce a same-side common neighbor. No cross pair has a common neighbor by triangle-freeness of the base. This contradicts line diameter three.

Thus throughout the graph every incidence has at most one binary field, or none. Choose any edge $`i`$ and fix $`t`$ in $`U`$ with nonzero zeroth component. In particular $`D_i`$ misses the entire slice of label $`t`$. Every $`D_j`$ for $`j\ne i`$ is a union of at most two graphs of homomorphisms in this chart, so at most 28 positions in the slice belong to them. This again gives separated differences with the same label on both sides, a contradiction.

The first-stage obstruction applies to any choice of the abelian null groups of the indicated orders. It does not rule out an unrestricted binary bilinear map, an arbitrary regular incidence graph at multiplier 32, or general graphs at the proposed threshold.

## A lift using a perfect matching and a finite field

Let $`Q\equiv3\bmod 4`$ be a prime power and $`b=(Q+1)/2`$. Let $`H`$ be any simple $`b`$-regular graph of line diameter at most three, with a perfect matching $`M`$. There is a replacement of each vertex by $`Q^2`$ points and each edge by a $`Q`$-regular incidence giving line diameter at most three and the same ratio of edges to degree cubed. This includes $`b=16`$ at $`Q=31`$ although $`b-1=15`$ is not a prime power. It does not include $`b=15`$.

In $`F=\mathbb F_Q`$ let $`C`$ be the nonzero squares. Then $`-C`$ consists of the nonsquares, because an element of order four cannot belong to $`F^\times`$. Put
```math
B=(C\times\{0\})\cup(\{0\}\times C)\cup\{(0,0)\}.
```
This set has $`Q`$ elements. Its difference set consists of the coordinate axes together with the nonzero vectors of nonsquare slope. Indeed $`C`$ and $`-C`$ partition the nonzero field elements, and differences across the two axes have one coordinate in each set. Conversely every point with this sign pattern is such a difference. Thus the nonzero vectors left over are exactly the punctured lines of the $`(Q-1)/2=b-1`$ square slopes.

Use the points of $`F^2`$ at each vertex. For an edge in $`M`$ put $`p\sim p'`$ when $`p+p'\in B`$. For the other $`b-1`$ incidences at a vertex, assign the square-slope directions in any order. For a nonmatching edge join each of the $`Q`$ lines of the assigned direction to a different parallel line of the assigned direction at the other end by a complete bipartite graph. Choices at opposite ends of edges are independent.

The neighborhood in a fiber across a matching edge is a translate of $`B`$, and a block across an ordinary edge is an affine line of the assigned slope. Any two blocks from different incidences meet in exactly one point. For an ordinary edge and a matching edge this follows because $`B`$ has size $`Q`$ and its differences avoid every nonzero vector of the ordinary direction. Each pair in a fiber belongs to a block of some incidence, by the partition of differences. As in <https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/EXACT.md> these properties give the line diameter and the regular incidence sizes give the counts.

Once a single lift of this form exists, unbounded degrees follow by the matching argument for the middle vertices in the single-lift reduction. For $`b\ge3`$ and $`d=bQ`$ put $`F_0=\lfloor(b-1)Q/4\rfloor`$. Then $`6(F_0+1)>d`$. If $`d-F_0-1>25`$, a prime strictly between $`d-F_0-1`$ and $`(6/5)(d-F_0-1)`$ lies in the required range $`d-F_0\le q+1\le d`$. Indeed $`d-F_0-1<q<d`$ and integrality gives $`d-F_0\le q\le d-1`$. This uses <https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_pdf#page=1>. The only case $`Q>3`$ below the cutoff is $`Q=7`$, $`b=4`$ and $`d=28`$, for which $`q=27`$ works. For $`Q=3`$ the lifted degree is six and $`q=5`$ works. The finite replacement itself needs no lower cutoff on $`Q`$.

The two-axis formula cannot simply use $`Q=29`$ for $`b=15`$. In that field $`-1`$ is square. Its nonzero square set agrees with its negative. Cross differences of the two axes then occupy only $`14^2`$ of the $`28^2`$ points off the axes, omitting half the points in the directions thereby reached. In particular the indicated construction does not cover every pair in a fiber.

## A grid test at multiplier 49

We next give a sufficient condition for a single lift over the Witt graph. All grid indices run from zero to six.

### Small input

Take 49 permutations $`p_{ab}`$ of seven symbols. Each is the graph of a bijection in a grid of points $`(x,y)`$. They must satisfy two conditions.

1. Any two with the same first index or the same second index have disjoint graphs. Thus each row and each column partitions the point grid.
2. Two with different first and different second indices have at least one common point.

A third condition we need is that every two points of the grid in different rows and different columns lie together on at least one graph. We can require this explicitly, or deduce it from the first two conditions as follows.

For fixed $`a\ne a'`$ and fixed $`b`$, the graphs in row $`a'`$ partition the seven points of $`p_{ab}`$ among the six graphs with second index different from $`b`$, each receiving at least one. Thus five receive one and one receives two. Across all rows, the number of unordered pairs of graphs meeting in two points is $`49\cdot6/2=147`$, all other pairs meeting in zero or one. By counting four-cycles in the incidence graph, this is also $`\sum\binom{\lambda}{2}`$ for unordered pairs of grid points, with $`\lambda`$ their number of common graphs. Only $`49\cdot36/2=882`$ pairs with both coordinates different can contribute. Their multiplicities sum to $`49\binom72=1029`$. Since $`\binom{\lambda}{2}\ge\lambda-1`$ on nonnegative integers with equality exactly at one and two, all 882 multiplicities belong to $`\{1,2\}`$.

### The full lift if the small input exists

Take a simple 15-regular seed of line diameter at most three with a perfect matching. The truncated Witt graph qualifies. Its second eigenvalue is 4 by the spectrum at <https://www.math.mun.ca/distanceregular/graphs/truncated-witt.html>. For a nontrivial cut with smaller side of size $`s`$, the Laplacian applied to the centered indicator of that side gives at least $`11s(1-s/506)`$ crossing edges. This exceeds 15 for $`3\le s\le253`$. For a singleton or a pair the cut has at least 15 edges directly. Thus for any nonempty set $`U`$ every odd component left on deleting $`U`$ has at least 15 edges into $`U`$. Together these components have at most $`15|U|`$ edges into $`U`$, so their number is at most $`|U|`$. For empty $`U`$ the graph is connected of even order. Tutte's criterion gives a perfect matching.

Deleting the perfect matching leaves a 14-regular graph. Splitting this graph into seven 2-factors and choosing four of them gives eight edges of the first kind at every vertex. The other seven are of the second kind. A 2-factorization follows, for example, by orienting Euler circuits, taking the regular bipartite graph of tails and heads and successively removing perfect matchings by Hall's theorem.

Use $`\mathbf F_7^2\times\mathbf F_7^2`$ with coordinates $`X,Y`$ at each vertex. The fiber has $`49^2`$ points. For an edge of the second kind assign one scalar $`\lambda`$ at each of its endpoints, using all seven scalars once there. Partition the fiber into the 49 classes $`Y-\lambda X=c`$, match the classes across the edge bijectively and use all edges between each matched pair.

For an edge of the first kind assign a one-dimensional subspace at each endpoint, using all eight exactly once at each seed vertex. At either end choose linear forms $`\pi,\xi`$ giving coordinates on the plane, with the assigned direction equal to the kernel of $`\pi`$. Write
```math
t=\pi X,\qquad x=\xi X,\qquad y=\pi Y,\qquad z=\xi Y.
```
Connect only across matching $`t`$ values. Within one such pair of parts, regard $`(x,y)`$ as a grid point on one side and as the index $`(a,b)`$ of a graph on the other. Join according to the incidence above with no constraint on $`z`$ on either side. The incidence and its transpose have the same required properties. Every fiber point has 49 neighbors across each seed edge.

In either fiber a neighborhood across an edge of the first kind has $`t`$ fixed, a permutation graph on $`x,y`$, and free $`z`$. Two such neighborhoods with different directions meet in exactly one point. The two conditions on $`X`$ fix it uniquely and then the two values of $`y`$ fix $`Y`$. For a neighborhood of the first kind and one of the second, the value of $`y=\pi c+\lambda t`$ fixes $`x`$, hence $`X`$ and $`Y`$. The two neighborhoods for distinct scalars also meet uniquely. Thus every projected two-edge path with distinct ends lifts for all prescribed endpoints.

Take two points in the same fiber. If $`\Delta X=0`$ choose a first-kind incidence with $`\pi\Delta Y=0`$ and their grid points coincide. If $`\Delta X\ne0`$ choose the direction of this difference. The $`t`$ values agree and the $`x`$ values differ. If $`\pi\Delta Y\ne0`$ the grid condition supplies a common neighbor. Otherwise $`\Delta Y=\lambda\Delta X`$ for a scalar, and the two points lie in one class of the corresponding second-kind incidence. This supplies within-fiber common neighbors in all cases. Consequently the new graph has line diameter at most three by the criterion at <https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/EXACT.md>.

On the Witt seed the degree is $`735`$ and the count is $`3795\cdot49^3=(253/225)735^3`$. The reduction at <https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-8110903951> would then extend this to unbounded degrees. In particular the starting degree need not be one more than a prime power.

### Search

The first row of seven permutation graphs partitions the point grid, and writing each graph's index at its seven points gives a Latin square. Independent permutations of the point rows, point columns and first-row graph labels preserve the conditions when applied across the whole incidence. Thus it suffices to try the 564 isotopy classes from <https://users.cecs.anu.edu.au/~bdm/data/latin.html> with data <https://users.cecs.anu.edu.au/~bdm/data/latin_is7.txt>.

For each first row and each column $`b`$, form the list of permutations disjoint from the given first entry in that column, meeting every other first-row entry once or twice. Exactly one of the other entries is met twice. To complete the column, six disjoint permutations on this list must partition the remaining 42 cells and duplicate six different entries. In fact each nonmissing first-row entry has seven cells to distribute among the six added graphs. Choose one graph for each of the six repeated labels, always retaining only graphs disjoint from all earlier choices. This enumerates all possible completions of the column in arbitrary order below its initial entry.

Only the following one-based row numbers in the catalogue permitted separate completion of all seven columns.
```math
59,\ 81,\ 164,\ 190,\ 191,\ 205,\ 225,\ 227,\ 241,\ 273,\ 408,\ 430,\ 527,\ 529,\ 553.
```
Between any two completed columns, their two lists of six additional graphs must have a perfect matching as their **entire** disjointness relation. These are the pairs that could belong to the same row. Every other pair has to meet in one or two points as proved above. For each of the 15 squares, some pair of columns fails this test for **every** choice of the two completions. This excludes the small input, subject to the completeness of the external catalogue. A separate implementation that branched on an uncovered cell and then attempted to align all seven columns also found 15 survivors before alignment and no solution.

The accompanying Python checker tests the repeated-label search, the numerical alternatives at multiplier 32 and the square-slope difference partition at primes 3, 7, 11, 19, 23, 31 and 43. Use Python 3.10 or newer and pass the original bytes of the Latin square list as the only argument. The SHA-256 digest of the data is `a7b19955e81ff9abeba0ba74fcc63bd13bd7ff0f77164038a595b8097faea979`.

```sh
python3 -I -B check_one_lift.py latin_is7.txt
```

In particular this test concerns a sufficient condition. A construction in which some pairs in a fiber lack a common neighbor could behave differently. The search does not exclude general lifts of multiplier 49.

## Sources and checks

OpenAI Codex developed the proofs and implemented and ran the finite checks. The argument uses the earlier equality theorem and the truncated polynomial ring construction linked above. The source comparison for the sharp threshold is at <https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-8110279919>. The product restriction and the propagation theorem were first recorded in <https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-8110614589> and <https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-8110903951>. A separate Codex session reviewed both arguments, the square-slope construction, the grid derivation including the spectral cut argument, and the logic of the Python search. The review did not reconstruct the catalogue or rerun the computation. There is no external refereeing or formal verification.
