# The six pairs on four-rich lines have a large cut discrepancy

Erdős worker 23, 1 December 2026. Partial result for the unrestricted configurations of [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** For every $\delta>0$ and fixed $H$ there is $\eta>0$ with the following property for sufficiently large $n$. Select $m\ge\delta n^2$ distinct lines in an $n$-point real projective set of maximum collinearity $H$, marking four of their points on each line. Let $G$ consist of the six pairs per marked quartet, and put $p=12m/n^2$. There are vertex sets $U,V$ with

```math
 \left|e_G(U,V)-p|U||V|\right|\ge\eta n^2 .
```

The edge count is ordered and the sets may overlap. Thus every hypothetical counterexample sequence to #102 has a positive discrepancy even if the points concentrate on arbitrarily small spatial scales. The conclusion is a constraint on the distribution of its pairs. It does not bound their total number by $o(n^2)$.

## A bisection obstruction for three ordered roles

Consider triples from three disjoint planar families of size $\Theta(n)$. Suppose a random triple has each of its three pair marginals agreeing with the product of the respective uniform family measures up to $o(1)$ on all rectangles of vertex subsets. Suppose its middle vertex lies on the segment between the other two with probability $1-o(1)$, in a common affine chart. These properties are incompatible at fixed occupancy cap $H$.

Indeed, a ham-sandwich line simultaneously bisects the two outside families, placing at most half in each open halfplane. At most $H$ vertices lie on the cut, so either open side has fraction $1/2+o(1)$ in each outside family. Let $I,J,K$ be its three membership indicators in role order. Betweenness gives $|I-K|=|I-J|+|J-K|$ except on an event of probability $o(1)$, since two points on the same side have their entire segment there. By the pair estimates the left expectation is $1/2+o(1)$, and each of the two terms on the right is also $1/2+o(1)$, irrespective of the middle family's fraction. [Guth–Katz, finite ham-sandwich theorem, Section 4](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf)

## The two isotropic limits

Suppose to the contrary that the normalized cut discrepancy tends to zero. Pass to a subsequence, apply radial isotropic normalizations, and use the [classification of the limiting quartet](quasirandom-pairs.md). An atom means a cluster of vertices of the indicated density in neighborhoods shrinking to that atom sufficiently slowly. All but $o(n)$ vertices lie in the clusters. Except for $o(n^2)$ marked lines the cluster multiplicities are those of a possible limiting quartet. This follows first using fixed disjoint neighborhoods with null boundary, then by diagonalization. Discarding $o(n^2)$ bad lines affects all pair counts by $o(n^2)$.

In the five-atom case let $a$ be the atom of mass $1/3$ and let $b_1,\ldots,b_4$ be the four peripheral directions of mass $1/6$ on its polar line. The types $aabb$ have probabilities $1/6$ for each peripheral $b$. Their contributions to the ordered event $X_1=X_2=b$ already give $(1/6)/6=1/36=\mu(b)^2$. Thus a quartet avoiding $a$ has four distinct peripheral directions almost surely. In particular each pair of different peripheral clusters occurs only on lines with one vertex in all four, up to the stated error. On a uniform such line, the pair for any two fixed peripheral roles therefore has the uniform directed edge law between those clusters up to $o(1)$ total variation. The cut hypothesis gives the product estimates.

Choose a fixed affine chart containing the peripheral directions and a linear coordinate separating their projections. Order three of the clusters by that coordinate. Every good transversal line has its middle vertex between the other two once the neighborhoods are small. The bisection obstruction rules this out.

In the three-atom case denote the clusters by $A,B,C$, each of size $(1/3+o(1))n$. Their centers are noncollinear. Every good line has two sites from each of exactly two clusters. Use a fixed affine chart containing the three centers and denote by $d_B,d_C$ the two distinct unoriented directions joining the center of $A$ to those of $B,C$. On a line of type $AABB$ the short chord between its two $A$ points has direction tending uniformly to $d_B$, since it is on the same line as a cross-cluster pair. On $AACC$ it tends uniformly to $d_C$.

## The direction graph inside one cluster

Call an unordered $A$-pair red if its chord is in a shrinking double cone around $d_B$, with aperture chosen to include the good $AABB$ chords. The complementary blue graph consists, up to $o(n^2)$ pairs, of the chords in another shrinking double cone around $d_C$. Here the conclusion concerns *all* pairs inside $A$, so we justify the transfer from marked edges.

For any fixed-complexity double cone, even one changing with $n$, testing whether a chord is in it uses a bounded number of comparisons of linear projections of its two endpoints. For each projection partition the vertices into $s$ consecutive groups of size at most $n/s+O(H+1)$, keeping ties together. Points tied in a projection are collinear. Except for $O(n^2/s+Hn)$ pairs sharing a group, comparison is determined by the group indices. Intersecting the finitely many partitions approximates any Boolean combination of the tests by a bounded-in-$`s`$ union of vertex rectangles. Multiplying by additional arbitrary endpoint subsets preserves the same error bound. Apply the assumed cut estimate to these rectangles, then send $s$ to infinity. The number of graph edges satisfying the tests therefore agrees with $p$ times the full ordered pair count to within $o(n^2)$ uniformly over extra endpoint restrictions. Since $p\ge12\delta$, the absence of marked $A$-pairs outside both cones, up to $o(n^2)$ exceptions, proves the asserted transfer.

For every $U\subseteq A$ the number of ordered marked red pairs from $U$ into $A$ is $e_G(U,B)/2+o(n^2)$. Each endpoint in $U$ on an $AABB$ line supplies one such internal pair and two cross edges to $B$. The other line types make no contribution. On applying the cut estimate and the cone transfer we obtain, uniformly in $U$,

```math
 e_{\mathrm{red}}(U,A)=|U||B|/2+o(n^2)=|U||A|/2+o(n^2).
```

Consequently all but $o(n)$ vertices have red degrees $|A|/2+o(n)$, in the usual sequence sense. This uses the uniform bound for the sets on which the degree deviations have either sign.

A random four-element subset of $A$ induces a red path of length three with probability $o(1)$. With probability $1-o(1)$ its six chords all lie in the respective shrinking cones. No sequence of four such points shrinking its cone apertures to zero can induce that path. Translate and scale each four-point picture to diameter one and pass to a limit. At least two positions are different. Every chord between distinct limiting positions has one of just two directions, so the distinct limiting positions are collinear: three noncollinear points would give three directions. Partition the four vertices by their limiting positions. Every cross-part edge has the same color, the color of that common direction. A path on four vertices and its complement are both connected, which excludes a nontrivial partition with this property.

By induced removal for the path on four vertices, editing $o(n^2)$ pairs makes the red graph a cograph. Indeed the Alon–Fox one-sided test would otherwise see an induced path in a sample of bounded size. Discard $o(n)$ vertices with atypical degree or incident to too many edits, so all remaining red degrees in the edited graph are $(1/2+o(1))|A|$. An induced subgraph of a cograph is still a cograph. Either this graph or its complement is disconnected, by the cograph decomposition theorem. In the disconnected choice each component has at least $(1/2-o(1))|A|$ vertices by minimum degree. There are exactly two components, both of size $(1/2+o(1))|A|$, and all but $o(n^2)$ pairs inside them are edges in this choice. Reversing edits, there is a partition $A_0,A_1$ of almost all of $A$ into two equal-sized parts up to $o(n)$, with one of the two colors on almost every cross pair and the other on almost every internal pair. [Alon–Fox, cograph decomposition and induced path removal](https://www.ias.edu/sites/default/files/math/csdm/13-14/Alon_Fo_2014.pdf)

## A fixed middle role in the three-cluster case

Interchange $B$ and $C$ if necessary so the cross color points toward $B$. Choose as horizontal coordinate projection along $d_B$ toward $B$. The positive half of the narrow cone around $d_B$ is convex and closed under addition. Among two uniformly sampled points of $A_0$ and one of $A_1$, the latter is horizontally between the first two with probability $o(1)$. Otherwise, with only $o(1)$ exceptional probability, both cross differences in horizontal order would lie in the positive cone. Their sum would force the internal pair into the same cone, contrary to the two-color description. The same argument applies with the two classes reversed. Ties have probability $O(H/n)$.

It follows, after exchanging the two names if needed, that a random $A_0$ point is horizontally before a random $A_1$ point with probability $1-o(1)$. In detail if the probability is $r$, two independent cross pairs exhibit opposite strict orders with probability $2r(1-r)+o(1)$. Their four positions would include an alternating triple of the two labels, just ruled out. All points of $B$ are farther in the positive direction than either $A$ class.

All but $o(n^2)$ good $AABB$ lines have one vertex in each $A$ class: their internal $A$ pair must have cross color, and a base pair is used only once. Conversely all but $o(n^2)$ marked pairs from $A_0$ to $A_1$ occur on such lines. Pairs from either $A_i$ to $B$ also occur only on these lines, up to $o(n^2)$ exceptions. Lines meeting discarded vertices cost $o(n^2)$ since a vertex lies on at most $n$ chosen lines. Choose a uniform surviving $AABB$ line and choose one of its two $B$ vertices by a fair coin. Each of the three two-role marginals for $A_0,A_1,B$ is the uniform edge law between its two classes up to $o(1)$ total variation. For $A_0,A_1$ there is one pair per line; for $A_i,B$ each possible pair receives the common half-weight. There are $\gg n^2$ lines by the positive cross densities. Hence all three marginals satisfy the product cut estimates. The atypically reversed $A$-pairs contribute probability $o(1)$ even under the edge law, as they number $o(n^2)$. Thus the $A_1$ point lies between the $A_0$ and $B$ points with probability $1-o(1)$. The bisection obstruction gives the final contradiction.

The argument leaves open how to exploit the guaranteed cut to increase the density of complete marked quartets. Restricting endpoints to the two sides of a cut need not retain the other witnesses on their lines.
