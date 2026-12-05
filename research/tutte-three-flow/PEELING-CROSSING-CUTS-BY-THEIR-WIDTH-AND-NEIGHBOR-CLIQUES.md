# Peeling crossing cuts by their width and their neighbor cliques

In any four-edge-connected quintic graph, a family of cuts refuting every bisection contains a nonbipartite induced subgraph of the crossing graph with width-dependent minimum degrees. This assertion applies to the whole signing problem without counterexample minimality. At a test of width $d$ let $b(d)$ be the largest integer at most $d/3$ of the same parity as $d$. For example $b(4)=0$, $b(5)=b(7)=1$ and $b(6)=b(8)=b(10)=2$.

Delete a tested cut $q$ whenever the graph on its **remaining crossing neighbors** satisfies either of the following conditions. Write $h$ for the number of these neighbors and $c$ for the number of their nonempty cliques, including singletons.

```math
             2^{\lfloor h/2\rfloor}\le b(d)+1
             \qquad\text{or}\qquad c\le2b(d)+1 .
```

If the remaining graph is bipartite, one bisection passes every original test. Thus in a refutation exhaustive deletion leaves a nonbipartite core, in which every test violates both deletion conditions. In particular the ordinary graph-theoretic four-core must contain an odd cycle when there are no width-four tests. In a triangle-free crossing graph each surviving test has degree at least $2b(d)+2$, increasing linearly with physical width. In every crossing graph each surviving width-four test has degree at least two, tests of widths five through eight have degree at least four, and odd widths from nine and even widths from twelve require degree at least six. This sharpens the earlier localization on the original high-degree tests by permitting repeated deletion. [Odd cycles surviving separated tests](ODD-CROSSING-CYCLES-CANNOT-BE-HIT-BY-SEPARATED-TESTS.md).

## Simultaneous matching bounds for an ordered split system

Take any finite even ground set of sites with an ordered set of distinct splits into two nonempty shores. For each split $q$, let $c_q$ count the nonempty cliques among its earlier crossing neighbors. There is one perfect matching of the sites with at most $1+c_q$ pairs crossing each $q$. The actual count has the parity of the shore size. In particular a forest of crossing tests admits one matching with at most two pairs crossing each test and at most one crossing a chosen root in each tree. Order parents before children to obtain this specialization.

Use the Buneman graph of the splits. At a vertex choose one shore of every split so that all chosen shores pairwise intersect. Edges change one chosen shore. Each physical site is represented by the vertex choosing its containing shores. Every consistent partial choice extends. If neither side of a missing split could be added, two existing choices would be contained in its opposite shores, contradicting their intersection. The vertices extending a fixed partial choice form a connected graph: to move toward a target, flip an inclusion-minimal presently chosen shore among the disagreements. Any selected shore contained properly in it also disagrees with the target, so the flip is feasible. Distinct splits cannot have equal shores. [Dress, Huber, Koolen and Moulton, *Blocks and Cut Vertices of the Buneman Graph*](https://doi.org/10.1137/090764360).

Consider all edges flipping $q$. To specify one, the other chosen shores must meet both sides of $q$. Every split compatible with $q$ has just one such choice. The complementary shore is strictly contained in a side of $q$, so this forced choice meets both choices of every crossing neighbor. Two forced choices meet as well, since their complements cannot cover the whole ground set. Consequently the edges flipping $q$ correspond to the consistent choices for its crossing neighbors. If two of these choices differ precisely at $r$, their two $q$-edges and the two $r$-edges joining them form a square. Thus the graph on the $q$-edges joined by such squares is the Buneman graph of the crossing neighbors.

Once the earlier crossing neighbors' choices are fixed, each nonempty fiber of this last graph is connected by squares involving later neighbors, by the same flip argument. The number of such fibers is exactly $1+c_q$. For completeness choose a root site, and call the shore of each earlier neighbor missing the root its outer shore. In a consistent choice the inclusion-minimal chosen outer shores form a clique: they intersect, are incomparable and all miss the root. The chosen outer shores are exactly the upward closure of this clique among the available outer shores. Conversely the upward closure of any such clique together with the root sides of all the other splits is a consistent choice. The empty clique gives the all-root choice. Every such partial choice extends, proving the fiber count. [Dress, Hendy, Huber and Moulton, *On the Number of Vertices and Edges of the Buneman Graph*](https://doi.org/10.1007/BF02558484).

Start with a set of Buneman edges whose odd-degree vertices are precisely the locations hosting an odd number of physical sites. Such a set exists by connectivity and even total occupancy, for example by pairing these locations along paths and taking edges modulo two. Toggling the boundary of a square preserves its odd-degree vertices. Process the splits in the given order. In each fiber for the current $q$, record which of its $q$-edges are selected. A free square toggles the indicators at two adjacent positions of that fiber. Since the fiber is connected, these moves can leave at most one selected position, pairing its ones along paths. They change no count for earlier splits. After all stages there are at most $1+c_q$ selected edges of each label $q$ in the Buneman graph.

Pair colocated physical sites first, leaving one site at each odd location. The selected edges decompose into closed trails and edge-disjoint trails pairing all odd locations. A pair separated by a tested split must traverse an edge of its label. Thus the resulting perfect matching has the asserted simultaneous crossing bounds. Its pairs may join nonadjacent physical sites. The verifier constructs the graph, toggles actual squares and extracts an explicit site matching. [Ordered matching verifier](verify_ordered_crossing_cut_matchings.py).

## From two orderings to the physical cut inequalities

Properly color a bipartite remainder after the stated deletions, and put its tests first in each of two layers. Each begins with no earlier crossing neighbor of its color. Reinsert the deleted tests in reverse order. For a reinserted $q$, choose the layer giving fewer earlier neighbors if using the degree condition. It has at most $\lfloor h/2\rfloor$ such neighbors, so the number of their cliques, including the empty clique, is at most $2^{\lfloor h/2\rfloor}$. If using the clique condition, the nonempty cliques entirely in one color and those entirely in the other are disjoint subcollections of the $c$ cliques. Choose a color containing at most $\lfloor c/2\rfloor\le b(d)$ of them.

The ordered matching theorem produces one perfect matching on all physical sites per layer. A cut of width $d$ in its assigned layer has at most $b(d)+1$ crossing pairs. Since its shore order has parity $d$ by quinticity, it has at most $b(d)$. The union of the two perfect matchings consists of even alternating circuits, with doubled edges allowed. Signing alternately on each gives a bisection obeying $3|\sigma(S)|\le d(S)$ for every tested shore. If all bonds are tested, the prescribed-outdegree criterion converts this signing into a nowhere-zero three-flow. [Physical orientation criterion](THE-MINIMUM-NUMBER-OF-MONOCHROMATIC-ROUTED-TRAILS.md).

For the ordinary four-core claim, delete degree-at-most-three vertices while possible: at every width at least five the first deletion inequality holds for them. If the four-core were bipartite this would already give the signing. In a triangle-free refutation the neighborhood of a surviving test has only singleton cliques, giving the stronger linear degree bound. In general the core must contain more than $2b(d)+1$ nonempty cliques in the neighborhood of each width-$`d`$ test, even if most other tests have been discarded. Whether such cores can always be excluded for the full family of physical bonds remains open.

## Peeling preserves two-matching certificates

Call two site matchings a certificate when every test has at most $b(d)$ crossing pairs in at least one matching. This property holds for the whole family if and only if it holds for the remainder after any allowed deletions. Restriction gives one direction. For the other, assign each remaining test to one of the two supplied matchings covering it. Reinsert and color the deleted tests as before, allowing arbitrary crossings among the initial tests of either color.

For each layer build the Buneman graph of all its tests. Initialize its selected edge set by routing each pair of that layer's supplied matching along a path between the site labels, taking the paths modulo two. Use the disagreement-reducing flip rule above: the path flips each differing coordinate exactly once and agrees with both endpoints on every other coordinate. Each initial test therefore has no more selected edges of its label than its crossing count in the supplied matching. Keep every initial label fixed and begin processing squares only at the first reinserted test. Subsequent toggles leave all initial counts intact and give the proved bounds on the new tests. The two resulting perfect matchings certify the whole family. Thus a refutation leaves a remainder still excluding every two-matching certificate. The argument does not require an arbitrary passing bisection of that remainder to have such a certificate.

## A weighted obstruction on physical edges

Every odd shore of a four-edge-connected quintic graph has width at least five. Hence the edge vector identically $1/5$ belongs to the perfect matching polytope. Take a distribution of actual perfect matchings $M$ realizing these edge marginals and, independently on each matched pair, choose its two signs oppositely and uniformly. This gives a random bisection with exact covariance

```math
 \mathbb E[\sigma\sigma^{\mathsf T}]=L_G/5,\qquad
 \mathbb E[(a\cdot\sigma)^2]=\frac15\sum_{uv\in E(G)}(a_u-a_v)^2 .
```

Indeed the covariance of two distinct sites is minus the probability that they are matched. In particular the expected squared sign sum on a cut of width $d$ equals $d/5$. Expected matching crossings are also $d/5$. Consequently every nonnegative linear weighting of the original upper bounds $d/3$ has slack on this fractional distribution, including when two independent matchings are allowed and the smaller crossing count is used. Tightening the right hand sides to $b(d)$ matters: $d/5>b(d)$ exactly at widths four and seven. At those widths $b(d)$ is the least possible crossing count, zero and one respectively, so bounding the expected minimum by $b(d)$ requires every supported matching pair to attain that minimum on the cut. [Edmonds' perfect matching polytope theorem](https://theory.stanford.edu/~jvondrak/MATH233B-2017/lec5.pdf).

There is a quantitative condition on the peeled remainder itself. Put $r=d\bmod2$ and $z_d=(d/5-r)/(b(d)+2-r)$. A random matching has an inadmissible crossing count on a given width-$`d`$ cut with probability at most $z_d$, by subtracting the parity minimum $r$ and using its mean. For any proposed first matching $M_1$, the bad cuts for $M_1$ in a remainder that excludes every certificate must satisfy $\sum_{q\text{ bad for }M_1}z_{d(q)}\ge1$: every random second matching must fail one of those tests. Averaging also over the first matching gives $\sum_q z_{d(q)}^2\ge1$ on the remainder. For example, if its tests have widths four, five or seven, it must have at least $25-4h$ width-seven tests, where $h$ is its number of four-cuts. Here $z_4=2/5$, $z_5=0$ and $z_7=1/5$.

For the family actually refuting **all bisections**, joint failure also constrains which physical edges belong to many tested cuts. Let $R_j$ be a sum of $j$ independent uniform signs. For $d\ge4$ put

```math
 p_d=\Pr(|R_d|>d/3),\qquad x_d=e^{d/200}p_d,\qquad
 W(e)=\sum_{Q:\,e\in\delta Q}-\log(1-x_{d(Q)}).
```

In a refuting family, the edges $F$ with $W(e)>1/200$ meet **every** physical perfect matching. The contribution of one width-$`d`$ cut to $W(e)$ is $O(\exp(-(1/18-1/200)d))$ as $d$ grows. Thus a family made entirely of wide cuts must concentrate many such cuts on a set of edges blocking every perfect matching.

First $0\le x_d<1$. The elementary bound $\mathbb E e^{tR_d}\le e^{dt^2/2}$ gives $p_d\le2e^{-d/18}$, sufficient for $d\ge14$. For $4\le d\le13$ a central binomial atom has probability at least $1/(d+1)$ and satisfies the cut bound, while $d/200<1/(d+1)\le\log(1+1/d)$. This proves the strict inequality also in that range.

For a fixed matching $M$, a cut depends only on the $j=|M\cap\delta Q|$ independent pair signs on its boundary. Its failure probability is $\Pr(|R_j|>b(d))\le p_d$, since $j\le d$ has parity $d$. To see monotonicity in steps of two, adding two signs changes the upper tail at an admissible threshold $b$ by $(\Pr(R_j=b)-\Pr(R_j=b+2))/4\ge0$ by binomial unimodality. The lower tail is symmetric. Connect two events when their cuts share a matched boundary edge. Each event is independent of the joint variables outside this neighborhood. If $M$ avoids $F$, for the event at $Q$ we have

```math
 \sum_{D\sim Q}-\log(1-x_{d(D)})\le\sum_{e\in M\cap\delta Q}W(e)\le d(Q)/200.
```

Its failure probability is therefore at most $x_{d(Q)}\prod_{D\sim Q}(1-x_{d(D)})$. The asymmetric Lovász local lemma yields positive probability that all tests pass, proving the matching-blocker assertion. Events with $j\le b(d)$ may always be omitted from all loads for this fixed $M$. [Asymmetric Lovász local lemma](https://www.appliedcombinatorics.org/book/s_kitchensink_lovasz-local.html).

In particular $|F|\ge5$ by the edge marginals. More precisely Tutte's matching theorem gives a site set $U$ for which $G-F-U$ has at least $|U|+2$ odd components. Each has physical boundary at least five. At most $5|U|$ boundary incidences end in $U$, and all the remaining boundary incidences use edges of $F$ between distinct components. This locates the excess at physical odd shores, independently of the crossing graph.

In a globally minimum graph one can first protect all four- and five-cuts with a single physical matching. In the marginal distribution every width-five cut has exactly one matched edge almost surely, since the crossing count is odd with mean one. A four-cut has an even crossing count of mean $4/5$, so the probability of a positive count is at most $2/5$. There are at most two such cuts. If there are $h$ of them, and $F_6$ denotes the edges of weight above $1/200$ calculated using only tested cuts of width at least six, then

```math
                     |F_6|+2h\ge5 .
```

Indeed a matching in the support that avoids $F_6$ and crosses no four-cut admits a signing by the same local lemma. The union bound puts the probability of crossing one of those four-cuts or using an edge of $F_6$ at most $(2h+|F_6|)/5$. These conditions give no universal upper bound on the weighted incidences of the remaining cuts. [Physical four-cut count](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#every-original-four-cut-is-within-one-vertex-of-a-bisection).
