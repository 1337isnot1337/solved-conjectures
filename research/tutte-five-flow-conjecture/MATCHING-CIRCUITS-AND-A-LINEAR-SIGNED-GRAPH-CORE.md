# A finite signed-graph test for five-flows from matching contractions

Fix a perfect matching $`M`$ of a loopless cubic graph. Contract its edges and pair the four half-edges at each contracted vertex across its two original endpoints. Either of the two cross-pairings is allowed. The resulting circuits are closed trails and may revisit a contracted vertex. Giving each oriented trail one nonzero current produces an explicit integer five-flow whenever the signed coloring test below succeeds.

For this fixed system, repeated restrictions and arbitrarily long chains can be removed. At maximum average degree four the only coloring obstructions are a balanced $`K_5`$ and a doubled odd cycle, the latter detected by one parity test. More generally the coloring problem reduces in polynomial time to at most $`40b`$ signed variables, where $`b`$ is the number of edges minus twice the number of vertices in the four-core of the interaction graph. A cancellation within one circuit can be detected before this reduction. The bound concerns the circuit variables. The Petersen graph below shows why the choice of a matching and crossings matters even in a graph with a five-flow.

## From circuit currents to signed coloring

Pick an orientation of every circuit. Assign circuit $`i`$ a current $`x_i\in\{-2,-1,1,2\}`$. At a matching edge $`uv`$, the outward contributions at $`u`$ from the other two edges are $`\epsilon_i x_i`$ and $`\epsilon_j x_j`$, with signs determined by the oriented incidences. At $`v`$ their sum has the opposite sign, since each transition crosses from one original endpoint to the other. The matching-edge current is uniquely forced. Its absolute value is at most four and is nonzero exactly when
```math
                    \epsilon_i x_i+\epsilon_j x_j\ne0 .
```
The same test holds over $`\mathbb F_5`$ using the given integer representatives. If $`i=j`$ and the signs are opposite, the system fails for every assignment. With equal signs it contributes no restriction. For $`i\ne j`$ create an edge with sign $`\sigma=-\epsilon_i\epsilon_j`$, imposing $`x_i\ne\sigma x_j`$. Keep only one copy of each sign per unordered pair. This defines the signed interaction graph $`J`$ with multiplicity at most two. Any proper signed coloring of $`J`$ supplies the promised physical flow. Reversing a circuit or replacing $`u`$ by $`v`$ leaves feasibility unchanged.

There is an exact converse for an individual modular five-flow. The three outward residues at any cubic vertex $`v`$ have the unique multiset form $`(a_v,a_v,-2a_v)`$. Indeed three distinct elements of $`\mathbb F_5^*`$ sum to the negative of the missing nonzero element, and three equal nonzero elements do not sum to zero. At $`uv\in M`$ the two remaining outward residues can be paired across the endpoints with opposite signs exactly if $`a_u=-a_v`$: adding back the two already opposite matching-edge incidences recovers the full stars. Choosing these pairings independently makes each oriented circuit current constant. Thus the given modular flow arises from some such system precisely when its edges with $`a_u=-a_v`$ contain the desired perfect matching.

Compatible circuit decompositions of a contracted four-regular graph use the same forbidden transition, namely the two incidences at the same original endpoint. The construction here also allows trails with repeated visits and explicitly tests their currents on lifting. [Fleischner, Genest and Jackson, *Compatible circuit decompositions of 4-regular graphs*](https://doi.org/10.1002/jgt.20262).

## The exact degree-four obstruction

A vertex of degree at most three can be colored last, since each incident restriction excludes at most one of the four colors. Peel such vertices successively and call the remaining multigraph $`K`$. If every vertex set spans at most twice as many edges as vertices, each nonempty component of $`K`$ is four-regular.

A connected signed graph that fails a list coloring with at least its degree many colors at each vertex has every block among the signed bricks of Schweser and Stiebitz. The underlying multigraphs in particular are uniform edge multiples of cliques or cycles. All such blocks are regular. In a connected four-regular graph with several blocks, a leaf block has a non-cut vertex of internal degree four, so all its vertices already use four edges inside the block. It cannot attach at a cut vertex. Hence an uncolorable four-regular component is a single block. Multiplicity at most two leaves $`K_5`$ or a doubled cycle, including a doubled triangle. This also follows using the multigraph correspondence-coloring theorem with matchings $`x\leftrightarrow\sigma x`$. [Schweser–Stiebitz, Theorem 1.7 and Corollary 2.5](https://arxiv.org/pdf/1507.04569#page=14). [Bernshteyn–Kostochka–Pron’, Theorem 9](https://arxiv.org/pdf/1609.00763#page=5).

* A doubled edge forbids both signs of the neighbor's magnitude. Thus a doubled cycle is colorable exactly when it is even. Any odd length has the same magnitude contradiction as a doubled triangle.
* On $`K_5`$, if all triangle sign products are positive, switching vertex signs makes every edge positive. Five distinct colors would be necessary. Otherwise take a negative triangle. Assign it one magnitude and choose vertex signs opposite to the signed neighbor along each edge. The signs are consistent since the product of the three negated edge signs is positive. Give the other two vertices the second magnitude and choose their signs to satisfy their one edge.

These tests are necessary and sufficient on $`K`$ when it is four-regular. In particular, in a hypothetical five-flow counterexample **every** matching and cross-pairing has a same-circuit cancellation, one of these two signed obstructions, or an interaction vertex set spanning more than twice its number of vertices.

## A linear bound beyond the density threshold

The same reduction gives a finite test at positive excess, even for an arbitrarily large four-core. Write $`b=|E(K)|-2|V(K)|\ge0`$. Its high-degree vertex set $`X=\{v:d_K(v)>4\}`$ has size at most $`2b`$, since $`\sum_v(d_K(v)-4)=2b`$. There are at most $`4|X|+2b\le10b`$ edges between $`X`$ and the remaining vertices. Handle components of $`K`$ disjoint from $`X`$ by the preceding four-regular test.

Temporarily prescribe any proper colors on $`X`$. Each remaining vertex loses at most one color per edge to $`X`$, so its list size is at least its degree in its remaining component. A component containing a block whose underlying graph is not a uniform multiple of a clique or cycle therefore extends **every** such prescription, by the degree theorem. Discard it. The other components touching $`X`$ have only single or doubled edge blocks, simple cycles (including triangles), and $`K_4`$ blocks. A block using four edges at every one of its vertices would already be a whole component of $`K`$. Allow singleton components as well.

Let $`c`$ be the number of retained low-degree components, $`D`$ their total number of edges to $`X`$, and $`s`$ their number of single-edge blocks. Count triangles as cycles. Write $`L`$ for the sum of the lengths of the simple-cycle blocks. In a connected graph, $`|V|=1+\sum_B(|V(B)|-1)`$ over its nontrivial blocks. Subtracting twice the internal edge count from four times its order gives
```math
             D=4c+2s+\sum_{\text{simple cycle blocks}}(2\ell-4),
             \qquad 2s+2L/3\le D-4c .
```
A doubled edge and a $`K_4`$ each contribute zero to the sum after the $`4c`$ term. Mark every low vertex adjacent to $`X`$ or in a block other than a doubled edge. Each vertex of a $`K_4`$ block has one remaining incident edge in $`K`$. That edge is either a single-edge block or goes to $`X`$, since another block contributing two incidences cannot fit there. Hence the number $`B`$ of marked vertices satisfies
```math
             B\le D+2s+L\le 5D/2 .
```
Every unmarked vertex is internal to a chain of doubled edges. A marked vertex meets at most one such chain, as two doubled neighbors already use all four incidences. A closed component of doubled edges was handled by the four-regular test. On each chain the magnitudes alternate and the signs are free. Replace an odd-length chain by one doubled edge and an even-length chain by two doubled edges, retaining all endpoint assignments. This introduces at most $`B/2`$ intermediate vertices. The resulting signed instance has at most $`2b+3B/2\le40b`$ vertices, and preserves exactly the feasible assignments on $`X`$. If a separate four-regular obstruction was found, it can instead be reported directly as a balance or parity certificate.

One can also decide the instance without enumerating colors on all these vertices. Enumerate at most $`4^{2b}`$ assignments on $`X`$. For each choice, test the retained low components across their block trees, keeping the possible colors of each cut vertex. An edge or $`K_4`$ takes constant time and a cycle is checked by fixing its first color and propagating the at most four choices. This gives an exact test exponential only in $`b`$ and polynomial in the original input size. It supplies no general upper bound on $`b`$ over the choices of matching and transitions in a cubic graph.

## A physical five-flow missed by every choice

The Petersen graph admits a five-flow. In its usual notation orient the outer rim from $`i`$ to $`i+1`$, the inner rim from $`i`$ to $`i+2`$, and the spokes inward, with indices modulo five. In these orders the following residues satisfy conservation:
```math
 a=(1,2,1,2,3),\qquad b=(3,2,4,1,3),\qquad s=(2,4,1,4,4).
```
Nevertheless every perfect matching and every choice of cross-pairings incurs a same-circuit cancellation. The complement of any perfect matching consists of two pentagons, since the Petersen graph has girth five and no Hamilton circuit. Every matching edge joins the pentagons, since a chord of a pentagon would give a shorter cycle. Contracting the matching gives a simple $`K_5`$ by girth, with its edges colored by the two pentagons. Every trail in the construction alternates those two colors. Its length is therefore even and at least four, and the trail lengths sum to ten.

If there is one trail, avoiding cancellation requires the two edges of the first pentagon to point both in or both out at every station. Sources and sinks cannot alternate around an odd pentagon. If there are two trails, their lengths are four and six. The first is a four-cycle. The other six edges in $`K_5`$ are two triangles meeting at the one station the four-cycle missed. The six-trail traverses each triangle from that station back to itself. Its first and last edges on that three-edge segment have the same color and opposite orientations at the station. They thus cancel on one original endpoint of the matching edge, proving the claim. This example distinguishes failure of every circuit test from failure of the unrestricted five-flow problem.
