# One vertex cannot hit the ordinary odd cycles in a nine-port obstruction

Let G be a simple graph with a degree-nine root z and all ordinary vertices quintic. Suppose every cut with at least two vertices on each shore has size at least eight. **If deleting one ordinary vertex makes the ordinary graph bipartite, all nine root edges can be directed out of z in a modulo-three orientation.** Consequently every failed graph satisfying the hypotheses of the [nine-port reduction](NINE-EQUAL-PORTS-SUFFICE-FOR-THE-FOUR-PORT-PROBLEM.md) has ordinary odd-cycle transversal number at least two. The extension applies at any order and in every genus.

Suppose deleting x makes the ordinary graph bipartite. The [two-intraclass-edge theorem](TWO-INTRACLASS-EDGES-AT-NINE-EQUAL-PORTS.md) leaves two edges of a path with vertex set $`X=\{x,y,w\}`$ in the larger class A. Write B for the smaller class. The previous proof partitions the vertices outside X and z by membership in tight neighborhood sets. Let $`T_i`$ be the exclusive cells, M their multiple-membership part, and W the vertices with zero memberships. Put $`P=X\cup M`$ and $`O=W\cup\{z\}`$.

## The two central parts

No two different $`T_i`$ are adjacent. Every B vertex in M has all its cross neighbors in M or X. Every A vertex in W has all its ordinary neighbors in W. All four B ports lie in the exclusive cells. In M the two classes have equal sizes. Thus every port of P is incident with its A side, and P has precisely eleven ports: its class-size excess is three and its two internal A-edges use four A incidences. The previous counts give the following complete incidence table, with cells in the order of the first column.

| Widths of exclusive cells | Links from P to the cells | Links from O to the cells | Direct links from P to O |
| --- | --- | --- | --- |
| 9, 9 | 5, 5 | 4, 4 | 1 |
| 9, 11 | 5, 6 | 4, 5 | 0 |
| 9, 8, 8 | 5, 3, 3 | 4, 5, 5 | 0 |

Indeed the second column lists the $`c_i`$ edges from $`B\cap T_i`$. Every remaining edge at a cell goes to O. Each cell with width nine has two B ports directly to z. The width-eleven cell has two such ports as well. The width-eight cells have one each.

Each cell is connected. Two components would cost at least thirteen if either had at least two vertices, while two singletons cost ten and do not give any displayed width. Three components cost at least fifteen. The same argument gives connectedness of P, which contains the three-vertex path.

### The eight- and nine-port bipartite cells

Each width-nine cell has seven port incidences on its larger side and two on the smaller side. It accepts all nine incoming, including when several ports have the same owner. Write L for its larger side, R for its smaller side, and choose an owner v of a port in R, taking the common owner when both coincide. Send one internal edge out of every vertex of L. At each R vertex b require $`1-u_b+3\,1_{b=v}`$ incoming internal edges, where $`u_b`$ counts its port incidences. The quotas are nonnegative and sum to $`|L|`$. For $`S\subseteq R`$ let $`a=|N(S)|-|S|`$ using the cell neighborhood and $`u=\sum_{b\in S}u_b`$. Then $`5a\ge-u\ge-2`$ and $`a\ge0`$. A nonempty proper S gives $`5a+2u\ge8`$ by the original cut of $`S\cup N(S)`$. This is a nontrivial shore, since every R vertex has an internal neighbor. The full set has $`a=1,u=2`$. Thus $`a+u\ge3`$ whenever S contains v. Hall matches all quotas to distinct vertices in L, giving the prescribed outdegrees one and four.

Each width-eight cell has equally large classes with four port incidences on each side. Designate any one port outgoing and the other seven incoming. Write R for the class of its owner $`b_0`$, and $`u_b`$ for the number of *incoming* ports at each b in R, totaling three. Choose an incoming-port owner v, taking the multiple owner if there is one. Again send one internal edge out of every vertex in the opposite class L and require $`1-u_b+3\,1_{b=v}`$ incoming internal edges in R. The quotas are nonnegative and sum to $`|L|`$. The one outward port at $`b_0`$ is already accounted for because the quotas count incoming edges only.

For $`S\subseteq R`$ define a and u as before, and let $`m=1_{b_0\in S}`$. We have $`5a\ge-u-m\ge-4`$. The full set has $`a=0,u=3`$. For nonempty proper S the nontrivial cut of $`S\cup N(S)`$ has width $`5a+2(u+m)\ge8`$. The only possible Hall failure has $`v\in S`$, $`u=m=a=1`$. A multiple incoming-port owner therefore succeeds. Otherwise there are three distinct incoming-port owners. If two choices fail, the associated sets have a nonempty intersection containing $`b_0`$ and no incoming port, hence intersection a-value at least two. Their union contains exactly two incoming ports and omits the third owner, so the union a-value is at least one. This contradicts submodularity of $`|N(S)|-|S|`$, since both failure sets had value one. A matching supplies the desired orientation.

### Freedom to choose one incoming port at P

First orient P with any one specified port outgoing and the other ten incoming. The bipartite subgraph between the A and B sides of M has a perfect matching. Indeed for every subset S of its B side, $`N'(S)=N(S)\setminus X`$ is contained in M and the previous Hall bound $`f(S)\ge0`$ gives $`|N'(S)|\ge|S|`$, with equally large classes. If the specified port belongs to X, orient two ordinary path edges with distinct tails at the other two vertices of X, and send the matching edges from A to B. Orient every other cross edge towards A. Then every A vertex has outdegree one and every B vertex has outdegree four.

If the specified owner p is in M, it must be in A. Among the tight sets S on the B side of M with $`|N'(S)|=|S|`$ and $`p\in N'(S)`$ take their intersection $`S_0`$. This is a nonempty tight set having p as neighbor: the full B side is tight, and intersecting two tight sets gives equality both in Hall's bound and in the submodularity inequality for neighborhood size. Some vertex of $`S_0`$ has a neighbor $`x'\in X`$. Otherwise the five incidences of every vertex of $`S_0`$ land in its equally large neighborhood, leaving no cut edge there, contrary to connectivity. Replacing p on the A side of M by this $`x'`$ preserves Hall's inequalities. Every tight set that lost p gains $`x'`$. Use that new matching, send the two path edges from the other two vertices of X, and let p send the specified outgoing port. Reversing gives the required orientation with **any designated port incoming** at P.

### Routing through the original root

Write $`p=u_A(W)`$ for the number of root edges ending in W. For $`S\subseteq A\cap W`$ all ordinary neighbors lie in $`B\cap W`$. A negative value of $`|N(S)|-|S|`$ would require all five possible A root ports in S. Every edge at its neighbors would then end in S, giving a nontrivial cut of size five. The shore is nontrivial since every A owner has at most one root port. Hence Hall holds.

For either two-cell pattern, W has equally large classes: globally the excess of A over B is one, P has excess three, and each cell has one more B vertex than A vertex. Match the two sides of W perfectly. Orient its matching edges from A to B, all other ordinary internal edges towards A and all edges from W to the cells or P outwards. Together with the original prescription at z this directs every O-port outwards. The ordinary outdegrees on W are one in A and four in B.

For the three-cell pattern $`|B\cap W|=|A\cap W|+1`$, since only the width-nine cell has one more B vertex than A vertex. There are $`5+p`$ edges from W to the cells, all with their W endpoint in B. We may take one incoming to W provided the matching can omit its B endpoint. The union $`S_*`$ of all tight subsets of $`A\cap W`$ is tight by submodularity. At most p edges at $`N(S_*)`$ leave W: the five incidences of each vertex of $`S_*`$, apart from its root ports, already land there. Thus for at least five of the $`5+p`$ choices the B endpoint can be omitted, by Hall. At most two W-edges go to the width-nine cell, since its four O-links include two root edges. Choose one of the remaining possibilities coming from a width-eight cell. Matching and orienting as above gives outdegree four even at the omitted B vertex, which receives the chosen incoming edge.

For widths nine and nine, give P the direct edge from O as its single incoming port and both cells all their ports incoming. For widths nine, eight and eight, choose the minority at W as just explained, and choose the minority at P on a link from the *other* width-eight cell. Each of those cells has precisely its one permitted outgoing port, and the width-nine cell has all its ports incoming. This settles both patterns.

## The width-eleven cell

It remains to send every O-port outwards and to receive at P a single edge from the width-eleven cell T. In T the ordinary graph is bipartite and $`|B\cap T|=|A\cap T|+1`$. The six edges to P and two further root edges have their T endpoints in B. The other three ports of T have endpoints in A. Let U be the B owners of the six P-edges, and $`l=|U|\ge2`$ since their degree is five.

We show that one of the six P-edges can be the only outgoing port of T. Choose an A port owner v to have outdegree one, the other A vertices outdegree four, and each B vertex outdegree one. Let $`u_a`$ count the ports at an A vertex a, allowing repetitions. Its required number of incoming internal edges from B is $`q_a=1-u_a+3\,1_{a=v}`$. If any owner has two or three A ports, choose it as v, so all quotas are nonnegative. Otherwise any of the three owners may be chosen. In addition to these quotas give one slot the neighborhood U. A vertex matched to this slot sends an edge to P. All other matched edges go from B to A, all remaining internal edges from A to B. The total number of slots equals the number of B vertices in T.

For a set S of A vertices in T let N be its neighborhood in T, u its port count and write $`a=|N|-|S|`$, $`g(S)=|N\cup U|-|S|`$. Degree counting gives $`5a\ge-u\ge-3`$, hence $`a\ge0`$. A nonempty proper S gives $`5a+2u=|\partial_G(S\cup N)|\ge8`$. The shore contains at least two vertices because an A vertex with at most three ports has internal neighbors. On the full set $`a=1`$ and $`u=3`$, as T is connected. The ordinary Hall inequalities $`a+u\ge3\,1_{v\in S}`$ thus hold. With the extra slot Hall requires $`g(S)+u\ge1+3\,1_{v\in S}`$.

For $`u\le2`$ we have $`g(S)\ge2`$, including the empty set since $`l\ge2`$. For u zero or one this follows from the cut. At $`u=2`$ the only potential exception has $`a=1`$ and $`U\subseteq N`$. Write s for the number of the two B root ports whose owner is in N. The cut of the nonempty remainder of T after deleting $`S\cup N`$ would then be
```math
 (5a+2u)+11-2(u+6+s)=4-2s,
```
less than five. This is impossible. For $`u=3`$ we have $`g\ge a\ge1`$ by the cut or the full set. A Hall failure can therefore occur only on a set containing v with $`u=1`$ and $`g=2`$. In particular choosing a multiple port owner succeeds.

Suppose that the three separate port owners each fail, with witnesses $`S_i`$. Each contains only its own port, and $`g(S_i)=2`$. Intersections and pairwise unions have at most two ports, hence have g at least two. Submodularity forces equality throughout, including equality for the neighborhoods $`N'(S)=N(S)\setminus U`$ on intersections. Intersect $`S_1\cap S_2`$ with $`S_3`$ in the same way: their union has only the third port, so the triple intersection is also tight with the same neighborhood equality.

Classify A vertices by membership in the three sets, and B vertices outside U by membership in their three $`N'(S_i)`$. For every nonempty family of indices, the common A intersection has exactly $`l-2`$ more members than the corresponding B intersection because $`g(S)=|N'(S)|-|S|+l=2`$. Consequently each exclusive cell is balanced; the cells with two or three memberships together have A excess $`l-2`$ and no A ports. Each exclusive cell contains one A port. If $`d_i`$ counts its ordinary internal-to-T edges from A in that cell to B outside it, the cut of that cell in G has width $`2+2d_i`$, by counting its internal edges at A. Each class of that cell is nonempty. Thus $`d_i\ge3`$ for each i.

Write L for the union of the cells of multiplicity at least two. An internal-to-T neighbor outside U inherits every membership of its A endpoint. Thus the only neighbors outside L of its A vertices belong to U. If b edges go from these A vertices to U, there are at most $`b-5(l-2)`$ ordinary edges coming from A outside L to B inside L, by degree sums and the stated A excess. The vertices of U have at most $`5l-6`$ incidences inside T. Every edge counted by a $`d_i`$ consumes an incidence at U or at B inside L, so
```math
 9\le\sum_i d_i\le (5l-6-b)+(b-5(l-2))=4.
```
This contradiction supplies a suitable v and a matching. Direct the single outgoing port of T to P on the edge it selects. P accepts that choice, O sends every port outwards, and the width-nine cell accepts every port incoming. These physical orientations agree on every interface and satisfy the original prescription at z, proving the theorem.
