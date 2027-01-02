# How much cancellation a five-flow needs from local two-tree flows

Join two trivalent trees at corresponding leaf sockets. Write $`G`$ for the cubic graph, $`d`$ for the number of socket wires, $`n=2d-4`$ for its order, and $`g`$ for its girth. A **local flow on at most $`b`$ sockets** is any real circulation with at most $`b`$ nonzero socket currents. Its tree edges may extend arbitrarily far.

Let $`x`$ be any real circulation with $`1\le |x_e|\le4`$ on every edge. For every finite decomposition $`x=\sum_i x_i`$ into local flows on at most $`b`$ sockets, the amount cancelled between opposite directions satisfies

```math
 \frac{\sum_i\|x_i\|_1-\|x\|_1}{2}
 \ \ge\ \frac12\max\{0,gd/b-4n\}.                                      \tag{1}
```

Thus at $`g\ge8b`$ every such decomposition uses opposing currents on some physical edge. The pieces may overlap and their real coefficients can be chosen after seeing the full solution. For each fixed girth and cyclic-width target there are arbitrarily large two-tree displays which meet both targets and have five-flows. [Existence under both conditions](UNIFORMLY-RANDOM-LEAF-PAIRINGS-OF-ANY-TWO-TREES-HAVE-FIVE-FLOWS.md#two-collisions-in-one-ball).

Orient each local current positively and decompose it into positively weighted directed simple cycles. Each cycle has at least $`g`$ edges and uses at most $`b`$ sockets. The local edge load is at least $`g/b`$ times its socket load. The sum of the latter loads is at least the socket load of $`x`$, which is at least $`d`$. At every cubic site conservation makes the largest absolute current equal to the sum of the other two. The total incidence load is at most eight, giving $`\|x\|_1\le4n`$. This proves (1). In every positive directed cycle decomposition of $`x`$, cycles visiting at most $`b`$ sockets account for at most $`4nb/g`$ of the socket load. At fixed $`b`$ their share tends to zero as girth grows.

## Exact minimum for two-socket flows

Orient the socket wires from the first tree to the second. Write $`w`$ for the signed socket vector of any real circulation $`x`$, and $`w^+,w^-`$ for its positive and negative masses. On distinct socket labels put

```math
 c_{ij}=2+\mathrm{dist}_{T}(i,j)+\mathrm{dist}_{U}(i,j),\qquad c_{ii}=0,
```

where the distances are between the ordinary owners. This is a metric, and $`c_{ij}`$ is the length of the simple cycle using just sockets $`i,j`$. Let $`D`$ be the minimum cost of transporting $`w^+`$ to $`w^-`$ with these costs. The minimum cancellation over **all** two-socket flow decompositions of $`x`$ is

```math
                            (D-\|x\|_1)/2.                               \tag{2}
```

Every nonzero two-socket flow is a scalar multiple of that pair's cycle. A decomposition gives transfers between labels with divergences $`w`$ and total cost $`\sum_i\|x_i\|_1`$. Delete directed transfer cycles and shorten each source-to-sink chain to a direct transfer by the triangle inequality. Conversely any source-to-sink transport gives the required decomposition because its socket word determines its whole circulation. Integral $`w`$ admits an integral optimum by integrality of the transportation polytope. Thus (2) decides whether a specified current admits a two-socket decomposition without cancellation.

For example take $`K_4`$ displayed by the splits $`01|23`$ and $`02|13`$. The socket word $`(2,-1,-3,2)`$ gives tree-edge magnitudes one and one, hence total load ten. Every positive-to-negative transfer costs three per unit, with four units moved. The minimum cancellation is exactly one although all physical currents are nonzero and have magnitude at most three.

## What a large incompatible quartet packing can miss over a finite field

Choose $`a`$ internal edges in the first tree, $`b'`$ in the second and any root socket, with $`g\ge3`$. There exists a label-disjoint packing of incompatible nonroot quartets covering at least

```math
 d-1-(a+1)(b'+1)\left(\frac{4(d-3)}{g-2}-1\right)
```

labels such that **every sum of balanced quartet words from the packing gives zero on every specified edge**. This holds over any abelian group. For prescribed edges in one tree only and $`a=o(g)`$, the packed fraction tends to one as girth grows.

Remove the specified edges from their respective trees. Place each nonroot label in the cell given by the two components containing its owners. Choose incompatible quartets until the packing is maximal within each cell. The leftover labels of each cell together with the root have a common planar order by the four-leaf tanglegram theorem. The girth bound for planar restrictions gives at most $`4(d-3)/(g-2)`$ labels counting this root. There are at most $`(a+1)(b'+1)`$ cells. Each quartet lies wholly on one side of each marked cut, so its zero total gives zero on the associated edge. Arbitrary further balanced words supported inside individual cells preserve these zeros. [Quartet obstruction and planar restriction bound](INCOMPATIBLE-QUARTETS-IN-A-MINIMUM-TWO-TREE-FIVE-FLOW-OBSTRUCTION.md#quartets-and-deletion-of-sockets).

Every packing maximal over **all** labels has a complementary overlap bound. The two minimal subtrees connecting a quartet and its four socket wires form a subdivision of a four-vertex cubic multigraph. For different unrooted splits its kernel is $`K_4`$. Its four triangles each lift to a cycle of length at least $`g`$ and together use each edge twice. For equal splits there are two vertex-disjoint doubled-edge cycles, each lifting to length at least $`g`$. In either case the quartet uses at least $`2g-4`$ ordinary tree edges. Across $`2(d-3)`$ ordinary edges and $`\nu`$ quartets, some edge belongs to at least $`(g-2)\nu/(d-3)`$ quartet subgraphs when $`d>3`$. For a globally maximal packing the earlier lower bound on $`\nu`$ gives at least $`((g-6)d+12)/(4(d-3))`$ on one edge. This count concerns geometric overlap. Equation (1) bounds cancellation of actual real currents. The cell construction identifies exact zero coordinates over $`\mathbb F_5`$ even when oppositely directed contributions are allowed. Nonvanishing for arbitrary prescribed wirings remains open.

The [exact replay](verify_two_tree_packet_cancellation.py) checks (2) and its transport dual on integral $`K_4`$ rows. A nine-socket display has a packing of every nonroot label that annihilates two independent internal coordinates, while its physical graph admits a full word.
