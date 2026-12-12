# Variable lengths on a projected graph

[Issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026. Partial results for Erdős–Gyárfás. Written proof and small reproducible checks, self-audited only.

The main application here applies to arbitrary orders. Take a three-edge-connected graph with $`m`$ edges. Leave any number of vertices unchanged. At distinct cubic vertices, insert triangles, $`t`$ copies of Exoo's seven-vertex piece and $`u`$ copies of its fifteen-vertex successor, in any orientations. If $`t+u>0`$, then absence of a power-of-two cycle in the resulting graph implies

```math
3t+17u\le m-6.
```

The underlying test uses a minimum-cost parity problem on the original graph. A second test deals with projections of a least counterexample. It allows different path lengths and different choices for each pair of ports. An example handles the specific obstruction to uniform dyadic subdivisions in [Fang, `7](https://doi.org/10.5281/zenodo.25118064). Neither test guarantees the requisite regions in a general graph.

## 1. Routing and lengths

Let $`K`$ be a finite simple graph. Replace each vertex $`v`$ by a private connected region. For each incident edge $`e`$, designate a port $`p(v,e)`$ in that region. Different ports may coincide. For each edge $`e=uv`$ join its two designated ports by a positive-length path whose interior avoids all the regions. Keep separate interior sets for different edges. The paths and regions need only form a subgraph of the host.

A **turn** at $`v`$ uses an unordered pair $`e,f`$ of distinct incident edges. Inside the region choose a simple path between their ports, of length zero for coincident ports. Choices for different turns at the same vertex need no compatibility, since a simple cycle of $`K`$ visits a vertex at most once. The union of the chosen paths around a simple cycle is a simple physical cycle. Extra host edges have no effect.

For each joining path and each turn, suppose we have a menu of attainable lengths forming an arithmetic progression of common positive step $`s`$. A singleton is permitted, and we may ignore other lengths. On a simple cycle $`C`$ the menus give exactly

```math
[A(C),B(C)]_s=\{A(C),A(C)+s,\ldots,B(C)\},
```

where the endpoints sum the respective minima and maxima. This follows by summing independent integer intervals in units of $`s`$. Compare [Garcia, Lemma 3.2](https://arxiv.org/abs/2609.04686) and [Maria Olsen's interval computation](https://github.com/mcolsen/erdos-gyarfas/blob/9a6cf9b78a30671806d5a72b6849e2889852e3b2/chat/provenance/eg_gadget_research_note.md). Lifting is all that is used here. A region may have additional incident edges in the host.

### Splitting turn costs

Suppose the minimum turn lengths at $`v`$ have the form $`a_{ve}+a_{vf}`$. At a trivalent vertex this is automatic, since with incident edges $`e,f,g`$ and turn minima $`l_{ef},l_{eg},l_{fg}`$ we can set

```math
a_{ve}=\frac{l_{ef}+l_{eg}-l_{fg}}2.
```

The other two values follow by permutation. At a bivalent vertex split the single cost equally. Vertices with no turns have no effect. Apply the same procedure to the maxima to obtain $`b_{ve}`$. For higher degrees we require that these additive representations exist, as they do for singleton regions. We take half-integral incidence costs, possibly negative.

Add to each joining-path minimum the two lower incidence costs at its ends, obtaining $`a_e`$. Similarly obtain $`b_e`$ from the maximum. Then

```math
A(C)=\sum_{e\in C}a_e,\qquad B(C)=\sum_{e\in C}b_e.
```

These are identities on cycles. Individual edge weights need not be path lengths.

## 2. A density theorem without minimality

Assume first $`s=1`$. Set $`z_e=2a_e-b_e`$. If no physical cycle has length a power of two, then on every simple cycle of $`K`$,

```math
z(C)=2A(C)-B(C)\ge3. \tag{1}
```

In fact let $`P`$ be the largest power of two strictly below $`A(C)\ge3`$. The next power $`2P`$ is at least four. It must exceed $`B(C)`$, so $`A(C)\ge P+1`$ and $`B(C)\le2P-1`$.

The same proof gives $`z(C)\ge3s`$ if $`s`$ is a power of two and $`s`$ divides every $`A(C)`$. In that case $`A(C)>s`$, since equality would already be a forbidden physical length or below three. Thus $`P`$ is a multiple of $`s`$, and both endpoint inequalities gain a full step.

**Theorem.** Suppose $`K`$ is three-edge-connected. Under either of the preceding hypotheses, put $`N=\{e:z_e\lt0\}`$ and $`w_e=\lvert z_e\rvert`$. If $`N\ne\varnothing`$, absence of a physical dyadic cycle forces

```math
w(E(K))\ge3w(N)+6s. \tag{2}
```

**Proof.** Let $`T`$ be the set of odd-degree vertices of $`N`$. A $`T`$-join is an edge set with precisely this odd-degree boundary. By the [Edmonds–Johnson theorem](https://web.eecs.umich.edu/~pettie/matching/Edmonds-Johnson-chinese-postman.pdf), in its [dominant formulation, `6.3](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/lectures/cours2_partA4-5-6.pdf#page=19), a nonnegative vector dominating one unit on each cut with an odd number of $`T`$-vertices on one side dominates a convex combination of $`T`$-joins. Every such cut has size at least three. Use the constant vector $`1/3`$ to obtain a random $`T`$-join $`J`$ with every edge present with probability at most $`1/3`$.

The symmetric difference $`J\mathbin{\triangle}N`$ is even and partitions into simple cycles. Hence

```math
w(J)-w(N)=z(J\mathbin{\triangle}N)\ge3s\,\mathbf 1_{J\ne N}.
```

For any fixed edge of $`N`$, its inclusion is necessary for $`J=N`$, so $`\Pr(J=N)\le1/3`$. Taking expectations yields $`w(E(K))/3\ge w(N)+2s`$.

### Mixed replacements

Use the three-terminal pieces $`H_7,H_{15}`$ of [Garcia, `3](https://arxiv.org/abs/2609.04686), with one distinguished port in each. Use single edges between regions. The following table includes one joining edge per visit, and gives the endpoint values on that visit. The last column lists a mark at each of the ports, with the distinguished one first.

| Region | Turn | Minimum | Maximum | Twice minimum minus maximum | Marks |
| --- | --- | ---: | ---: | ---: | --- |
| Vertex | any | 1 | 1 | 1 | all zero |
| Triangle | any | 2 | 3 | 1 | 0, 0, 0 |
| $`H_7`$ | through distinguished port | 3 | 7 | −1 | 1, 0, 0 |
| $`H_7`$ | other pair | 4 | 7 | 1 | 1, 0, 0 |
| $`H_{15}`$ | through distinguished port | 4 | 15 | −7 | 3, 1, 1 |
| $`H_{15}`$ | other pair | 6 | 15 | −3 | 3, 1, 1 |

The intervals are full. The [verifier](check_interval_projection.py) recomputes all six nontrivial port spectra from the two edge lists. Each turn's last numerical value is one minus twice the sum of the two marks used. Thus if $`d_e`$ sums the marks at the ends of an edge,

```math
z_e=1-2d_e,\qquad
\sum_e d_e=t+5u,\qquad
\lvert N\rvert\le t+3u.
```

If $`t+u>0`$ then $`N`$ is nonempty. We have $`w(N)=2(t+5u)-\lvert N\rvert`$ and $`w(E(K))=m-\lvert N\rvert+w(N)`$. Consequently

```math
6\le m+\lvert N\rvert-4(t+5u)\le m-3t-17u,
```

proving the claim at the start. No cubic restriction is imposed on the vertices left unchanged. In particular the result applies when the host contains such an assembly with further edges or vertices.

## 3. A simultaneous test for every simple cycle

For integers $`p\le q`$ with $`s\mid q-p`$, consider the condition

```math
[p\lvert C\rvert,q\lvert C\rvert]_s
\ \subseteq\ [A(C),B(C)]_s
\quad\text{for every simple cycle } C\text{ of }K. \tag{3}
```

This is a statement about the given menus. It is stronger than needed if we care only about dyadic cycles.

A weighting is **conservative** if every simple cycle has nonnegative weight. For any weighting $`x`$ we can test this by taking the negative edges $`N_x`$ and their odd-degree boundary $`T_x`$. Conservativity is equivalent to $`N_x`$ being a minimum-cost $`T_x`$-join for costs $`\lvert x_e\rvert`$. Indeed a negative cycle improves the cost by symmetric difference, and a cheaper join would have an even symmetric difference of negative total weight with $`N_x`$. This is the standard join criterion, see [Sebő, Undirected Distances and the Postman-Structure of Graphs](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/jctb90undirdist.pdf).

**Test.** Condition (3) holds exactly when

1. $`p-a_e`$ and $`b_e-q`$ are both conservative, and
2. the integral weights $`y_e=2(a_e-p)`$ sum to zero modulo $`2s`$ on every simple cycle.

The two join tests give exactly the endpoint inequalities. The second condition aligns the progressions. For $`s=1`$ it follows from integrality of the physical lengths.

Here is a finite residue test using the [unsigned cycle lattice of Averkov, Chavez, De Loera and Gillespie](https://arxiv.org/abs/2002.01001v2). Ignore bridges and group edges by having identical membership in every simple cycle. For each such series class $`S`$, require $`s\mid y(S)`$. Also check the modulus $`2s`$ on all fundamental cycles of a spanning forest.

To see necessity, take $`e=uv`$ in $`S`$. In $`K-e`$ the edges separating $`u`$ from $`v`$ are precisely $`S\setminus\{e\}`$. An edge in every cycle through $`e`$ occurs in no cycle avoiding $`e`$, since it is then a bridge of $`K-e`$. By the edge form of Menger's theorem there exist two $`u`$–$`v`$ paths sharing exactly those edges. Give the separating edges capacity two and every other edge capacity one, so every separating cut has capacity at least two. Add $`e`$ to both paths. The sum of their cycle incidence vectors minus the incidence vector of their symmetric difference equals twice the indicator of $`S`$. The symmetric difference decomposes into cycles, proving the required divisibility.

Conversely write any cycle as a binary sum of fundamental cycles. The difference between its incidence vector and the ordinary sum has an even constant value on each series class and vanishes on bridges. The two tests give the desired residue.

### Consequences and a rigidity boundary

* Take $`p=q=L`$ a power of two and $`K`$ of minimum degree three, smaller than a least counterexample. Then (3) is impossible inside that counterexample, since a dyadic cycle of $`K`$ would lift to a simple dyadic cycle. One degree-two exception is also allowed if $`2\lvert V(K)\rvert`$ is smaller than the host order. Join two copies at the exceptional vertices by a bridge and use minimality. For dyadic cycles alone it suffices to use the residue test with $`p`$ shifted by any integer $`h`$ satisfying $`s\mid4h`$, while retaining the original endpoint tests.
* Taking $`p=2,q=3,s=1`$ lets every cycle with $`2r\le 2^k\le3r`$ and $`r=\lvert C\rvert`$ lift to a power-of-two cycle. This applies even if some individual turns or joining paths miss their proportional targets.
* For example, take ordinary edge replacements in any simple graph. Give a matching of edges fixed length $`L+1`$ and every other edge a choice of $`L-1`$ or $`L`$, where $`L\ge2`$. On each cycle the matching uses at most half the edges. The remaining edges can therefore absorb the excess.
* If every menu is fixed and $`p=q=L`$, the two endpoint tests force both signs of $`a_e-L`$ to be conservative. The same two-path proof above over the integers shows the sum of $`a_e-L`$ vanishes on every series class. On a three-edge-connected kernel all classes are singletons. In particular for ordinary subdivisions, exact scaling on **all** cycles forces uniform edge lengths. This argument says nothing comparable about scaling only dyadic cycles.

## 4. Three ports with pair-dependent paths

For a concrete obstruction to requiring one common center, consider the second graph in the Markström table used in [Fang's reproduction package](https://zenodo.org/api/records/25118064/files/erdos-64-reproduction.zip/content). Fang shows that the uniform subdivision obstruction with at most one degree defect is insufficient on this example. The existence of 16-cycles in the graph is already known.

Use the following four regions on the exact zero-based labels in the table. Each entry is a list of vertices on a path, including its two ports.

| Region | First pair | Second pair | Third pair |
| --- | --- | --- | --- |
| A | 6 1 11 5 | 6 8 12 14 | 5 3 15 14 |
| B | 9 20 21 13 | 9 20 21 7 | 13 21 20 7 |
| C | 10 18 19 4 | 10 18 19 2 | 4 18 19 2 |
| D | 23 16 22 0 | 23 22 16 17 | 0 22 16 17 |

Take joining edges $`(6,7),(9,2),(5,4),(10,0),(23,14),(13,17)`$. They give one edge for each pair of regions. The first region uses a 9-cycle. The other three use a triangle with two pendant edges each. The table supplies length three for any requested turn. Thus a simple cycle of length $`r`$ in the projected $`K_4`$ lifts to a simple cycle of length $`4r`$. The use of an unchosen port on a path is permitted because the regions are disjoint. The [verifier](check_interval_projection.py) reconstructs the graph from its graph6 string, checks the turns and joins and checks every quadrilateral in both directions.

### Local possibilities

Here is a small catalogue for searching for such regions. Take the union of one simple path of length $`d`$ for each pair of three distinct ports. Keep exactly the used edges. Assume maximum degree three, port degrees at most two, and no cycle of length four or eight. Count up to graph isomorphism preserving the set of ports. Paths for different pairs can intersect, including at the third port.

| Length | No degree-two ports | One | Two | Three | Total |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 2 | 2 | 2 | 7 |
| 4 | 3 | 2 | 8 | 11 | 24 |

The verifier walks the three turns in cyclic order, trying each previously numbered vertex and at most one newly numbered vertex at each step. It enforces simplicity separately on each turn. Relabeling by order of first appearance proves coverage. For isomorphism it tries all orders of the ports, then repeatedly takes the first numbered vertex with unseen neighbors and tries all orders for those neighbors. The minimum resulting adjacency encoding is independent of labeling. A second search by assembling the three paths separately and testing port-preserving isomorphism agreed on both rows.

Length four has a separate useful interpretation. Allow two regions to share a port instead of joining their ports by an edge. Suppose a shared port belongs only to those two regions, at least one of which has degree one there. All other intersections are forbidden. Suppose each of the three ports per region is shared by exactly two regions, giving a simple projected graph. A turn of length four per visit still gives a simple physical cycle of four times the length. At an unused interface, at most one side can pass internally through its port, since a degree-one vertex cannot be internal to a simple path. At a used interface the two paths simply concatenate.

### Girth and the obstruction to branching

If the ambient girth exceeds $`2d`$, each of the three length-$`d`$ paths is a unique shortest path. Any other path of length at most $`d`$ with those endpoints would give a cycle of length at most $`2d`$. Two of the paths meet along an initial segment from their common port, possibly just the port itself, by uniqueness of shortest subpaths.

If all three paths contain a vertex $`x`$, the three distances to $`x`$ must all be $`d/2`$. The subpaths from the ports to $`x`$ have disjoint interiors since each pair concatenates to a simple path. In this case $`d`$ is even and the region is an ordinary subdivided claw. Otherwise remove the three common initial segments, of respective lengths $`s_1,s_2,s_3`$. Their remote ends are distinct and the remaining portions form a simple cycle. Its length is

```math
3d-2(s_1+s_2+s_3)>2d.
```

In particular for $`d=4`$ and girth at least nine, the other possibilities are a 12-cycle with three ports, or a 10-cycle with one pendant edge. In the shared-port interpretation the non-claw regions then induce a pseudoforest in the projected graph. Every edge between them has a degree-one port on at least one side, and each such region has at most one of those ports. Charge the edge to such a side. Each connected component has at most as many edges as vertices.

## Checks, scope and sources

From the repository root run

```sh
python3 research/erdos-gyarfas-conjecture/check_interval_projection.py
```

The script uses the Python standard library with assertions enabled. It checks the two catalogue rows, the displayed routing and the two attached path spectra. It does not verify the general mathematical argument. No independent mathematical review or formal verification.

The [earlier source comparison](MIXED-LENGTH-SOURCES.md) covers the original target, the uniform projection method and the previous archive. A further public screen on 12 December, 20:11–20:40 UTC, looked for T-joins, turn costs, trivalent ports, cycle lattices, four-edge subdivisions, conservative weights and mixed interval gadgets. The screen included GitHub code, issues and PRs, [Hexagon](https://hexagonmath.org/api/v1/works?q=four-edge%20subdivision&per_page=100), [DataCite](https://api.datacite.org/dois?query=%22Markstr%C3%B6m%22%20AND%20%224-subdivision%22), OpenAIRE and supplementary files. It is not a priority determination.

* [Daniel Garcia, arXiv 2609.04686](https://arxiv.org/abs/2609.04686) and [Zenodo version 22180583](https://doi.org/10.5281/zenodo.22180583) specify Exoo's pieces and spectra. The downloaded supplement matched the record checksum. [Olsen's research note at 9a6cf9b78](https://github.com/mcolsen/erdos-gyarfas/blob/9a6cf9b78a30671806d5a72b6849e2889852e3b2/chat/provenance/eg_gadget_research_note.md) already gives the exact interval for mixed triangle, seven- and fifteen-vertex pieces, with a parity obstruction on selected cores. The density argument here uses the global join inequalities and permits untouched vertices.
* [Fang v2, 12 December](https://doi.org/10.5281/zenodo.25118064), `7 and the file `check_binary_examples.py` in the reproduction package, use the [Austegard table](https://github.com/oaustegard/experiments/blob/main/erdos-gyarfas/note.html). The local routing above concerns one finite obstruction. The obstruction from fixed short-cycle cutoffs in §11 still applies to uniform two-edge subdivisions.
* [EvanDashRust's balanced models](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/reviewer/balanced_obstructions.md) use equal sums on opposite edges of a subdivided $`K_4`$ and exhibit obstructions. The [uniform core search](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/parity/uniform_core.py) uses fixed, disjoint interiors for all selected paths. [Open Math Agents PR 270165](https://github.com/lefttosolve2/open-math-agents/pull/270165) treats specified turns in pentagon packings. [The compatible-cycle investigation](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7659067326) concerns lengths on the base. This note gives sufficient conditions to realize a prescribed window on the physical graph.
* A [Jules-generated proof claim from August](https://github.com/flouzzy/erdos-problems/pull/308) lacks the step from the number of return edges to a dyadic length. For example, its two return distances 9 and 4 give linked lengths 10, 5 and 7. A positive trace for a return walk also does not imply simplicity. The [later manuscript by Charles Edou Nze](https://github.com/flouzzy/erdos-problems/blob/b020392af161e2dc1d80fd6cab8441e724c430d9/preprints/04-Erdos-Gyarfas/erdos_gyarfas_cycle_lengths.tex#L360-L364) records the problem as open.
