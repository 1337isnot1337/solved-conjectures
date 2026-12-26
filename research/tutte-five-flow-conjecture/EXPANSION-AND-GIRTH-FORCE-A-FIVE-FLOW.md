# A five-flow from expansion and girth

Let $`G`$ be a finite connected simple bridgeless cubic graph of girth $`g`$. Its edge expansion is $`h=\min_{0<|A|\le |V(G)|/2}|\delta A|/|A|`$. Then

```math
                         gh\ge1440
      \quad\Longrightarrow\quad G\text{ has a nowhere-zero five-flow}.       \tag{EG1}
```

There is no bound on the oddness or the order of $`G`$. In fact, for **each** two-factor one can select one mark on each odd circuit so that **every balanced choice of five-unit terminal demands** is routable after the marked blocks are contracted. Thus all the choices respecting the planted pairing work. The more local criterion below can apply when the ordinary girth is small. Bounds in terms of the number of odd circuits and the width of cuts separating them are given in [Steffen, Theorems 1 and 2](https://arxiv.org/pdf/math/0607077#page=2).

## Six intervals that protect a mark

Choose a two-factor $`F`$ and orient each of its circuits cyclically. Such factors exist by Petersen's theorem. Write $`T`$ for the successor permutation on $`F`$ and $`M`$ for the involution given by the complementary perfect matching. Fix an integer $`m\ge1`$. For a prospective mark $`v`$ form the following abstract tree.

* Its central interval consists of the vertices from $`T^{-m-2}v`$ through $`T^{m+2}v`$.
* For $`i=-2,-1,0,1,2`$ add the matching edge from $`T^iv`$ to $`u_i=M(T^iv)`$ and the interval from $`T^{-m}u_i`$ through $`T^mu_i`$.

Call $`v`$ admissible if this tree maps injectively into $`G`$. The embedded tree need not be induced. The vertex map is locally injective because the factor incidences and the matching incidence are distinct. Every path in the abstract tree has length at most $`2m+6`$ and uses at most two matching edges. A repeated vertex would give a closed nonbacktracking walk containing a simple cycle of at most that length using at most two matching edges. In particular **every vertex is admissible when the cycles with at most two matching edges all have length greater than $`2m+6`$**. This includes the case $`g>2m+6`$.

Suppose each odd circuit has at least $`288m+168`$ admissible vertices. Make potential marks in distinct odd circuits conflict when their embedded trees meet. For each of the six intervals, its center as a function of the mark is a permutation, either the identity or $`MT^i`$. Two intervals with radii $`r_i,r_j`$ can intersect only on the same factor circuit with centers at factor distance at most $`r_i+r_j`$. At most $`2(r_i+r_j)+1`$ second marks are possible for a fixed first mark and a fixed pair of interval indices. Since the six radii sum to $`6m+2`$, the conflict degree is at most

```math
 \sum_{i,j}\bigl(2(r_i+r_j)+1\bigr)=144m+84 .
```

Haxell's independent transversal theorem now selects one admissible mark per odd circuit with pairwise disjoint trees. When every circuit is even the factor is already three-edge-colourable together with its complementary matching. [Graf and Haxell, *Finding Independent Transversals Efficiently*, Theorem 1](https://arxiv.org/pdf/1811.02687#page=1).

## A deficient cut would have too many vertices

At each selected mark $`v`$ the marked block is $`B(v)=\{T^{-1}v,v,Tv\}`$. Use the [odd-circuit routing construction](A-POLYNOMIAL-SIZE-ROUTING-CERTIFICATE-IN-THE-ODDNESS.md): besides these blocks it contracts the dimers in the unmatched part of the factor. The five neighbors of a block outside it are the two next vertices on the central interval and the three matching mates of its vertices. They are distinct by admissibility. Whenever a connected set $`A`$ strictly contains $`B(v)`$ it contains at least one of these neighbors $`w`$.

The four vertices $`B(v)\cup\{w\}`$ span a subtree with six outgoing branches in the selected tree. Each supplies a path to at least $`m`$ new vertices, disjoint from the other five outside the four vertices. Indeed, if $`w`$ is a matching mate, its two factor directions each supply $`m`$ vertices. If it is one of $`T^{\pm2}v`$, use the continued central interval and its matching edge into the corresponding outer interval. Each of the remaining four branches can continue along its own interval. The six paths use distinct edges even at their starting vertices.

Take any cut of the contracted graph and lift its smaller side, measured by original vertex count, to $`G`$. Each connected component $`A`$ of this lifted shore is a union of complete contracted blocks. Put $`q`$ equal to the number of marked blocks in $`A`$ and $`w_A=|\delta A|`$. For $`q=0`$ there is nothing to prove. If $`A`$ is just a marked block then $`q=1`$ and $`w_A=5`$. Otherwise the preceding construction supplies $`q`$ disjoint four-vertex subtrees and $`6q`$ edge-disjoint paths. At most $`w_A`$ of these paths leave $`A`$. Counting the vertices on intact paths gives

```math
              |A|\ \ge\ 4q+m(6q-w_A).                                  \tag{EG2}
```

If $`h(m+4)\ge5`$ then $`w_A\ge5q`$: a smaller boundary would give $`|A|>(4+m)q`$ and $`w_A\ge h|A|>5q`$. Summing over components, the cut has size at least five times the number of terminals on the chosen shore. In particular, for the minimum terminal cut function one has
```math
       \lambda(U)=5\min\{|U|,|T_{\rm term}\setminus U|\}.
```
The reverse inequality comes by isolating all degree-five terminals on the smaller terminal side. Consequently every assignment with an equal number of positive and negative demands of magnitude five passes all the integral transshipment tests. Assign opposite signs within each prescribed pair and apply the marked routing construction to obtain the five-flow.

This proves the local criterion under the stated admissible-vertex count and $`h(m+4)\ge5`$. More generally, if disjoint trees have been selected and the graph lacks a five-flow, some connected smaller component as above satisfies $`w_A<5q`$ and $`w_A/|A|<5/(m+4)`$. Both its shores contain a cycle: they have more than $`w_A`$ vertices by (EG2) and the smaller-side choice, whereas a nonempty cubic forest shore has boundary equal to its order plus twice its number of components.

For (EG1) take $`m=\max(1,\lfloor 5/h\rfloor-3)`$. One has $`h\le2`$ by taking the two ends of an edge. For $`h>1`$ the chosen $`m`$ equals one and $`1440/h\ge720>456`$. For $`h\le1`$ one has $`m\le5/h-3`$, whence $`288m+168\le1440/h`$. Thus the girth guarantees both admissibility and enough candidates on each odd circuit, and $`h(m+4)>5`$ by construction. In particular, along any sequence of counterexamples with girth tending to infinity the edge expansions must tend to zero at least as fast as $`1440/g`$. The theorem leaves open cubic graphs with poorer expansion and factors with too few admissible mark positions.

In (EG1) bridgelessness is automatic: both sides of a bridge in a cubic graph contain a cycle, so the smaller side has at least $`g`$ vertices and $`hg\le1`$. There is also a spectral sufficient condition. If $`\alpha`$ is the smallest positive eigenvalue of the unnormalized graph Laplacian, testing its Rayleigh quotient on a centered shore indicator gives $`\alpha\le2h`$. Thus $`g\alpha\ge2880`$ suffices.

There is also a restriction on where short cycles must lie. In any counterexample, for the above choice of $`m`$ and every two-factor, some odd circuit has fewer than $`288m+168`$ vertices farther than distance three from every cycle of length at most $`2m+6`$ using at most two matching edges. Indeed a failed local embedding gives such a cycle in the image of the tree. If it uses a matching edge, one end is among the central five vertices. If it uses only factor edges, its factor circuit contains one of the six interval centers, at distance at most three from the prospective mark. Thus all vertices farther away are admissible.

## A lower bound on the number of flows

Under the local criterion, suppose the complementary matching together with the matching of unmarked factor vertices has $`k`$ alternating paths and $`c`$ alternating even circuits. **There are at least $`2^{k+c}`$ distinct nowhere-zero $`\mathbb F_5`$-flows on the original graph**, with a fixed reference orientation. Every one of the independent two-way choices on these paths and circuits gives a vertex signing $`\chi`$ with $`5|\sum_{v\in S}\chi_v|\le3|\delta S|`$ on every shore. We check why the resulting valuations distinguish modular flows.

First orient the cubic graph with unit signed divergence $`\chi_v`$ at each vertex. Such an orientation exists by the weaker cut inequalities $`|\sum_{v\in S}\chi_v|\le|\delta S|`$ and integral transshipment, orienting unused even-degree edges on Euler tours. If a cut has $`a`$ outgoing and $`b`$ incoming edges in this orientation, then $`a-b=\sum_{v\in S}\chi_v`$. The stronger inequalities give $`4a-b\ge0`$ and $`4b-a\ge0`$. These are precisely the cut conditions for an integral circulation taking values from one through four. It induces the chosen vertex signs.

For two such integer flows $`f,g`$ written in the fixed reference orientation, equal residues on an edge imply
```math
     \mathop{\mathrm{sgn}}(f_e)-\mathop{\mathrm{sgn}}(g_e)
                     =2(f_e-g_e)/5 .
```
Indeed the signed representatives lie in $`\{\pm1,\pm2,\pm3,\pm4\}`$. Taking divergences gives the same vertex signs for the two flows. Hence two distinct signings counted above give distinct modular flows.

## Locating equality in the balanced valuation

If $`h(m+4)>5`$, every component in (EG2) with a mark and more than three vertices has $`w_A>5q`$. Indeed $`w_A\le5q`$ would give $`|A|\ge(4+m)q`$ and hence $`w_A>5q`$. An unmarked nonempty component also has positive boundary.

Fix any signs $`\chi_x\in\{-1,1\}`$ alternating along the matching and the matching of unmarked vertices on the factor, as in the marked routing construction. Its path endpoints have opposite signs, and (EG1)'s local routing conclusion certifies the valuation $`(5/3)\chi`$. **This valuation is strict on every nonempty proper cut exactly when none of the marked three-vertex blocks is monochromatic.** Here the local criterion with strict expansion suffices even without the global girth bound.

Indeed if $`l`$ of the crossed edges belong to the factor edges contracted in the marked construction, the [balanced valuation estimate](A-POLYNOMIAL-SIZE-ROUTING-CERTIFICATE-IN-THE-ODDNESS.md#from-the-two-factor-to-unit-routing) gives $`5|\sum_{x\in S}\chi_x|\le3w-2l`$ at width $`w`$. A tight cut must therefore have $`l=0`$. Its smaller vertex side is a union of complete blocks. On that side the matching cancellations give $`2|\sum_{x\in S}\chi_x|\le w+|d|`$, where $`d`$ is its sum of marked signs. Equality in the valuation at width $`w`$ requires $`5|d|\ge w`$. As $`|d|`$ is at most the number of marks there, the strict component bounds force the whole smaller side to consist only of isolated marked blocks. If there are $`q`$ such blocks its width is $`5q`$ and it has $`3q`$ vertices. Tightness forces all these vertices to carry the same sign. Conversely a monochromatic marked block itself gives equality at width five. Since there are finitely many cuts, strictness lets one increase the common absolute weight slightly above $`5/3`$. The balanced valuation theorem then gives a circular flow of value strictly less than five with these signs. [Balanced valuations for circular flows, Theorem 1.2](https://doi.org/10.1002/jgt.22746).
