# Counting cubic five-flows with two choices of exceptional incidence

Let $`G`$ be a connected loopless cubic multigraph. At each vertex choose one incidence that must carry the repeated current in a nowhere-zero five-flow. The exceptional current can use either other incidence. These choices leave the vertex bisection and the edge magnitudes free.

Contract each component formed by edges chosen at neither end. Subdivide each edge chosen at both ends once, including loops created by contraction. Call the resulting multigraph $`B`$, discarding the edges used in the contractions. Let $`K`$ be its loopless simplification, retaining its vertices. With $`d=|E(K)|-|V(K)|+1`$, the exact number of five-flows respecting the lists can be computed using at most $`2^d`$ binary quadratic sums, each evaluable in polynomial time. A solution can be recovered within the same bound up to a polynomial factor. When $`K`$ is a tree, a single binary linear system suffices regardless of its order or the number of parallel edges of $`B`$.

There is also a sufficient test using the girth of $`K`$. After the two linear tests below have passed, write $`\ell`$ for the codimension imposed by the second test inside the solution space of the first. If $`d>0`$ and the girth of $`K`$ is at least $`2d+2\ell+2`$, a physical five-flow exists. More generally a failed list that passes the linear tests exhibits an even subgraph of $`K`$ whose binary adjacency form has small rank on the remaining space.

## The physical switch equations

Write the three outward currents as $`(a_v,a_v,-2a_v)`$ and $`a_v=2^{z_v}`$ in $`\mathbb F_5^\times`$. Any three nonzero residues that sum to zero have exactly this form. With indicator $`s_v(e)`$ of the exceptional incidence and orientation $`u\to v`$, the edge test is $`z_v-z_u=2+s_v(e)-s_u(e)\pmod4`$. For any consistent exceptional choices there are four solutions, obtained by adding a common constant to the potentials. These represent four distinct physical flows. The fixed-magnitude reduction uses the same local equation. [Perfect matchings on a prescribed magnitude cut](ALL-CUBIC-FIVE-FLOWS-BY-MATCHINGS-ON-A-MAGNITUDE-CUT.md).

Take signed sums around a fundamental cycle basis, writing $`L:(\mathbb Z/4)^E\to(\mathbb Z/4)^r`$ for this map, $`r=|E|-|V|+1`$. Its kernel consists of gradients, over either $`\mathbb Z/4`$ or $`\mathbb F_2`$, by integration on the spanning tree. Label the two possible incidences at each vertex by zero and one. Form the right side of the edge test with all choices zero. Let $`b`$ be minus its vector of cycle sums and let column $`v`$ of $`D`$ consist of the cycle sums of its change on switching the choice at $`v`$. The exact equation is

```math
                         Dx=b\pmod4,\qquad x_v\in\{0,1\}.                \tag{QS1}
```

Reduction modulo two is denoted by a bar. Column $`v`$ of $`\bar D`$ is $`\bar L`$ of the **forbidden** incidence's edge. Indeed the change toggles the two allowed incidences, and all three at $`v`$ together form a cut. Solve $`\bar D x=\bar b`$ and take a binary witness $`x_0`$ if it exists.

There is a canonical identification of $`\ker\bar D`$ with the binary cut space of $`B`$. Its edges correspond to the switch variables at the original vertices. The total parity of switches over each physical edge must be a gradient on $`G`$. The potential is constant on every contracted bag. A singly chosen edge carries its bag potential difference. On a twice chosen edge, the sum of the two switch bits must give that difference, which is exactly the condition for the two bits to extend the potential through the subdivision vertex. These arguments apply to coincident bag endpoints, including a singly chosen loop, where the switch bit must vanish. Take one bag potential zero to parametrize cuts injectively by the remaining vertex bits.

## The quadratic part has exactly the simple cycle rank

For $`t\in\ker\bar D`$, identify its entries with zero or one and let $`x_0\oplus t`$ denote bitwise addition. The half residual

```math
               q(t)=\tfrac12\bigl(D(x_0\oplus t)-b\bigr)\pmod2
```

is well-defined, since its entries are even modulo four. For two cuts $`t,u`$ its polarization is

```math
            q(t+u)+q(t)+q(u)+q(0)=\bar D(t\odot u),                     \tag{QS2}
```

where $`\odot`$ denotes entrywise multiplication. This follows from the carry of two bits; the factor $`1-2(x_0)_i`$ on a switched coordinate is odd. In particular $`q`$ is a vector of affine quadratic polynomials in independent bag potential bits.

The products of cuts span exactly the vectors constant on each nonloop parallel class, with zero loop entries. Every product has that property. Conversely the product of the stars of two adjacent distinct vertices is the indicator of their entire parallel class. This space contains $`\ker\bar D`$, with dimensions $`|E(K)|`$ and $`|V(K)|-1`$, respectively. Thus the span $`W`$ of all polarizations in (QS2) has **dimension exactly $`d`$**. In particular the quadratic equations modulo $`W`$ are affine. Solve $`q(t)=0\pmod W`$ by elimination. If this test passes, write its solution space as $`t_0+H`$ with $`\dim H=h`$. The number of accepted exceptional choices is

```math
            2^{-d}\sum_{\chi\in W^*}\ \sum_{v\in H}
                      (-1)^{\chi(q(t_0+v))}.                             \tag{QS3}
```

Multiply by four for the physical count. The inner sum is that of a binary affine quadratic. If the quadratic minus its constant term is nonzero somewhere on the radical, translation by that vector cancels the sum. Otherwise splitting off pairs of variables with nonzero polar product gives a signed power $`\pm 2^{h-R/2}`$, where $`R`$ is the polar rank. Each pair contributes twice a sign, as direct summation over its two bits shows. This is polynomial-time row reduction. Constraining another bag bit adds a linear equation, so the same procedure recovers a solution one bit at a time.

A character $`\chi\in W^*`$ assigns one bit to each edge of $`K`$ by evaluating $`\chi\bar D`$ on its parallel-class indicator. These bits give precisely the even subgraphs of $`K`$, because they annihilate its cuts. If $`C`$ is the resulting edge set, the polar product on potentials $`z,z'`$ is

```math
         \sum_{ij\in C}(z_i+z_j)(z'_i+z'_j)=z^{\mathsf T}A_C z',
```

where $`A_C`$ is the binary adjacency matrix. Its diagonal terms cancel by even degrees. Constants lie in its radical, so passing to rooted potentials preserves rank. In (QS3) this form is restricted to $`H`$. If every nonempty $`C`$ has restricted rank at least $`2d`$, the sum of absolute values of all nonconstant terms is at most $`(2^d-1)2^{h-d}<2^h`$. Consequently failure requires a nonempty $`C`$ with restricted rank at most $`2d-2`$. A shortest cycle in this subgraph is induced in it. Its binary adjacency matrix has nullity at most two, by the recurrence around the cycle. Restriction to a subspace of codimension $`\ell`$ lowers rank by at most $`2\ell`$. This proves the girth test.

The signed bisection of the resulting ordinary currents is recovered from their odd representatives. Every unrestricted physical flow is counted by exactly $`2^{|V|}`$ lists, since either repeated incidence can be the forbidden one at each vertex. A hypothetical counterexample must therefore, for **every** list, either fail a linear test or exhibit the low-rank even subgraph above. The cycle-rank bound here concerns a selected list; the argument gives no universal bound for finding a successful one.

## Paths, perfect matchings, and a second algorithm

Let $`H_0`$ be the spanning subgraph of edges forbidden at neither endpoint, and $`c`$ its number of components. The first parity test passes **exactly when $`H_0`$ is bipartite**. The obstruction space for that linear test consists of binary cycles supported on $`H_0`$, since the columns of $`\bar D`$ are the images of all other edges. On each circuit of $`H_0`$ its vertices have both allowed incidences on the circuit. Summing the edge equations modulo two therefore gives its length modulo two.

There is a second exact algorithm costing $`2^{c-1}\mathrm{poly}(|V|)`$. In the cut parametrization of $`B`$, fix the relative potentials on the $`c`$ original bags. Each subdivision vertex now independently switches just the two half-edges of its own physical edge. These switches have disjoint supports, so (QS2) vanishes on their span. The remaining equations are affine and elimination counts their solutions. Both algorithms also allow singleton lists: omit the fixed vertices' switch variables and use their prescribed contributions in $`b`$. Count one appearance of its forbidden edge at each free vertex and none at a fixed vertex. Contract the zero-appearance edges and subdivide the twice-appearing edges. The parity equations still use (QS1); the simple bipartiteness test above assumes two choices at every vertex.

In fact the smallest possible $`c`$ over all two-choice lists passing the parity test equals the fewest paths in a vertex-disjoint spanning path cover of $`G`$, counting isolated vertices as paths. In one direction $`H_0`$ has maximum degree two, so remove an edge from each cycle. Conversely, given a path cover, first forbid any incidence off the paths at each vertex. Every path stays in $`H_0`$. If an odd cycle occurs, select an edge of that cycle outside the specified paths and forbid it at one endpoint $`v`$. The previous forbidden edge at $`v`$ can be newly retained only if its other endpoint previously had degree at most one in $`H_0`$: on a retained cycle or at any degree-two vertex that third edge would already be forbidden there. Hence a newly retained edge attaches the opened cycle to a different path, and creates no cycle. This removes the odd cycle while preserving the given paths. Repeat.

These bounds give two tests with explicit permissions on the original graph.

- For a spanning cover by $`k`$ paths, allow every exception at an endpoint or singleton and require each internal vertex to use one of its two path incidences. Fix the exceptional choices at the at most $`2k`$ endpoints and singletons. The paths remain in the ordinary bag graph, so all accepted physical flows can be counted in $`3^{2k}2^{k-1}\mathrm{poly}(|V|)`$. Wiring between paths can have arbitrary size.
- For a perfect matching $`M`$, forbidding its incidences everywhere forces every circuit of $`G-M`$ to be even, by the parity test. Thus this choice fails on **every** cubic graph without a three-edge-coloring, including flowable ones. If matching incidences are allowed to be exceptional on a prescribed set of $`p`$ vertices, specify exactly which of them use the matching incidence. The others each have two choices on their factor circuit. All factor circuits remain within bags, so the full count with these permissions costs $`2^{p+c_F-1}\mathrm{poly}(|V|)`$, where $`c_F`$ counts the circuits of $`G-M`$. Each odd circuit must use an odd number of matching exceptions, by summing its parity equation.

## Choosing the lists to pass every first parity test

In every connected loopless cubic nonbipartite graph, fix arbitrary exceptional incidences on **any independent vertex set** $`U`$. At all other vertices start from arbitrary exceptional incidences. One can offer a second choice to distinct free vertices so that the binary switches on them realize every cographic parity target exactly once. In particular the lists can be chosen so that the first linear test passes for every right side, even with the choices on $`U`$ held fixed.

Write $`g_e=\bar L(1_e)`$. At a free vertex the two possible changes from its initial choice have as their columns two of the three incident $`g_e`$. These span the third by the star relation. For a family of free vertices, its available columns therefore span the images of all incident edges. Removing the columns incident to $`V\setminus Y`$ leaves quotient dimension $`\beta(G[Y])`$, where $`\beta`$ is cycle rank: a dual binary cycle vanishing on the removed columns must lie wholly in $`Y`$.

Rado's independent-transversal criterion gives a basis using distinct free vertices provided $`\beta(G[U\cup S])\le |S|`$ for every subset $`S`$ of the free vertices. This is the partial-transversal rank formula: every omitted group costs at most one rank. To verify it, consider an induced component with $`u`$ fixed and $`t`$ free vertices. If $`u<t`$, its cycle rank is at most $`\lfloor (u+t)/2\rfloor+1\le t`$ by the cubic degree bound. If $`u>t`$, its edges all meet the free vertices, so its cycle rank is at most $`2t-u+1\le t`$. At equality $`u=t`$, rank exceeding $`t`$ requires $`3t`$ edges, saturating all degrees. This would be the entire connected graph, bipartite between its two equal classes because the fixed vertices are independent. Summing proves the criterion. The independent columns selected by Rado are actual changes on distinct vertices, hence can be toggled independently. In a cubic bipartite graph the same proof applies unless the entire part is fixed; in that case even the number of remaining binary switches is less than the cycle rank. [Rado, *A theorem on independence relations*](https://doi.org/10.1093/qmath/os-13.1.83).

## A Hamiltonian graph can require many bags for a specified flow

For an actual flow $`f`$ let $`R_f`$ consist of the edges carrying the repeated current at both ends. The edges forbidden twice in any compatible list form a matching in $`R_f`$. If there are $`j`$ such edges and $`n=|V(G)|`$, then $`n-j`$ distinct edges were forbidden, leaving $`n/2+j`$ edges in $`H_0`$. Hence every compatible list needs at least $`n/2-\nu(R_f)`$ bags, where $`\nu`$ denotes the maximum matching size.

For every $`t\ge1`$ there is a Hamiltonian simple cubic bipartite graph of order $`6t`$ and an actual flow whose minimum compatible bag count is exactly $`t`$. Start with the complete bipartite graph on row vertices $`A_0,A_1,A_2`$ and column vertices $`B_0,B_1,B_2`$. Direct all edges from rows to columns and take the current matrix

```math
                     \begin{pmatrix}4&3&3\\3&1&1\\3&1&1\end{pmatrix}\pmod5 .
```

All row and column sums vanish. The doubly repeated edges induce a four-cycle with the two isolated sites $`A_0,B_0`$. Form a cyclic cover on $`t`$ sheets by shifting the sheet index by one along one oriented edge of a Hamilton cycle and by zero on every other edge. Following that Hamilton cycle moves by one sheet up to sign, so its lift is a spanning cycle. The lifted flow has at least $`2t`$ isolated sites in $`R_f`$, giving the lower bound $`t`$. For equality forbid $`A_1B_1,A_2B_2`$ at both ends, $`A_0B_1`$ at $`A_0`$, and $`A_1B_0`$ at $`B_0`$. These incidences all carry repeated currents. The retained base edges form the path $`A_1B_2A_0B_0A_2B_1`$, whose preimage has exactly $`t`$ components. Thus even on graphs admitting one-bag lists, testing all bounded-bag lists can miss individual physical flows. The family itself has five-flows.

The [physical count verifier](verify_quadratic_incidence_lists.py) compares the quadratic sums against direct five-flow enumeration on all 819 lists of the cubic dipole, the complete graph on four vertices, and the complete bipartite graph with three vertices per side. It also tests 65 Petersen lists, including examples that pass both linear tests and still have zero count. It checks the second algorithm on those same lists and on 96 lists with fixed incidences.
