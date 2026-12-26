# Independent edge prescriptions in two-tree displays of cyclic width eleven

There are arbitrarily large cubic two-tree displays of girth and cyclic edge connectivity **exactly eleven** with the following property. Partition their $`n`$ sites into $`n/95`$ pieces. After the graph is fixed, choose **any one of 52 eligible physical edges in each piece** and prescribe its current in $`\mathbb F_5`$ independently. Give every edge one forbidden value and prescribe any vertex divergences summing to zero in $`\mathbb F_5`$. Every prescription extends, provided each specified current avoids its own forbidden value. In particular, when all forbidden values and divergences are zero, the graph has a nowhere-zero $`\mathbb F_5`$-flow for every choice of nonzero prescribed residues.

The family uses the previously checked 33-port tree pair. The new steps allow arbitrary demands inside both trees, identify 26 possible socket positions per piece, and solve the resulting two-element lists on the graph joining the pieces. [The tree-pair coefficient and cyclic-width proof](TWO-TREES-REALIZE-EVERY-FIVE-FLOW-BOUNDARY-SUM.md#a-full-boundary-fragment-at-girth-and-cyclic-connectivity-eleven).

## What a coefficient of the product of edge currents certifies

Fix edge orientations on a connected graph and choose coordinates $`x_1,\ldots,x_r`$ on its circulation space over $`\mathbb F_5`$. Let $`\ell_e`$ be its current on edge $`e`$ in these coordinates. Given a balanced demand, one unrestricted assignment with that demand exists by routing on a spanning tree. All assignments with that demand therefore have edge values $`c_e+\ell_e(x)`$ for fixed shifts $`c_e`$. If edge $`e`$ must avoid $`h_e`$ values, the avoidance polynomial has leading homogeneous part $`\prod_e\ell_e^{h_e}`$. Its nonvanishing in

```math
                 \mathbb F_5[x_1,\ldots,x_r]/(x_1^5,\ldots,x_r^5)
```

guarantees success for **all** those lists and all balanced demands. Indeed a surviving highest-degree monomial has each exponent at most four, so the Combinatorial Nullstellensatz applies on the five-element coordinate grids. The ideal is invariant under changes of basis by the fifth-power identity. Fewer forbidden values can be enlarged to the stated sizes. With one forbidden value per edge this implies $`\mathbb Z_5`$-connectivity. This is a stronger objective than finding a single ordinary flow. [Alon's Combinatorial Nullstellensatz](https://doi.org/10.1017/S0963548398003411) · [Jaeger, Linial, Payan and Tarsi on group connectivity](https://doi.org/10.1016/0095-8956(92)90016-Q).

In a pair of trivalent trees with $`d`$ sockets choose one reference socket and use the other $`m=d-1`$ socket currents as coordinates. Up to signs, the reference form is $`X=\sum_i x_i`$, and each internal tree edge gives the descendant sum $`X_S=\sum_{i\in S}x_i`$. Put $`I=\prod_S X_S`$ over both trees' internal edges with multiplicity. For a socket $`j`$ let $`L_j=x_j`$ or $`X`$ at the reference socket. Define

```math
 C_j=[x_1^4\cdots x_m^4]\left(\prod_i x_i^2\right) X^2 I L_j^2.        \tag{1}
```

These weights have total degree $`4m`$. If $`C_j\ne0`$, the closed two-tree display realizes arbitrary balanced demands, one forbidden current per internal tree edge, and two forbidden currents per socket, with the current at $`j`$ fixed to any allowed value. At $`j`$ simply exclude the other four values. The earlier coefficient at the reference root is exactly (1) for $`L_j=X`$.

Now insert one vertex on every socket wire. This gives the open piece used below, with a free exterior incidence at each inserted vertex. Fix its exterior currents and all site demands subject to their total balance. On each inserted vertex, specifying the first socket-half current determines the other by an affine relation. Before any restrictions, the solution space on the connected piece is a translate of the same circulation space. The two half-edge forms on an ordinary socket are both $`L_i`$ up to sign, and their two forbidden values exclude at most two effective currents. At socket $`j`$ a chosen half may be fixed if it and the resulting opposite half both avoid their forbidden values. The four exclusions on this scalar then implement the prescription as in (1). This proves the extension for arbitrary fixed exterior currents and interior demands meeting these conditions.

For the seed pair the first caterpillar order is $`0,\ldots,31`$, the second is $`7+7i\bmod32`$ in positions $`0\le i<32`$, and label 32 is the reference socket. The [exact replay](verify_affine_tree_socket_lists.py) gives $`C_j\ne0`$ at 26 of the 33 sockets. The seven zero coefficients are at $`6,13,15,19,21,23,24`$. Each of the 26 positive tests allows either physical half to be prescribed.

## Choosing a current from two values on each joining wire

Any graph containing **ten edge-disjoint spanning trees** realizes all balanced $`\mathbb F_5`$ demands when each oriented edge has an arbitrary list of at least two allowed values. The reduction is the difference-class contraction used in weighted modulo orientations, with the five-tree bound for uniform differences. [Esperet, de Joannis de Verclos, Le and Thomassé, second proof of Theorem 7](https://arxiv.org/pdf/1701.03366#page=12) · [Jafari, The Modular Nash–Williams Theorem, Theorem 8](https://arxiv.org/html/2610.07034v4).

Retain two values on each nonloop edge. Their difference up to sign is 1 or 2, so each retained list is a translate of $`\{0,s\}`$ in its class $`s`$. On a quotient with $`t\ge2`$ vertices the ten trees project to disjoint connected spanning subgraphs. Hence some class contains at least $`5(t-1)`$ nonloop edges. In that class take a vertex set $`A`$ of minimum cardinality at least two spanning at least $`5(|A|-1)`$ edges. For any partition of $`A`$ into $`j`$ parts, the proper parts together span at most $`5(|A|-j)`$ edges by minimality. At least $`5(j-1)`$ edges cross the partition, giving five disjoint spanning trees on $`A`$ by Nash–Williams–Tutte. Contract $`A`$ and solve the smaller quotient inductively. Assign arbitrary allowed values to internal edges of the other class. The remaining balanced demand on $`A`$ can be realized in its uniform class: subtract the list translations and divide by $`s`$, leaving choices $`\{0,1\}`$. Loops may be assigned any allowed value.

Here is the uniform five-tree argument to make the dependence on the recent orientation theorem explicit. Delete loops. From five disjoint spanning trees choose one uniformly; each edge has inclusion probability at most $`1/5`$. Mix this law with a positive proportion $`\delta`$ of the uniform law on all spanning trees. The resulting edge marginal vector $`p`$ is realized by a law on trees proportional to $`\prod_{e\in T} c_e`$ with all $`c_e>0`$. Indeed, maximize entropy on the distributions with these marginals. A feasible distribution has full support, so the entropy maximizer is positive, and Lagrange multipliers give the product form. Thus $`p_e\le1/5+\delta`$.

In the edge norm with diagonal weights $`1/c_e`$, let $`Q`$ be orthogonal projection onto the orthogonal complement of real circulations. Its diagonal entries are $`Q_{ee}=p_e`$. To see this, take the reduced incidence matrix $`D`$ and $`C=\mathrm{diag}(c_e)`$. Then $`Q=CD^{\mathsf T}(DCD^{\mathsf T})^{-1}D`$. Cauchy–Binet expands $`\det(DCD^{\mathsf T})`$ as the weighted spanning-tree sum, so its logarithmic derivative in $`c_e`$ gives both expressions for $`p_e`$.

Choose an integral assignment $`z`$ lifting the desired divergence. Minimize weighted squared distance to the all-halves vector over $`z+\ker_{\mathbb R}D+5\mathbb Z^E`$. A minimum exists: bounded distance bounds the integral divergence and hence leaves finitely many affine spaces to project onto. Write $`r`$ for the minimizing assignment minus the all-halves vector. It is orthogonal to circulations. Comparing with both changes $`\pm5Q\mathbf{e}_e`$, which stay in the admissible set by a winding shift and a circulation correction, gives

```math
                    |r_e|\le 5Q_{ee}/2\le(1+5\delta)/2 .
```

Take $`\delta`$ down to zero. A bounded subsequence converges at fixed integral divergence to a solution in the unit cube. Total unimodularity of the incidence matrix gives a $`\{0,1\}`$ solution at that same divergence. This is the five-tree special case of Jafari's shifted projection and rounding argument.

## The cubic two-tree family

Take any simple triangle-free 33-regular skeleton $`Y`$ with edge connectivity at least 21. Replace each vertex with the seed piece, assigning its incident joining wires bijectively to the 33 ports in any order. Each piece has $`31+31+33=95`$ sites. The earlier geometric cut proof gives girth eleven and cyclic edge connectivity eleven. The skeleton has ten disjoint spanning trees by the partition criterion.

Fix the demands and forbidden values on the cubic graph, and choose independently one eligible socket half in each desired piece. Aggregate the demands within each piece. A joining wire must avoid its own forbidden value. When an endpoint piece prescribes a half at this wire, its port equation excludes at most one further wire value, precisely the value that makes the opposite half forbidden. Both ends together leave at least two choices for the wire. The ten-tree result supplies all wire values with the aggregate divergences. Every piece then extends independently by (1), with its actual marked half fixed. In the absence of pins the skeleton needs only two disjoint spanning trees, since one forbidden value per edge and arbitrary demands are covered by Jaeger–Linial–Payan–Tarsi, Theorem 3.1.

The whole cubic graph itself is a display of two trees. Give the first spine of every piece to a left side and the second to a right side. Choose two disjoint spanning trees of $`Y`$. Give both ports of each joining wire in the first spanning tree to the left, both in the second to the right, and opposite sides to the ports of every remaining wire. Each port vertex has exactly one neighbor on its own local spine. The induced graphs on the two sides are therefore trees, connected by the socket wires of the global display. As an unbounded family one may use the two bipartite layers of $`\mathbb Z/N\mathbb Z`$, joining left $`i`$ to right $`i+j`$ for $`0\le j\le32`$ and $`N\ge33`$. These are connected 33-regular vertex-transitive graphs, so have edge connectivity 33.

## A limit on leading coefficients in arbitrary girth

The general polynomial test does not make a near-zero obstruction a local one. In any circulation basis of a bridgeless cubic graph, the highest variable of a term order occurs in at least $`g`$ edge forms at girth $`g`$: its basis circulation has a cycle in its support. Thus the ordinary leading monomial always vanishes in the truncated algebra at $`g\ge5`$. For the earlier Petersen display, for instance, the replay finds coefficient three at exponent vector $`(1,2,1,3,4,4)`$. Thus the coefficient test can certify all demands even when every ordinary leading-monomial test fails.

Even if the leading variables are grouped into a block spanning a $`k`$-dimensional space $`W`$ of circulation directions, the highest possible block degree in the formal product is the number $`h`$ of edges in its support. The leading block part can survive truncation only if $`h\le4k`$. The support graph has minimum degree at least two after deleting isolates, cycle rank at least $`k`$, and at most $`h/g`$ components. It has at least $`2(k-h/g)`$ degree-three sites by the degree and cycle-rank identities.

Start at a uniform directed edge of the support and continue uniformly without backtracking for $`j=\lfloor(g-1)/2\rfloor`$ more steps. The directed-edge distribution is stationary, and a bit of conditional entropy is earned precisely at degree-three sites. Different continuations from a given initial edge have distinct endpoints by girth. Consequently the logarithm to base two of the number of support sites is at least $`3j(k-h/g)/h`$. There are at most $`h`$ such sites. A necessary condition for a surviving leading block is therefore

```math
                 4k\ge2^{(3/4-3/g)\lfloor(g-1)/2\rfloor}.
```

This restricts proofs that factor the highest block before treating the remaining variables. The high-width construction above uses the specified local tree pair. Ordinary nonvanishing for arbitrary prescribed two-tree wirings remains open.
