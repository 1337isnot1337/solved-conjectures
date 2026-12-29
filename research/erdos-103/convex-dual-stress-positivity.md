# A convex dual polygon proves positivity of every diameter equilibrium

**Related work.** [Mingyu Jeong, Theorem 14](https://hexagonmath.org/pdf/2612.00324v1#page=30) constructs a blocking stress for a specified admissible velocity on the full optimizer or a reduced configuration satisfying the active-cover hypotheses. The positivity statement here concerns the quadratic form of a mixed stress on arbitrary velocities.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This removes all cardinality, angular, matching, and short-split restrictions from the **stress positivity** step. It does not establish multiplicity of diameter minimizers.

**Theorem.** For a planar unit-separated packing, take any nonnegative equilibrium of unit struts and diameter cables. Its scalar signed stress is PSD. For a nonzero equilibrium, the circular split weights of the boundary resistances distinguish two cases on its connected positive unit support.
1. Some nonsingleton split has positive weight. The scalar kernel then consists of the constants and the two coordinate functions.
2. Only singleton splits have positive weight, with one port per cable endpoint. The transfer matrix is then diagonal with entries $`1/\mu_i`$, where $`\mu_i>0`$ are the cable multipliers. In particular at most one original anchor is repeated among the ports.

Here a scalar stress is the form $`L-BMB^{\mathsf T}`$ on the positive contact support, where $`L`$ is its conductance Laplacian, the columns of $`B`$ are the oriented incidence vectors of the positive cables (including repeated endpoints), and $`M=\mathop{\mathrm{diag}}(\mu_i)`$. Isolated sites outside the support impose no restriction on this form. For two cables the two kernel descriptions may coincide as subspaces; the alternatives refer to whether there is a nonsingleton split of positive weight.

## 1. Cross every cable combinatorially by separating shared ports

Distinct diameter edges of a planar set intersect in a common endpoint or cross in their relative interiors. Diameter endpoints are extreme hull sites, and no two different diameter edges are parallel: disjoint parallel edges do not cross, while parallel equal-length edges with a common endpoint either coincide or have opposite ends at distance twice the diameter. These are the same geometric diameter properties used in the [earlier matching argument](three-dipole-positivity.md).

Replace every incidence of a cable at an anchor by its own boundary port, in a small cluster at that anchor. Within a cluster, order the ports in the circular order of their other original endpoints, starting just after the anchor and going counterclockwise. Two cables previously sharing that anchor now have alternating ports; disjoint cables already alternate. Thus all cable pairs form a circular crossing matching on these ports. Relabel them $`a_0,\ldots,a_{m-1},b_0,\ldots,b_{m-1}`$ in circular order with pair $`a_i b_i`$. To see that the original oriented vectors $`d_i=x_{a_i}-x_{b_i}`$, using the actual anchor location for each port, have $`\det(d_i,d_j)>0`$ for $`i<j`$, realize the port order by rounding the strictly convex hull of the anchors and putting the ports on arbitrarily small ordered boundary arcs at each vertex. In these approximations the chords cross in the specified order and have positive ordered determinants. Their limits have the same sign, strictly since original diameter directions are nonparallel. For a positive support with only two anchors, there is just one cable and this rounding is unnecessary.

The [positive unit support theorem](connected-positive-stress-support.md) supplies a connected embedded electrical network. For diameter one the same connectivity proof applies verbatim, keeping the positive unit and diameter rows separate even when they correspond to the same geometric edge: their scaling relation and the separation of contact components are unchanged. To give the ports their own electrical nodes, append a boundary leaf of resistance $`\eta>0`$ from each original anchor to each port, with leaves ordered as above. This is a circular planar network: the leaves are drawn outward in disjoint fans at the exposed anchors, and the disk boundary may be redrawn outside the original network. As $`\eta\downarrow0`$, each port's potential becomes its anchor's potential. For example the port-to-port resistance between distinct ports is the original anchor-to-anchor resistance plus $`2\eta`$, including if those anchors coincide. The port resistance pseudometric in the limit still has a nonnegative circular split representation by [Forcey's theorem](https://www.math.uakron.edu/~sf34/kron.pdf#page=9): there are finitely many possible splits, and each weight is bounded above by the resistance of any pair separated by that split. Take a convergent subsequence of weights. No assertion that co-located ports are distinct packing sites is used.

Write $`R=B^{\mathsf T}L^+B`$ for the original transfer matrix. It can be singular when endpoints repeat, and there is no need to invert it. As in the [split expansion](circular-split-dipole-positivity.md), the resistance formula for a transfer entry yields
```math
 R=\sum_I w_I s_I s_I^{\mathsf T},\qquad w_I\ge0,\qquad
 s_I(i)=\mathbf1_{a_i\in I}-\mathbf1_{b_i\in I},
```
where each $`I`$ is a consecutive port interval chosen on the smaller side of its split, with length $`1\le |I|\le m`$. Choosing the complementary half in a tie changes the indicator's sign only.

## 2. Integrate the weighted cable directions to form a strictly convex polygon

Because the original coordinates satisfy the stress equilibrium, $`Lx=BMB^{\mathsf T}x`$. If $`D`$ has rows $`d_i`$ and $`P=MD`$, then $`RMD=D`$ (constants disappear under $`B^{\mathsf T}`$). In particular $`(M^{-1}-R)P=0`$. Write $`p_i=\mu_i d_i`$, and extend $`p_{i+m}=-p_i`$. For $`m\ge2`$ define the polygon on $`2m`$ vertices $`X_j`$ by $`X_{i+1}-X_i=p_i`$ and $`X_0=-\frac12\sum_{i=0}^{m-1}p_i`$. Thus $`X_{i+m}=-X_i`$. It is strictly convex: relative to any directed side $`p_i`$, the signed heights of successive vertices strictly increase while the steps have angles in its next open half-turn, do not change during the opposite step, and strictly decrease in the remaining half-turn toward the starting line. Every vertex except the two endpoints of this side lies strictly on its left. This verifies strict convexity without any assumption about the convexity of the original contact graph.

On this new polygon define a centrally symmetric signed stress matrix $`\Omega`$ by:
* perimeter weight $`1/\mu_i`$ on both edges indexed $`i`$ and $`i+m`$;
* weight $`-w_I`$ on the chord between the **gaps** at the start and end of the port interval $`I`$, and the same weight on the antipodal chord.

A singleton term thus subtracts from the appropriate perimeter weight. Merge any repeated edges by adding their weights; in particular an antipodal length-$`m`$ chord is counted twice. All nonperimeter weights are nonpositive. For any real antiperiodic vertex data $`y_{i+m}=-y_i`$, let $`t_i=y_{i+1}-y_i`$ for $`0\le i<m`$. Telescoping over $`I`$ gives its chord difference $`s_I^{\mathsf T}t`$, up to an immaterial orientation sign. It follows that
```math
 y^{\mathsf T}\Omega y=2\,t^{\mathsf T}(M^{-1}-R)t .
```
The map $`y\mapsto t`$ from antiperiodic data to $`\mathbb R^m`$ is bijective, reconstructing $`y_0=-\frac12\sum_i t_i`$. For each coordinate list of $`X`$, these increments are the corresponding column of $`P`$, so polarization and $`(M^{-1}-R)P=0`$ show $`\Omega X^{(k)}`$ is orthogonal to all antiperiodic lists. Central symmetry of the matrix also makes $`\Omega X^{(k)}`$ antiperiodic, hence it is zero. This is full vertex equilibrium, not merely equilibrium against centrally symmetric test motions.

## 3. Apply the convex cable-strut polygon theorem

At a vertex of this strictly convex polygon, each interior diagonal vector lies strictly inside the cone spanned by the vectors to the two neighboring vertices. Since all interior diagonal weights are nonpositive, their opposite forces can be balanced only by nonnegative perimeter weights; if a positive-magnitude diagonal is incident then both neighboring perimeter weights are strictly positive. In the absence of any incident weighted diagonal those two weights are both zero by independence of the side directions. Thus if any interior diagonal has nonzero weight the positivity propagates around the perimeter. The stress is proper on a convex polygon with exterior cables and interior struts.

[Connelly's convex cable-strut polygon theorem, Theorem 16.11](https://pi.math.cornell.edu/~connelly/rigidity.chapter.16.pdf#page=18), also stated in [Connelly and Whiteley, §3.6](https://pi.math.cornell.edu/~connelly/pdf/10.1137_S0895480192229236.pdf), gives PSD with scalar kernel exactly the span of constants and both position coordinates for this nonzero stress. Only the coordinate lists in this span are antiperiodic. Therefore $`M^{-1}-R\succeq0`$ with kernel precisely the two weighted direction lists. If no interior diagonal has nonzero weight, boundary equilibrium forces all perimeter weights to vanish, so $`R=M^{-1}`$. For $`m=1`$ this last equality follows directly from $`RMD=D`$ because the one diameter vector is nonzero.

Finally on the mean-zero functions on the connected contact support write $`A=L^{-1/2}BM^{1/2}`$. The inequality $`M^{-1}-R\succeq0`$ gives $`A^{\mathsf T}A\preceq I`$, hence $`AA^{\mathsf T}\preceq I`$, and
```math
 L-BMB^{\mathsf T}=L^{1/2}(I-AA^{\mathsf T})L^{1/2}\succeq0 .
```
The eigenspaces of $`AA^{\mathsf T}`$ and $`A^{\mathsf T}A`$ at eigenvalue one have the same dimension (the maps $`A`$ and $`A^{\mathsf T}`$ are mutual inverses there). If a nonsingleton split has positive weight, this dimension is two, and the original two coordinate lists are independent modulo constants and lie in the signed stress kernel. This proves the first kernel assertion. In the singleton-only case write $`h_\alpha\ge0`$ for the weight at each port. Two distinct ports on the same actual anchor have zero limiting resistance, so both their weights are zero by the singleton distance formula $`h_\alpha+h_\beta`$. If two different original anchors had repeated ports then their common port-to-port resistance would also be zero. This is impossible for two distinct nodes of the connected positive-resistance contact graph. Thus at most one original anchor has repeated ports in the singleton-only case.

## What remains

The earlier triple signs, symmetric cases, and short-split tests are no longer necessary for PSD. The new theorem gives the quadratic feasibility part of mixed Farkas for every stationary diameter system, including nonmatching families. The [lifting argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-103/general-first-order-lift.md) treats the two cases separately. It leaves open the multiplicity question for infinitesimally rigid optimizers.
