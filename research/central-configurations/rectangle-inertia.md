# The four individual masses in the remaining product relation

Consider the signed complex planar problem of https://github.com/1337isnot1337/solved-conjectures/issues/3048 on

```math
 m_1m_2=m_3m_4,
```

with these masses otherwise generic and any number of additional generic masses. Call the four labels the core. In contrast with the grouped relation, we use the exact equality on four individual masses. This note gives a necessary condition on a solution curve, leaving its existence open.

**Proposition.** On the smooth projective model of any integral solution curve over the algebraic closure of this mass function field, use the active points and orders $`g`$ of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/pole-count.md . At every active point the six core distances have orders

```math
 g,\ g,\ -g/2,\ -g/2,\ -g/2,\ -g/2.
```

The two vanishing distances share one body. One contact is in the left column and the other in the right. At every other point all six distances have order zero. In particular the product of the six distances is constant and each pair is a contact with probability $`1/3`$ for weights proportional to $`g`$.

## A pole with two contacts in the same column

Fix an active point. Suppose there are two contacts in one column. By the four-label proof and the two-contact argument in the pole count, the full graph consists of four auxiliary edges alone. To recall the conventions, order at the chosen point comes first. Then come the successive mass values of the outside labels, and finally the valuation on the four core masses with the product relation. Call the valuation omitting that last block $`v`$. Write $`d_i=v(m_i)`$, so the core masses have value zero. The valuation is trivial on the field of the core masses. Put

```math
 \gamma=\max_e(-v(U_e)).
```

Here and below omit zero weights from maxima. Its first coordinate is $`g`$. Each of the four auxiliary edges still attains this maximum. In the full cycle, adjacent auxiliary edges share the leading coordinate at their common vertex. After passing to $`v`$ the core coordinates all have the same value $`\alpha`$ in the left column and the same value $`\beta`$ in the right column. Indeed on each auxiliary edge the sum of its two values is now $`-\gamma`$, so equality propagates around the cycle.

Rebuild the graph at $`v`$, keeping separate coordinate classes at a depth. No outside auxiliary edge is selected. On every simple cycle the separate sign counts balance by the first coordinate and an outside auxiliary edge would contribute an odd coefficient to its independent mass value. All core auxiliary edges are parallel, since their classes contain the origin. There is no ordinary cycle. Projection through the first outside mass in such a cycle excludes all outside labels as in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md . On the core a selected ordinary edge would be a contact at the original point, with distance order $`g`$. Write $`a,b`$ for the first coordinates of $`\alpha,\beta`$. A left contact on such an edge has first-coordinate depths $`a+3g,b`$ and a right contact has depths $`a,b+3g`$. Thus a cycle could use just one contact column. There are at most two such pairs and if two they are disjoint, with different leading coordinates in that column. They cannot share a class at the finer depth. This proves the assertion. Since a simple cycle with auxiliary edges must use at least two, it can only be a parallel pair. Hence the maximum at $`v`$ is attained only on the four core auxiliary edges.

At value $`\alpha`$ the leading $`z`$-coordinates of the core labels now split into two equal pairs, and likewise at $`\beta`$ in $`w`$. Indeed a nonzero subclass containing just one of the four would have only one term in its balance, since at $`v`$ only the four auxiliary weights are selected. All four cannot have the same leading $`z`$-coordinate. At a nonzero $`w`$-subclass the balance would then say that a nonempty sum of core masses vanishes. The same applies in the other column. Equality of leading coordinates at the coarser valuation implies equality at the full valuation, since a strictly positive value of a ratio minus one stays positive under refinement. Thus these pairs agree with the adjacent auxiliary pairs of the full cycle in their respective columns.

Arrange the core labels in a two-by-two array, equal leading $`z`$ in a row and equal leading $`w`$ in a column. Opposite corners are the pairs $`12,34`$, since the alternating auxiliary signs give the primitive mass relation up to sign. The masses thus factor as $`m_{ij}=S p_i q_j`$ in array notation, where $`S`$ is their sum, $`p_i`$ the row sums divided by $`S`$, and $`q_j`$ the column sums divided by $`S`$. Each of these parameters has value zero. Call pairs within a row or a column sides.

## Two centre estimates

Suppose some ordinary distance anywhere has positive order at the point, and set

```math
 \eta=\max_{i,j\ge1,\ i\ne j}\big(v(r_{ij})-d_i-d_j\big).
```

It has positive first coordinate, and $`\eta\lt\gamma`$ by the preceding analysis. For an outside label $`h`$,

```math
 v(m_h z_hw_h)\ge-\eta .
```

Indeed the potential $`\sum_{i\lt j}m_im_j/r_{ij}+\tfrac12\sum_i m_i z_iw_i`$ is stationary in the positions, by both force equations and the differentiated metric identity. Its value is constant on the curve in characteristic zero. Differentiate this identity with respect to $`m_h`$, holding the other masses fixed. Extend the derivation first to the algebraically closed constant field and then to the curve field, by choosing a transcendence basis and extending over the algebraic part. The position terms cancel by stationarity, giving

```math
 m_h z_hw_h+2\sum_{j\ne h}m_hm_j/r_{hj}=\text{constant on the curve}.
```

A nonzero constant has first coordinate zero, proving the bound.

Write $`C(z),C(w)`$ for the core averages with weights $`m_i/S`$. Then

```math
 v(C(w))\ge-\eta-\alpha=\beta+\gamma-\eta,\qquad
 v(C(z))\ge-\eta-\beta=\alpha+\gamma-\eta.
```

For the first inequality sum the force equations for $`m_i w_i`$ over the labels with $`v(z_i)\gt\alpha`$, all outside. Internal terms cancel. Each remaining term has the form $`U_{ij}/z_{ij}`$ with $`v(z_{ij})\le\alpha`$, giving the required bound on this sum. At each other outside label the same bound follows from the product bound and $`v(z_i)\le\alpha`$. The total centre equation gives the assertion for the core. Exchange the columns for the other inequality.

## A different expression for the inertia

In array notation write $`D(z)=z_{11}-z_{12}-z_{21}+z_{22}`$, and similarly for $`w`$. The part of $`\sum m_i z_iw_i`$ on the core equals

```math
 \begin{aligned}
 & S C(z)C(w)
 + S p_1p_2\sum_j q_j (z_{1j}-z_{2j})(w_{1j}-w_{2j})
 \\ &\quad + S q_1q_2\sum_i p_i (z_{i1}-z_{i2})(w_{i1}-w_{i2})
 - S p_1p_2q_1q_2 D(z)D(w).
 \end{aligned}
```

This follows by expanding, or by twice applying the weighted two-point covariance identity. Set

```math
 \rho=\max\left(\eta,\ \max_{\text{sides }e} -2v(r_e)\right).
```

Every side has one difference of value strictly greater than $`\alpha`$ or $`\beta`$ and the other at its respective value, so $`\rho\lt\gamma`$. Denote its first coordinate by $`p\gt0`$. The two row differences of $`z`$ have value at least $`-\rho-\beta=\alpha+\gamma-\rho`$. By the two column differences of $`w`$ we similarly have

```math
 v(D(z))\ge\alpha+\gamma-\rho,\qquad
 v(D(w))\ge\beta+\gamma-\rho.
```

The same bounds hold for $`C`$ by the centre estimates. Thus both bilinear products on $`C,D`$ have value at least $`\gamma-2\rho\gt-\rho`$.

Use the new expression in the stationary potential. Keep ordinary weights $`U_{ij}`$ unchanged. Replace the four auxiliary weights on the core by the negatives of the individual terms in the expression above, with a side weight for each difference product, and keep the outside auxiliary weights. The maximum negative value is $`\rho`$. Neither $`C`$ nor $`D`$ is selected.

## Balances with linear forms

We spell out why the depth balances still hold. The linear forms $`L`$ used for the weights consist of differences on ordinary pairs and sides, coordinates on outside labels, and $`C,D`$. Their coefficients lie in the field of the core masses, on which $`v`$ is trivial. For an arbitrary variation $`u`$ of the first column, stationarity reads

```math
 \sum_L U_L\frac{L(u)}{L(z)}=0.
```

Repeated forms contribute once for each weight. For a bilinear weight $`-c L(z)L(w)`$ interpret the term as $`-c L(w)L(u)`$ even if $`L(z)=0`$.

For a depth $`t`$ choose a basis of forms over the core mass field by first spanning those with value on $`z`$ greater than $`t`$, then extending through value $`t`$, then completing to a basis. Prescribe $`L(u)=L(z)`$ on the basis members added at value $`t`$ and zero on all other basis members. Thus $`L(u)=0`$ for higher values, $`L(u)/L(z)`$ has residue 1 at value $`t`$, and the ratio has positive value at lower values. After dividing the stationary identity by a weight of value $`-\rho`$, taking residues gives the balance at $`t`$. The other column is the same.

Moreover at any left depth $`t\gt\alpha`$ we can separate the usual coordinate classes and use the subclass balances. Take a variation equal to a scalar of value $`t`$ on one subclass and zero elsewhere. If it contains the origin among the sites, use instead the negative of this variation on the complement so the origin stays fixed. The terms on $`C,D`$ have values at least $`t+\beta+\gamma-\rho\gt-\rho`$ by their bounds. Every other term uses an actual coordinate difference, including differences to the origin, so the usual proof goes through. The same applies on the right at depths greater than $`\beta`$.

## Ruling out two contacts in one column when a distance vanishes

Build the new graph, separating classes only at left depths whose first coordinate is $`a+g+2p`$ and right depths whose first coordinate is $`b+g+2p`$. All these separations are justified by the preceding bounds. Again the graph has no bridges. The first-coordinate depth sums are $`2p`$ on ordinary edges and $`-p`$ on the auxiliary edges, now including sides. Outside auxiliary edges are impossible by parity as before, since side coefficients have value zero.

The ordinary subgraph is a forest by the same projection and contact argument as above. Indeed any ordinary selected core pair has distance order $`p\gt0`$, so it is a contact, with depths $`a+g+2p,b`$ or $`a,b+g+2p`$ in first coordinates. The separation at the finer depth keeps disjoint contacts in different classes. Therefore some auxiliary edges occur and at least two sides attain the maximum.

A selected side in a row has full depths $`\alpha+\gamma-\rho,\beta`$ and one in a column has depths $`\alpha,\beta+\gamma-\rho`$. Thus sides of each kind are parallel in this graph. A cycle other than a parallel pair must contain one side of each kind, since the ordinary forest requires auxiliary edges in both signs. With just two auxiliary edges, the two left depths on these auxiliary edges have equal **first** coordinates. In fact give left vertices their first-coordinate depth as height and right vertices $`2p`$ minus their first-coordinate depth. Ordinary edges preserve height and auxiliary edges rise by $`3p`$ from left to right, so a rise and a fall must undo each other.

There must be a cycle other than a parallel pair. Otherwise the graph consists only of parallel side pairs. At a selected row side the left depth is strictly above $`\alpha`$. The two row sides have different left classes there, since the rows have distinct leading coordinates at $`\alpha`$. Separating those classes would leave a lone edge in each, violating balance. The same reasoning applies to column sides on the right.

It follows that $`p=g`$, by equality of the first coordinates of the two left depths. There is a selected side in each direction, and on each of them the distance order is $`-g/2`$. But the two original contacts in the same column are both row sides or both column sides, and their distance orders are strictly greater than $`-g/2`$. This is impossible. We have proved that at a point with two contacts in one column no ordinary distance can vanish.

## Counting orders

At these points all core distances have nonpositive order, and at least two have negative order since there are at most four contacts. At any other active point there are at most two contacts. As in the pole count, the sum of orders of the six core distances is at most $`2g-4g/2=0`$. The sum is also nonpositive off the active set. The degree of the divisor of the product of the six distances forces equality everywhere.

Thus there are exactly two contacts, neither in the same column as the other, with both distances of order $`g`$. The four noncontact distances have order $`-g/2`$, so all four lower heights agree. The contacts cannot be disjoint, since disjoint contacts at equal heights are in the same column by the four-label argument. The remaining conclusions follow from each individual distance divisor.
