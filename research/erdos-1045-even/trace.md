# A two-motion test for diameter trees

Normalize the diameter to **one** throughout this note. Let $`n\ge3`$ and let $`z_1,\ldots,z_n`$ be distinct points at a local maximum of the planar distance product subject to this diameter bound. Suppose that either

- the diameter graph is a tree, or
- one of its active constraints has zero multiplier.

For any choice of origin, set

```math
y_i=|z_i|^2,\quad \mu=\frac1n\sum_i y_i,\quad u_i=y_i-\mu,\quad
V=\sum_i u_i^2,\quad M=\binom n2 .
```

Write $`D_{ij}=z_i-z_j`$, $`d_{ij}=|D_{ij}|`$, $`Y_{ij}=y_i+y_j`$, $`\Delta_{ij}=y_i-y_j`$, $`s_{ij}=u_i+u_j`$ and $`E=\sum_{i\lt j}\Delta_{ij}^2/d_{ij}^2`$.

**Theorem.** Under either hypothesis we have $`\mu\gt1/4`$ for every origin, in particular the centroid. Moreover for every origin with $`\mu\le1/2`$ we must have

```math
\sum_{i\lt j}(1-Y_{ij})\frac{\Delta_{ij}^2}{d_{ij}^2}
 +\frac{E^2}{2M}\ \lt\ (n-1)V .
```

Thus violating either test suffices to force an odd cycle and strictly positive multipliers at a maximizer. Both tests use only coordinates. The first is equivalent at the centroid to $`\sum_{i\lt j}d_{ij}^2\gt n^2/4`$. There is no order threshold or uniformity hypothesis. These necessary conditions do not themselves exclude every tree or determine the cycle length in [the even problem](README.md).

## Second variation on a tree

Use $`L=\sum_{i\lt j}\log d_{ij}`$ and constraints $`g_{ij}=\log d_{ij}\le0`$. The [diameter graph and multiplier argument](tree-instability.md#1-the-graph-and-its-multipliers) is local and unchanged by rescaling. The graph is connected, the points are strictly exposed, the active differentials are independent and all bridges carry positive multipliers. If there is a cycle it is unique and odd. Delete one zero-multiplier edge in that case. In either case we have a spanning tree $`T`$ including all positive multipliers.

Write $`\lambda_{ij}\ge0`$ for the multipliers, extended by zero off the contacts, $`b_{ij}=1-\lambda_{ij}`$ and $`S_i=\sum_{j\ne i}\lambda_{ij}`$. By stationarity and dilation,

```math
\sum_{j\ne i} b_{ij}/D_{ij}=0,\qquad \sum_{i\lt j}\lambda_{ij}=M.
```

Every vertex has $`S_i\gt0`$. Indeed, in a strictly exposing direction all the differences from that vertex to the others have positive projection, so the gradient of $`L`$ there cannot vanish.

For a velocity $`v`$ tangent to the tree contacts,

```math
H(v)=-\Re\sum_{i\lt j} b_{ij}
   \left(\frac{v_i-v_j}{D_{ij}}\right)^2\le0.
```

This is the Hessian of $`L-\sum\lambda_{ij}g_{ij}`$. If an edge was deleted, reverse the velocity if needed so its constraint has nonpositive derivative. Complete the active constraints to a smooth local coordinate system by independence. The straight ray in these coordinates with the prescribed initial velocity keeps all tree contacts fixed and the omitted constraint nonpositive, including when its derivative vanishes. Stationarity removes the acceleration term, giving the displayed sign for either orientation.

Prescribe two velocities on oriented edges of $`T`$ by

```math
v_i^{(1)}-v_j^{(1)}=\mathrm i D_{ij}\Re(z_i+z_j),\qquad
v_i^{(2)}-v_j^{(2)}=\mathrm i D_{ij}\Im(z_i+z_j).
```

The tree makes both prescriptions integrable. Put $`F=(v^{(1)}+\mathrm i v^{(2)})/\mathrm i`$ and $`G=(v^{(1)}-\mathrm i v^{(2)})/\mathrm i`$. On each tree edge the increment of $`F`$ is that of $`z_i^2`$ and the increment of $`G`$ is $`D_{ij}(\bar z_i+\bar z_j)`$ respectively. Its real part is $`y_i-y_j`$. Choosing additive constants, we have $`F_i=z_i^2`$ and $`\Re G_i=y_i`$ everywhere. Consequently

```math
\begin{aligned}
H(v^{(1)})+H(v^{(2)})
 &=\Re\sum_{i\lt j} b_{ij}(z_i+z_j)(G_i-G_j)/D_{ij}
 \\ &=\sum_i(S_i-(n-1))y_i=:\tau .
\end{aligned}
```

Indeed the numerator in the first line is $`2(z_iG_i-z_jG_j)-D_{ij}(G_i+G_j)`$, and the first part cancels by stationarity. In particular $`\tau\le0`$.

For a contact, $`2Y_{ij}=1+|z_i+z_j|^2`$. Thus

```math
(n-1)n\mu\ge\sum_{i\lt j}\lambda_{ij}Y_{ij}\ge M/2 .
```

Equality at $`\mu=1/4`$ would center every positive contact at the origin. Every vertex has a positive contact and would therefore lie on the circle of radius $`1/2`$, where the only possible unit neighbor is its antipode. This contradicts connectedness.

## Eliminating the multipliers

Let $`\Omega`$ be the real symmetric Laplacian with signed weights $`b_{ij}/d_{ij}^2`$, so $`(\Omega y)_i=\sum_{j\ne i}b_{ij}(y_i-y_j)/d_{ij}^2`$. Stationarity kills the coordinate vectors. Using $`y_i-y_j=2\Re(z_i\overline{D_{ij}})-d_{ij}^2`$ gives

```math
(\Omega y)_i=S_i-(n-1),\qquad y^{\mathsf T}\Omega y=\tau .
```

This expression also proves translation invariance of $`\tau`$, since translating changes $`y`$ by an affine function of the coordinates. Pairing $`\Omega y`$ with $`u`$ and with the vector $`(u_i^2)_i`$ gives, with sums over unordered pairs unless specified,

```math
\sum\lambda_{ij}\Delta_{ij}^2=E-\tau,\qquad
\sum_i S_i u_i^2=(n-1)V+\sum b_{ij}s_{ij}\Delta_{ij}^2/d_{ij}^2.
```

Substitute both identities in $`\sum\lambda_{ij}(\Delta_{ij}^2+s_{ij}^2)=2\sum_i S_i u_i^2`$ and use $`s_{ij}=Y_{ij}-2\mu`$. This yields

```math
\begin{aligned}
(2-4\mu)\tau
 &=2\sum (1-Y_{ij})\Delta_{ij}^2/d_{ij}^2-2(n-1)V
 \\ &\quad+\sum\lambda_{ij}\big(s_{ij}^2+(2Y_{ij}-1)\Delta_{ij}^2\big).
\end{aligned}
```

For a contact, $`2Y_{ij}-1=|z_i+z_j|^2\ge\Delta_{ij}^2`$ by projection onto the unit chord. Since $`\sum\lambda_{ij}s_{ij}=\tau`$, Cauchy's inequality bounds the last sum below by $`(\tau^2+(E-\tau)^2)/M\ge E^2/M`$. This proves the weak inequality for $`\mu\le1/2`$.

## Why equality is impossible

First, the radii cannot all be equal. Otherwise $`S_i=n-1`$ at every vertex by the Laplacian identity. On a common circle each point has at most two unit neighbors. In a path, the first edge would saturate the next vertex, contradicting positivity on every bridge. In an odd cycle the equal incident totals force all multipliers to equal $`(n-1)/2`$. Hence $`E\gt0`$.

Equality would force $`\tau=0`$ and, on every positive contact, $`s_{ij}=0`$ and $`\Delta_{ij}^2=E/M\gt0`$ with equality in the chord projection. Thus every point lies on one of two circles with radii $`R\gt r\ge0`$, each positive edge joins the circles on a line through the origin, and the two populations are equal by the definition of $`\mu`$. In particular $`n=2m`$ with $`m\ge2`$, so $`r\gt0`$ by distinctness. Since $`R^2+r^2=2\mu\le1`$, we have $`R-r\lt1`$. The contact must therefore have opposite directions and $`R+r=1`$.

Each inner point has just one possible unit neighbor. The positive edges form a matching of pairs $`R w_k,-r w_k`$ with $`|w_k|=1`$. For a tree this contradicts bridge positivity. In the unicyclic case exactly $`m`$ contacts remain among the $`m`$ outer points. They form a single odd cycle since degrees there are at most two and the graph is connected. In particular $`m\ge3`$. All chords of the cycle have the same length. Traversal has a constant angular step since switching its sign would immediately backtrack. The outer points thus form a regular odd polygon, with the unit chords the longest chords. This gives

```math
R=1/(2\cos(\pi/(2m))).
```

Let $`\lambda_k`$ denote the multiplier on pair $`k`$. The rows of $`\Omega y`$ at the two endpoints have opposite values, since only cross-circle terms contribute and $`|R w_k+r w_l|=|R w_l+r w_k|`$. Each value also equals $`\lambda_k-(n-1)`$. Thus $`\lambda_k=n-1`$ and the outer row gives

```math
\sum_l |R w_k+r w_l|^{-2}=2m-1 .
```

For each of the two cycle neighbors $`l`$, the squared denominator is $`1-Rr|w_k-w_l|^2=1-r/R=2(1-\cos(\pi/(2m)))\le\pi^2/(4m^2)`$. These two terms alone contribute at least $`8m^2/\pi^2\gt2m-1`$ for $`m\ge3`$, a contradiction. This proves strictness.

## Checks and scope

The [arithmetic check](check_trace.py) uses exact rational complex arithmetic on diameter trees. It tests the identities with the stationarity residual retained and with a family of exact signed equilibrium stresses. It also tests the coordinate criterion on explicit point sets. The calculus and the general proof above are separate from these finite checks. No Lean verification or independent review is claimed.
