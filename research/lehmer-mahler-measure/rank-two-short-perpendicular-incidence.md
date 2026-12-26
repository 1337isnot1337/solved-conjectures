# Counting short perpendiculars with independent quaternion projections

Consider the principal binary slice of the marked Salem packet in hyperbolic dimension five. Write $`d`$ for the even trace-field degree, $`D`$ for its discriminant and $`m_H`$ for the quaternion mass. Fix a bound $`B`$ for the Salem number $`\lambda`$. The totally definite quaternion algebra splits at every finite place. Take $`d`$ large enough for AX1. Put $`H=\cosh T`$. Let $`N_2(T)`$ count ordered common perpendiculars of length at most $`T`$ whose incoming and fixed target lifts are in the slice and whose projection to the target quaternion complement has rank two over $`F`$. Use the actual reciprocal stabilizer weights, including self-translates. For each fixed $`\epsilon>0`$,
```math
 \frac{N_2(T)}{m_H}\le C_{B,\epsilon}^{\,d}D^{-5/2+\epsilon}H^{4+6\epsilon}. \tag{RT1}
```
Consequently $`(N_2(T)/m_H)^{1/d}\to0`$ if $`D^{1/d}\to\infty`$ and $`T\le\theta\log D`$ for fixed $`0<\theta<5/8`$. [Integral binary projections AX1–AX4](integral-norm-plane-projections-and-explicit-collars.md). [Quaternion genus mean IG13](integral-gram-pairs-in-the-quaternion-genus.md). [Ordered orbits and weights](common-perpendiculars-and-normal-directions.md).

## Counting the binary maps

Fix a target lift with lattice $`O_E\perp M_i`$. Every incoming principal lift gives an integral isometric embedding $`e=(C,S)`$ of $`O_E`$ into this lattice by rational transport in AX2. Its rational image determines the lift. Write $`C(x)=ax+b\bar x`$, $`U=N_{E/F}(a)`$, $`V=N_{E/F}(b)`$ and $`w=U-V=\det C`$. Distinct lifts give $`ab\ne0`$ by AX3. Both coefficients belong to the inverse relative different by AX2, since both binary lattices are $`O_E`$. Write $`\mathfrak d`$ for the relative discriminant and $`R=N\mathfrak d`$. Thus $`U,V\in\mathfrak d^{-1}`$, and $`w\in O_F`$ since $`C`$ preserves $`O_E`$.

At the primary place put $`h=\cosh\Delta`$ and $`k=|\cos\phi|`$ for the distance and tangent angle. AX3 gives the unordered pair $`(h+k)^2/4,(h-k)^2/4`$ for $`U_0,V_0`$. Hence $`|w_0|\le H`$ and $`0\le U_0,V_0\le H^2`$. At each compact place $`\tau`$, AX4 gives $`|w_\tau|\le1`$. For fixed $`w`$ it also gives
```math
 \max(w_\tau,0)\le U_\tau\le(1+w_\tau)^2/4,
```
since $`\sqrt U+\sqrt{U-w}\le1`$. This interval has width $`(1-|w_\tau|)^2/4\le1/4`$. Two distinct elements of $`\mathfrak b^{-1}`$ whose compact coordinates lie in intervals of width $`v`$ differ at the primary place by at least $`1/(N\mathfrak b\,v^{d-1})`$ in absolute value, by the field norm. Apply this first to $`w`$ and then to $`U`$. The number of parameter pairs is at most
```math
 (1+2^dH)(1+R\,4^{1-d}H^2). \tag{RT2}
```

The integral ideals $`(a)\mathfrak D_{E/F},(b)\mathfrak D_{E/F}`$ have relative norms $`(U)\mathfrak d,(V)\mathfrak d`$. Each norm ideal has absolute norm at most $`RH^2`$. A prescribed norm ideal $`\mathfrak n`$ gives at most $`\tau_F(\mathfrak n)`$ choices for the ideal upstairs. A split prime of exponent $`k`$ gives $`k+1`$ allocations and each other prime allows at most one. For fixed ideals and element norms the generators differ by relative norm-one units. These form $`\{\pm\beta^m:m\in\mathbb Z\}`$ with primitive positive generator $`\beta`$, since the relative unit rank is one and $`E`$ has a real embedding. Left and right translations by powers of $`\beta`$ change the two exponents by $`(m+n,m-n)`$, a sublattice of index two. Including the four signs leaves at most eight orbits. Left translation acts trivially on the target quaternion block and right translation reparametrizes the source.

Use $`R=\exp(o_B(d))`$ and the uniform divisor bound $`\tau_F(\mathfrak n)\le(N\mathfrak n)^\epsilon\exp(o_{B,\epsilon}(d))`$ from the proof of IG13. The total number of binary map representatives is at most $`C_{B,\epsilon}^d H^{3+4\epsilon}`$. The representatives may be chosen independently of the target quaternion class. [Relative discriminant and order discriminant RC3](relative-lvalue-damping.md).

## One quaternion Gram matrix per binary map

Fix a representative $`C`$. The integral elements $`1,\lambda`$ form an $`F`$-basis. Set $`t=\lambda+\lambda^{-1}`$ and $`q_C(x)=N_{E/F}(x)-N_{E/F}(Cx)`$. Put $`\nu=q_C(1)`$, $`\mu=q_C(\lambda)`$ and $`\rho=q_C(1+\lambda)-\nu-\mu`$. The pair $`S(1),S(\lambda)`$ determines $`S`$. For an embedding of rank two on the quaternion block it represents this integral totally positive definite Gram matrix. Discard all candidates without such a matrix. Integrality on the entire domain can only lower the count. This works for every index of $`O_F[\lambda]`$ in $`O_E`$.

Taking the Gram determinant in that basis, with adjoint in the binary polar form, gives
```math
 \delta_C=\rho^2-4\nu\mu=(t^2-4)\det(I-C^\dagger C). \tag{RT3}
```
The determinant on the right has absolute value at most one at compact places and at most $`H^2`$ at the primary place, since there its absolute value is $`(h^2-1)(1-k^2)`$. RC3 gives $`|N(t^2-4)|=\exp(o_B(d))`$. IG13 now bounds the genus mean number of quaternion pairs for this representative by
```math
 (8\pi^3)^dD^{-5/2+\epsilon} H^{1+2\epsilon}\exp(o_{B,\epsilon}(d)).
```

For each target, take incoming lifts modulo its pure translations. Each orbit has an embedding using one of the chosen representatives, by left translation and source reparametrization. The representative and the quaternion pair determine a single plane. Hence summing representation numbers over representatives bounds the number of incoming lift orbits without a second factor for source labels. Divide by the index $`\rho_iw_i`$ of pure translations in the target setwise stabilizer to obtain the ordered orbifold count by CP3. Equivalently sum over the oriented labels with weight $`1/(2w_i)`$, since there are $`2/\rho_i`$ labels over each geometric record. The resulting upper bound is $`m_H/2`$ times the sum of the genus means. This proves RT1. Choose $`\epsilon`$ with $`-5/2+\epsilon+(4+6\epsilon)\theta<0`$ to obtain the limit. [Stabilizer and reversal weights MG2](counting-marked-salem-geodesics.md).

## The collar after counting both ranks

Combine RT1 with the [rank-one count](rank-one-short-perpendicular-incidence.md). Rank zero forces equality of the two planes. For every fixed $`0<\theta<1/2`$ the total ordered count up to $`T=\theta\log D`$ satisfies $`(N(T)/m_H)^{1/d}\to0`$ when the root discriminant tends to infinity. Remove each principal record incident to such an arc. The foot stabilizer and antipodal action in CP5 give a contribution at least $`m_H`$ times the record's probability from arcs starting there. A cross-return contributes at its other endpoint in the reverse direction. The retained probability $`q`$ therefore satisfies $`1-q\le N(T)/m_H`$.

The retained lifts admit simultaneous disjoint open tubes of radius $`(\theta/2)\log D`$, with $`(1-q)^{1/d}\to0`$. On that set GC4 gives $`hL\|\mathcal T P_{\rm kept}\|^2\ge qB_{\rm ad}`$. This raises the available coefficient of $`\log D`$ in the radius from any value below $`3/16`$ to any value below $`1/4`$. The uniform Salem gap and the full Mahler gap remain open. [Earlier collar and period coefficient](geometric-collars-on-the-principal-binary-packet.md).
