# Counting self-returns at a prescribed length on every quaternion record

Use the even-degree finite-split Salem model at bounded measure, with $`d\to\infty`$ and trace-field root discriminant $`D^{1/d}\to\infty`$. Fix a binary class $`a`$ represented by $`I`$. Choose a rational direction $`v\in E`$ timelike at the primary place, write $`s=N_{E/F}v`$, and put
```math
  \mathfrak b=(I/v)\cap F,\qquad \mathfrak p=(s)\mathfrak b^2,\qquad
                         P=N_F\mathfrak p.
```
This ideal is integral. One may take $`P\le C_B^d m(a)`$ in a class of finite effective norm $`m(a)`$, by BSP3. The same holds for the common-denominator index $`m_0(a)`$ of CTP1. Assume $`P\le D`$. There is an absolute constant $`0<c_0<1`$ such that, for every $`H\ge C_B^dD^3P`$, a list of at least
```math
                        C_B^{-d}\frac{\sqrt H}{\sqrt D\,P}           \tag{MR1}
```
distinct positive lengths, all with heights in $`[c_0 H,H]`$, occurs on **every quaternion record** over $`a`$. At **each** of those lengths **each** record has at least
```math
                         C_B^{-d}\frac{H}{D^{3/2}P}                 \tag{MR2}
```
geometrically distinct perpendicular arcs from its marked axis back to itself, counted up to axis stabilizers, with parallel endpoint tangents. In particular every simultaneous disjoint tube radius there satisfies $`e^{2s_{a,i}}\le C_B^d D^3P`$. [Rational direction and fractional-ideal norm count BSP3–BSP4](sphere-packing-in-binary-classes-of-small-effective-norm.md).

## The two reflections preserve the individual record

Choose $`u\in\mathfrak b^2`$, set $`w=1-2su`$, $`c=u(1-su)`$, and suppose that $`w_0>1`$ and $`|w_\sigma|\le1/2`$ elsewhere. Any $`b\in\mathfrak b M_i`$ of norm $`c`$ gives $`v'=wv+2s b`$ of norm $`s`$. In $`\Lambda=I\perp M_i`$ we have $`v,v'\in\mathfrak b^{-1}\Lambda`$ and $`t=(v'-v)/s=2(b-u v)\in\mathfrak b\Lambda`$. With the integral full polar form $`B_Q`$, take $`R_x z=z-xB_Q(x,z)/Q(x)`$. The reflection product identity gives
```math
 R_{v'}R_v z=z+t B_Q(v,z)-v'B_Q(t,z)-v'Q(t) B_Q(v,z).              \tag{MR3}
```
Each term preserves $`\Lambda`$, because the values of $`B_Q(v,\cdot)`$, $`B_Q(t,\cdot)`$ and $`Q(t)`$ lie in $`\mathfrak b^{-1},\mathfrak b,\mathfrak b^2`$, respectively. Interchanging the vectors proves integrality of the inverse. Both primary reflections reverse time, and their product is proper and preserves the time sheet. It belongs to the full lattice stabilizer, so its image axis is a lift of the same marked geodesic.

The product fixes the common unit tangent orthogonal to $`v`$ in the binary plane and sends $`v`$ to $`-v+2wv'`$. Its image axis has its perpendicular foot at the image of the future unit vector on the line of $`v`$. The other foot is that original unit vector. The exact height is $`2w_0^2-1>1`$, so the lifts are distinct. At fixed $`w`$, the new foot determines $`b`$. A target lift has a unique nearest point to the original axis, so distinct $`b`$ give distinct lifts. An original-axis stabilizer identifying two of these perpendiculars must fix their common starting foot. It has at most $`2w_i`$ possibilities, with $`w_i`$ the order of the rotation group. Also allowing exchange of the two ends costs at most another factor two. The orthogonal stabilizer packing bound gives $`w_i\le C^d`$. Consequently a single represented norm contributes at least its representation count divided by $`4C^d`$ distinct arcs. [Reflection identity and normal geometry TR2–TR3](self-returns-from-two-timelike-reflections.md). [Stabilizer order bound BSP6](sphere-packing-in-binary-classes-of-small-effective-norm.md).

## Choosing the common list and bounding its multiplicities

Take $`\sqrt H/4\le w_0\le\sqrt H/2`$ and $`|w_\sigma|\le1/2`$ at all compact places. The heights then lie between $`H/16`$ and $`H`$ for $`H\ge16`$. This is a box in the translate $`1+2\mathfrak p`$. Its product of half-widths divided by $`N_F(2\mathfrak p)`$ is at least $`C^{-d}\sqrt H/P`$. The translated box theorem supplies (MR1) distinct values of $`w`$ whenever $`H\ge C^dD^2P^2`$. Each primary value determines $`w`$, hence one length. The corresponding $`u`$ is in $`\mathfrak b^2`$. Throughout this list the effective quaternion norm ideal $`\mathfrak n=(c)\mathfrak b^{-2}`$ has norm $`A`$ with
```math
                  C^{-d}H/P\le A\le C^d H/P.
```
This follows from $`c=(1-w^2)/(4s)`$ and the compact interval. Since $`P\le D`$, the assumed lower bound on $`H`$ implies the translated-box condition. [Uniform translated box LR3](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

On each right-order space the mean representation count is $`\sigma_1(\mathfrak n)/M`$, with $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$, and its relative variance is at most $`C^d D^{3/2}\tau_F(\mathfrak n)^2/A`$. Each atom has probability at least $`C^{-d}D^{-3/2}`$. For $`H\le D^6`$ the polynomial-range divisor estimate gives $`\tau_F(\mathfrak n)\le C_B^d`$. At $`H\ge C_B^dD^3P`$, increase the constant so that four times the relative variance is strictly below the least atom probability. Chebyshev's inequality forces the representation count at every atom to be at least half the mean. For $`H>D^6`$ use $`\tau_F(\mathfrak n)\le C^d A^{1/16}`$ over all ideals. The same comparison follows since $`A^{7/8}\ge D^{35/8-o_B(1)}`$. The lower bound $`\sigma_1(\mathfrak n)\ge A`$ now gives (MR2), including the stabilizer cost. The argument is uniform in the right order and therefore holds on every proper quaternion class. [Polynomial-range divisor estimate](second-moment-of-realized-rank-one-returns.md). [All-height divisor bound](self-returns-from-two-timelike-reflections.md#representations-at-a-prescribed-height).

There are common returns at smaller thresholds in probability. Fix $`K>0`$, take $`C_B^dD^2P^2\le H\le D^K`$, and choose one trace parameter from the same box before the quaternion record. With probability at least $`1-C_{B,K}^d D^{3/2}P/H`$, that length has at least $`C_B^{-d}H/(D^{3/2}P)`$ distinct arcs on the record. This uses Chebyshev before comparing with the minimum atom. For the high common radii in (CTP2), the pointwise bound at $`H=C_B^dD^3P`$ also has a direct implication. If $`r=\sigma\log D`$ with $`\sigma>3/2`$ and $`P\le D`$, every selected record at that radius must satisfy $`P\ge D^{2\sigma-3-o_B(1)}`$. Thus the upper portion of the surviving centered energy range imposes a lower bound on the binary direction's ideal norm. [Single-radius energy selection CTP2](the-centered-period-on-large-disjoint-geodesic-tubes.md#reduction-to-one-radius-and-a-set-of-separated-geodesics).
