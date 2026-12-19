# How much period covariance can the quaternion minimum certify?

Let $`d`$ be the even trace degree of a Salem number of measure at most $`B`$, let $`D`$ be its trace-field discriminant, and use the quaternion algebra split at all finite places. The shortest-vector collar of GC1 certifies disjoint tubes on records carrying nearly all the covariance of the principal binary class when $`D^{1/d}\to\infty`$. Even with the best possible lattice minimum and the entire ordinary covariance, its weighted covariance is at most $`C_B^d D^{-1/2}`$. The following bounds identify the loss and an additional arithmetic condition satisfied by actual projected pairs. [Disjoint collars GC1–GC6](geometric-collars-on-the-principal-binary-packet.md). [Full covariance MC1](discriminant-decay-of-the-full-multiplication-packet.md).

## Two upper bounds for the smallest quaternion norm

Write $`M`$ for any **unscaled** quaternion class lattice, and $`n(b)`$ for its reduced norm. At each real embedding $`\sigma`$, Hamilton coordinates give $`n(b)_\sigma=|b_\sigma|^2`$ in four Euclidean dimensions. With $`m(M)=\min_{0\ne b\in M} N_{F/\mathbb Q}n(b)`$, one has
```math
 m(M)\le D\left(\frac{((2d+1)!)^{1/(2d)}}{\pi d}\right)^d
       =D\left(\frac{2}{\pi e}+o(1)\right)^d .                     \tag{HM1}
```
All nonzero norms in this definition are positive integers after taking the absolute field norm. The real lattice has rank $`4d`$ and covolume $`V=2^{-2d}D^2`$ by QP1. Indeed the trace-polar discriminant is identical for every class by local isometry, and the trace-polar form is twice the Euclidean form. [Quaternion covolume QP1](quaternion-auxiliary-rallis-interface.md#1-exact-lattice-scales-and-the-full-holomorphic-adjoint).

For completeness, scale the lattice's Euclidean shortest length $`l`$ to two. For any $`k>0`$ lattice points $`v_j`$ at distance less than $`\sqrt2`$ from $`y`$, the variance identity gives $`\sum_j|v_j-y|^2\ge k^{-1}\sum_{i<j}|v_i-v_j|^2\ge2(k-1)`$. The translates of $`(1-|y|^2/2)_+`$ thus sum to at most one. Integrating in dimension $`4d`$ gives $`(2\pi)^{2d}/(2d+1)!\le(2/l)^{4d}V`$. On a shortest vector the arithmetic-geometric mean gives $`Nn(b)\le(l^2/d)^d`$. Substitution and Stirling's formula prove HM1. This is the Blichfeldt argument used in MC3.

One can also impose every compact-place restriction that GC2 puts on a single projected unit. For the primary embedding $`\sigma_0`$, every $`M`$ contains a nonzero $`b`$ satisfying
```math
 n(b)_\sigma\le1\quad(\sigma\ne\sigma_0),\qquad
 n(b)_{\sigma_0}\le (2\sqrt2/\pi)^d D.                               \tag{HM2}
```
Take closed four-balls of radius one at the compact embeddings and a four-ball of radius $`\sqrt T`$ at the primary embedding. Their product has volume $`(\pi^2/2)^d T^2`$. At the stated bound for $`T`$ this equals $`2^{4d}V`$. Minkowski's convex body theorem gives a nonzero vector at every larger $`T`$. Discreteness in a fixed compact body then gives the endpoint. This argument uses the actual embedding coordinates, without rescaling by base units.

## The required radius and the radius supplied by one vector

Write $`\beta=e^L`$ for the primitive positive axis unit and $`h`$ for the binary class number in the joint packet. The nonzero algebraic integer $`(\beta-\beta^{-1})^2\in O_F`$ has absolute norm at most $`4^d\sinh^2 L`$, since every compact conjugate of $`\beta`$ has modulus one. Consequently $`1/\sinh L\le2^d`$.

GC1 gives $`\cosh(2s)=\sqrt{X/Y-1}/\sinh L`$ when the target has no quaternion norm of absolute norm at most $`X`$ and the source represents a totally positive norm of absolute norm at most $`Y`$. Here $`Y\ge1`$. Any positive radius supplied by this formula has $`X<m(M)`$. In particular HM1 bounds it by $`s\le\tfrac14\log D+O(d)`$. The same bound holds if the one-vector test retains every compact inequality and uses the exclusion box of HM2 in place of $`X`$ for a principal source. Indeed GC2 only guarantees a nonzero projected vector in that box at primary cutoff $`1+\cosh^2(2s)\sinh^2 L`$, while HM2 bounds how large an empty such box can be. This limits the radius certified by the stated tests. A vector in the box need not come from a nearby axis.

For a nonnegative diagonal weight $`W`$ on the joint probability space write $`\Lambda(W)=hL\|\mathcal T W\mathcal T^*\|`$. In the disjoint-tube comparison its diagonal entries are the physical factors $`A_5(s)`$. For $`H=\cosh(2s)\ge1`$, AX6 gives $`A_5(s)\le\pi^2 H/2`$. Thus each factor supplied by the preceding tests is at most $`C^d\sqrt D`$ for an absolute $`C>0`$. This bound also holds for coordinate restrictions and convex averages of admissible weights. Applying MC1 in the original probability metric gives
```math
 \Lambda(W)\le \|W\|\,hL\|\mathcal T\|^2
             \le C_B^d D^{-1/2}.                                     \tag{HM3}
```
In particular the degree-root tends to zero for growing root discriminant. This uses an upper bound on the actual full packet, independently of any lower estimate obtained by summing selected Fourier coefficients. Admissibility of weights is needed to apply the tube inequality, while the operator upper bound itself holds for any nonnegative weights satisfying the displayed size restriction.

Conversely, for **any** radius assignment and fixed $`\eta>0`$, the coordinates with $`A_5(s)\le D^{1-\eta}`$ contribute at most $`C_B^dD^{-\eta}`$ to the ordinary covariance. If $`\Lambda(W)\ge c^d`$ for fixed $`c>0`$, then $`\max A_5(s)\ge D(c/C_B)^d`$. As $`A_5(s)\le(\pi^2/2)e^{2s}`$, such an assignment needs a radius at least $`\tfrac12\log D-O_{B,c}(d)`$. The leading coefficient in this necessary bound is twice the coefficient in the one-vector guarantee above. [Weighted period inequality ER3](explicit-returns-of-the-principal-salem-axis.md#testing-unequal-radii-on-the-joint-packet).

There is a corresponding test for the **finite Rallis operator** $`\mathcal R`$ on the scalar output. For weights in HM3 let $`U=\mathcal T W^{1/2}`$ and $`P_t=1_{[t,\infty)}(\mathcal R)`$ for $`t>0`$. The range of $`U`$ lies in the positive range of $`\mathcal R`$. Functional calculus gives
```math
 hL\|U^*P_t\mathcal R^\dagger P_t U\|
       \le t^{-1} C_B^d D^{-1/2}.                                   \tag{HM4}
```
For $`0<\eta<1/2`$ put $`t=D^{-1/2+\eta}`$. If the full inverse-weighted norm reaches $`c^d`$ after multiplication by $`hL`$, its positive summand from eigenvalues at least $`t`$ has relative norm at most $`(C_B/c)^dD^{-\eta}`$. Hence essentially all that norm must come from eigenvalues below $`t`$ as the root discriminant grows. On the spectral class of SC8 every positive eigenvalue is at least $`4^{-d}\exp(-o_B(d))`$, so there the inverse-weighted norm in this test also has degree-root tending to zero whenever the root discriminant grows. The claim is conditional on both field properties. [Range and scalar normalization AX7](integral-norm-plane-projections-and-explicit-collars.md#5-the-part-of-the-packet-in-a-small-rallis-eigenspace). [Positive Rallis spectrum SC8](split-quaternion-comparison-with-the-binary-compact-gram.md#5-a-class-of-fields-with-a-flat-positive-spectrum-at-exponential-scale).

## An arithmetic restriction on the two projected vectors

For a principal source GC2 actually gives **two consecutive unit vectors**. In the target decomposition write them as $`(x,b)`$ and $`(y,c)`$ after applying the rational isometry, where $`x,y\in I`$ in its binary ideal and $`b,c\in M`$. Write $`t=\beta+\beta^{-1}`$ and let $`B_M`$ denote the full reduced norm polar form. Put
```math
 A=1-n(b),\qquad C=1-n(c),\qquad P=t-B_M(b,c).
```
Both vectors satisfy the compact bounds in HM2 and the primary upper bound in GC2, and at least one of $`b,c`$ is nonzero for distinct planes. The full Gram matrix of the source pair has diagonal entries two and off-diagonal entry $`t`$. Subtracting the quaternion Gram gives $`N_{E/F}x=A,\ N_{E/F}y=C,\ \mathop{\rm Tr}_{E/F}(\bar x y)=P`$. It follows that
```math
 P^2-4AC=(t^2-4)v^2\quad\text{for some }v\in F.                     \tag{HM5}
```
In fact $`\bar xy-x\bar y`$ is anti-invariant and its square equals the left side. The anti-invariant line is $`F(\beta-\beta^{-1})`$ as an $`F`$-vector space.

When $`A\ne0`$, the **binary completion** of a given pair $`b,c`$ to this Gram matrix has an exact integral test. There must exist $`x\in I`$ of norm $`A`$ and a root $`z\in\bar x I`$ of $`Z^2-PZ+AC`$ whose relative trace is $`P`$. Necessity takes $`z=\bar xy`$. Conversely $`y=z/\bar x\in I`$, and $`z\bar z=z(P-z)=AC`$ gives $`Ny=C`$. If $`A=0`$, then $`x=0`$ because $`E`$ is a field, so completion requires and suffices that $`P=0`$ and $`y\in I`$ represent $`C`$. These conditions give a narrower counting problem than the existence of a single quaternion vector in a box. Extending a completed pair to the required marked isometry is an additional condition. The size of the resulting geometric collars and the Salem gap remain open.

An independent reader checked HM1–HM5 at SHA-256 e3753cf2b65a7335ce51d2d3c09e0b96a8a6b3f9fce95b181f3f908346e3cfb2, including the covolume, radius bounds, spectral cutoff and integral Gram completion. The local count for that completion is given in the [residue-density calculation](local-density-of-the-two-projected-unit-vectors.md).
