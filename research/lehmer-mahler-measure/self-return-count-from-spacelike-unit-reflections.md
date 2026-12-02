# Self-returns from integral spacelike unit reflections

Let $`\lambda\le B`$ be a Salem number with trace field $`F`$ of even degree $`d`$ and discriminant $`D=|\mathrm{disc}(F)|`$. Use the totally definite quaternion algebra split at all finite places and the principal binary slice of the marked quotient. Put $`m_H=\sum_i1/w_i`$ for the proper quaternion genus mass and give record $`i`$ probability $`1/(m_Hw_i)`$. Let $`N_{\mathrm{self}}(H)`$ count ordered perpendiculars between distinct lifts of the **same record**, with parallel transported tangent lines, $`\cosh\Delta\le H`$ and the reciprocal common-stabilizer weight. This is the self-translate convention of the [rank-one count](rank-one-short-perpendicular-incidence.md).

For constants $`A_B,C_B>1`$, all sufficiently large even $`d`$ and $`H\ge A_B^dD`$, the normalized count satisfies

```math
 \frac{N_{\mathrm{self}}(H)}{m_H}\ge C_B^{-d}\frac{H^{3/2}}{D^2}. \tag{URC1}
```

Fix $`K>0`$ and suppose also $`H\le D^K`$. For sufficiently large $`d`$ there is **one exact length** $`\Delta_H>0`$, chosen before the record, with $`\cosh\Delta_H\le H`$, such that

```math
 \Pr\{\text{no self-return of length }\Delta_H\}
 \le C_{B,K}^d\frac{D^{3/2}}{H}. \tag{URC2}
```

Along sequences with $`d\to\infty`$ and $`D^{1/d}\to\infty`$, the $`d`$th root of the normalized count in URC1 tends to infinity at $`H=D^{4/3+\epsilon}`$ for each fixed $`\epsilon>0`$. At $`H=D^{3/2+\epsilon}`$, at least $`1-D^{-\epsilon+o(1)}`$ of the principal probability has a self-return of the same exact length for that field. For a larger constant $`C'_B`$, eventually **every principal record** has a self-return of one common exact length satisfying

```math
 1<\cosh\Delta\le (C'_B)^dD^3. \tag{URC3}
```

## Two reflections on the same marked lattice

Put $`E=F(\lambda)`$, $`y=\lambda-\lambda^{-1}`$, and $`\delta=y^2`$. At the primary place $`\delta_0>0`$ and at every other real place $`-4\le\delta_\sigma<0`$. Take $`q\in O_F`$ with $`q_0>0`$ and $`|q_\sigma|\le1/4`$ at the compact places. The element $`c=1+\delta q^2`$ is totally positive. If $`z\in M_i`$ has reduced norm $`c`$, then

```math
 v=(qy,z)\in O_E\perp M_i,\qquad Q(v)=-\delta q^2+c=1.
```

It is orthogonal to $`1_E`$, also of norm one. For either vector $`u`$ the reflection is $`r_u(x)=x-B_Q(x,u)u`$, where $`B_Q`$ is the full polar form. This preserves the integral lattice, including above two, and preserves the primary time sheet because $`u`$ is spacelike. The product $`\gamma=r_vr_{1_E}`$ belongs to the proper isometry group of this very record at the full lattice level. It is an involution since the reflections commute. On the binary plane it gives

```math
 \gamma 1_E=-1_E,\qquad \gamma y=(1+2\delta q^2)y+2\delta qz.
```

Thus the image plane is [LR2](realized-rank-one-perpendiculars.md) with $`k=q^2`$ and $`b=qz`$. The future unit vectors on $`y`$ and $`\gamma y`$ are the perpendicular feet, and $`1_E`$ spans the transported tangent lines. Their distance satisfies $`\cosh\Delta=1+2\delta_0q_0^2>1`$, so the lifts are distinct. The involution exchanges them and the feet project to the same orbifold point. [Full lattice level and marked records](joint-binary-quaternion-packet.md).

## One norm and one common length

Let $`X=\sqrt{(H-1)/(2\delta_0)}`$. For $`H\ge A_B^dD`$ with $`A_B`$ sufficiently large, Minkowski's theorem gives a nonzero $`u\in O_F`$ with $`|u_0|\le X/4`$ and $`|u_\sigma|\le1/16`$ at the compact places. Indeed the product of the half-widths exceeds the embedding-lattice covolume $`\sqrt D`$, since $`\delta_0\le(B-B^{-1})^2`$. Change sign to make $`u_0>0`$. The integral traces $`T_j=\lambda^j+\lambda^{-j}`$ have compact absolute values at most two and consecutive primary ratios at most $`B`$. Take the largest $`j\ge0`$ with $`T_{j,0}u_0\le X`$. This is possible since $`T_0=2`$ and $`T_{j,0}\to\infty`$. The choice $`q=T_ju`$ satisfies $`X/B<q_0\le X`$ and the required compact bound. [Trace scaling](short-perpendiculars-from-one-interior-trace.md).

For this single $`q`$, the absolute norm $`A=N_{F/\mathbb Q}(c)`$ satisfies

```math
 (3/4)^{d-1}\left(1+\frac{H-1}{2B^2}\right)\le A\le H.
```

Every quaternion lattice representing $`c`$ gives the length $`\Delta_H=\mathop{\mathrm{arcosh}}(1+2\delta_0q_0^2)`$. On each right-order space $`Y_R`$, BM5 bounds the probability of missing this norm by $`Ma_R\tau_F((c))^2/A`$. Here BM2 gives $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$, the unit count has $`a_R\le3^{4d}`$, and $`\zeta_F(2)\le\zeta(2)^d`$. For $`A\le D^K`$ the divisor estimate gives $`\tau_F((c))\le C_{B,K}^d`$. All bounds are uniform in $`R`$, so they pass to the proper-genus mixture and prove URC2. [Exact-norm mixing BM2–BM5](brandt-mixing-for-realized-rank-one-returns.md). [Divisor estimate following SM3](second-moment-of-realized-rank-one-returns.md).

For URC3 take $`H=(C'_B)^dD^3`$. Eventually $`A_B^dD\le H\le D^4`$ under the stated root-discriminant assumption, so the preceding bound uses the fixed exponent $`K=4`$. An atom $`[x]`$ of $`Y_R`$ has probability $`1/(Mu_x)`$, where $`u_x`$ counts norm-one units of the maximal order $`B_{\mathrm{quat}}\cap x\widehat R x^{-1}`$ in the quaternion algebra $`B_{\mathrm{quat}}`$. The same unit packing bound used for $`a_R`$ gives $`u_x\le3^{4d}`$. Since $`M\le C^dD^{3/2}`$, one can choose $`C'_B`$ such that the per-type upper bound $`C_{B,4}^dD^{3/2}/H`$ is strictly smaller than $`1/(M3^{4d})`$. A missing norm would account for at least one entire atom, which is impossible on every $`Y_R`$. The one norm and its length work for all proper-genus records.

## Counting distinct self-returns

For the count, take instead the largest $`j`$ with $`T_{j,0}u_0\le X/2`$ and put $`u_*=T_ju`$. Then $`X/(2B)<u_{*,0}\le X/2`$ and $`|u_{*,\sigma}|\le1/8`$. The centered box with primary half-width $`X/8`$ and compact half-widths $`1/16`$ contains at least $`C^{-d}X/\sqrt D`$ elements of $`O_F`$. Indeed, average the lattice-point count in translates of the half-sized box over a fundamental domain. A translate attains at least its volume divided by $`\sqrt D`$. Subtract one of its lattice points to put that many distinct points in the centered box. Symmetry retains at least half with nonnegative primary coordinate.

Translate these latter points by $`u_*`$. This gives at least $`C_B^{-d}\sqrt H/\sqrt D`$ distinct $`q`$ with $`X/(2B)<q_0\le5X/8`$ and compact absolute values at most $`3/16`$. Each choice has $`\cosh\Delta\le H`$ and $`N(1+\delta q^2)\ge C_B^{-d}H`$. Their squares $`k=q^2`$ are distinct because all primary coordinates are positive. For a fixed $`q`$ the map $`z\mapsto qz`$ is injective. The graph-over-$`E`$ reconstruction and the common-foot stabilizer count in LR2–LR3 therefore apply to these pairs, each of which has now been realized as a self-translate. If $`r_i(c)`$ counts the norm-$`c`$ vectors in $`M_i`$, their normalized ordered contribution for this $`q`$ is at least $`(2m_H)^{-1}\sum_i r_i(c)/w_i`$. The factor of two allows reversal as in LR3. [Injection and orbit weights](realized-rank-one-perpendiculars.md).

The exact one-vector genus mean identifies twice this lower bound with $`(4\pi^2)^d\sigma_1((c))/(D^{3/2}\zeta_F(2))`$. The ideal-divisor sum includes $`A=N((c))`$, so each $`q`$ contributes at least $`C_B^{-d}H/D^{3/2}`$. Multiplication by the number of choices gives URC1. The existence of a uniform Mahler gap remains open. [Genus mean IS9](first-perpendicular-return-in-the-icosian-model.md).
