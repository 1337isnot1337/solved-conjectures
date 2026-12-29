# Self-returns from two timelike reflections in every binary class

In the even-degree finite-split Salem model fix a measure ceiling $`B`$. Let $`d`$ be the trace-field degree, $`D`$ its absolute discriminant and $`L=\log\beta`$ the primitive positive period. Assume $`d\to\infty`$ and $`D^{1/d}\to\infty`$. The height of a perpendicular of length $`\Delta`$ is $`\cosh\Delta`$. The following estimates apply in every binary class $`a`$, uniformly in that class, with the quaternion probabilities $`\pi_i`$ of the actual marked packet.

* For $`C_B^d D^2\le H\le D^5`$ there is an exact positive length of height at most $`H`$, chosen before the quaternion class, at which the probability of having no parallel-tangent self-return is at most $`C_B^dD^{5/2}/H`$.
* Every quaternion class has a common sequence of such self-return lengths beyond height $`C_B^dD^4`$. Consecutive lengths in this sequence are less than $`2L`$ apart. For $`H\ge C_B^dD^4`$ one can also exhibit at least $`C_B^{-d}\sqrt H/D^{3/2}`$ distinct self-return lengths common to every quaternion class and of heights in $`[H/16,H]`$.
* For arbitrary simultaneous disjoint tubes of radii $`s_{a,i}`$, including assignments supported on one binary class, one has
```math
 \sup_a\sum_i\pi_i e^{2s_{a,i}}\le C_B^dD^{5/2},
 \qquad \max_{a,i}e^{2s_{a,i}}\le C_B^dD^4.                       \tag{TR1}
```

The direct and doubled returns between inverse binary classes give complementary estimates when their two radii are comparable. [Inverse-class return IB1–IB3](returns-between-inverse-binary-classes.md). [Paired radius moment IR1–IR2](paired-tube-radii-and-the-weighted-unit-spectrum.md).

## An integral product of two reflections

Let the target lattice be $`\Lambda=I\perp M_i`$ with quadratic form $`Q=N_{E/F}+N_B`$, and write $`B_Q`$ for the integral full polar form. The norm-one ideal $`I`$ satisfies $`I\bar I=O_E`$. Fix once in this class an $`x\in I`$ of norm $`s`$ with $`s_0=-X<0`$ at the primary place and $`0<s_\sigma\le1/64`$ at every compact place. We may arrange $`1\le X\le C_B^dD`$. Indeed the translated binary-vector box of IB1 at height $`C_B^dD`$ has compact magnitudes at most $`1/8`$ and both primary magnitudes comparable to $`\sqrt{C_B^dD}`$, with opposite signs. All the constructions below use this one vector for every $`i`$.

For a totally positive integer $`k\in O_F`$ choose $`1\le k_\sigma\le5`$ at compact places and put
```math
    w=1-ks,\qquad c=k(2-ks),\qquad w^2+sc=1 .
```
Then $`c`$ is totally positive, $`1\le c_\sigma\le10`$ at compact places and $`c_0=(w_0^2-1)/X`$. If $`b\in M_i`$ has reduced norm $`c`$, put $`v=(wx,sb)`$. Its norm is $`s`$, as is that of $`x`$ identified with $`(x,0)`$. Their difference is $`s t`$ with $`t=(-kx,b)\in\Lambda`$.

For a vector $`u`$ of nonzero norm use $`R_u z=z-uB_Q(u,z)/Q(u)`$. The product $`\gamma=R_v R_x`$ is integral even when each reflection has denominators. Indeed $`Q(x+s t)=Q(x)`$ gives $`B_Q(x,t)=-sQ(t)`$, and expansion gives
```math
 \gamma z=z+t B_Q(x,z)-v B_Q(t,z)-v Q(t) B_Q(x,z).                \tag{TR2}
```
All coefficients on $`\Lambda`$ are integral. Interchanging $`v`$ and $`x`$ proves integrality for the inverse as well. Both primary normals are timelike, so their reflections reverse the time sheet and their product preserves it. The product has determinant one and belongs to the full-level stabilizer of this record.

Set $`e`$ to the future unit vector on the line of $`x`$ and let $`h`$ be a unit spacelike tangent orthogonal to $`x`$ in the target binary plane. Both normals are orthogonal to $`h`$, so $`\gamma h=h`$. The identity $`\gamma x=-x+2w v`$ gives $`-\langle e,\gamma e\rangle=2w_0^2-1`$, with the Lorentz form $`\langle\, ,\,\rangle=B_Q/2`$. For $`k_0>0`$ this exceeds one. The segment from $`e`$ to $`\gamma e`$ is perpendicular to the two lifted axes with the same parallel tangent $`h`$. In particular these distinct lifts of the same marked geodesic have self-return length and height
```math
 \Delta(k)=2\mathop{\mathrm{arcosh}}(1+X k_0),\qquad
          H(k)=2(1+X k_0)^2-1,\qquad
 \frac{H(k)-1}{2X}\le N_F(c)\le10^{d-1}\frac{H(k)-1}{2X}.          \tag{TR3}
```

## Representations at a prescribed height

For $`m\ge0`$ put $`k_m=3+\beta^m+\beta^{-m}`$. This is an algebraic integer of $`F`$, with every compact conjugate in $`[1,5]`$. At the primary place $`k_{m,0}=3+2\cosh(mL)`$ increases to infinity, and $`k_{m+1,0}\le B k_{m,0}`$. Thus for each $`H\ge C_B^dD^2`$ a largest $`m`$ with $`H(k_m)\le H`$ exists and gives $`H(k_m)\ge c_B H`$ with $`c_B>0`$. By (TR3) its norm ideal has absolute norm $`A=N_F(c)\ge c_B' H/X`$. For $`H\le D^{K}`$ with $`K`$ fixed, one also has $`A\le D^{K+1}`$ eventually. The exact-norm Brandt estimate BM5 bounds the missing probability on each right-order class space by
```math
        M a_R\,\tau_F((c))^2/A\le C_{B,K}^d D^{3/2}X/H.             \tag{TR4}
```
Here $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$, $`a_R\le3^{4d}`$ and the divisor estimate is uniform in this polynomial range. The bound descends to the actual quaternion probability by the right-order mixture. It counts failures of a sufficient representation for this specific length. Each atom of a right-order space has probability at least $`1/(M3^{4d})`$. Hence every atom has the representation once $`H(k)\ge C_{B,K}^dD^3X`$, for any $`k`$ as in (TR3) in the polynomial range. [Exact-norm mixing BM3–BM5](brandt-mixing-for-realized-rank-one-returns.md). [Right-order atom argument](self-return-count-from-spacelike-unit-reflections.md#one-norm-and-one-common-length).

The every-atom assertion extends to higher heights. For fixed $`\epsilon>0`$, $`\tau_F(\mathfrak n)\le C_\epsilon^d (N_F\mathfrak n)^\epsilon`$ on all integral ideals. At primes with $`q^\epsilon\ge2`$ use $`t+1\le2^t`$ for the exponent $`t`$. At the remaining primes take the finite supremum of $`(t+1)q^{-\epsilon t}`$, with at most $`d`$ places over each rational prime below $`2^{1/\epsilon}`$. For $`H(k)>D^5`$ one has $`A\ge D^{4-o_B(1)}`$. Inserting $`\epsilon=1/16`$ into BM5 makes the missing probability strictly smaller than the minimum atom since $`A^{7/8}\ge D^{7/2-o_B(1)}`$. This proves that every $`k`$ with $`H(k)\ge C_B^dD^4`$ yields a self-return on every quaternion class. The function $`t\mapsto\mathop{\mathrm{arcosh}}(1+3X+2X\cosh t)`$ has derivative strictly below one, by squaring its derivative. Thus the successive lengths $`\Delta(k_m)`$ differ by less than $`2L`$.

For a count in the height interval $`[H/16,H]`$, take $`k_0`$ in $`[\sqrt H/(4X),\sqrt H/(2X)]`$ and $`k_\sigma`$ in $`[2,4]`$ at the compact places. The inequalities on $`H(k)`$ follow by (TR3) once $`H`$ is large. At $`H\ge C_B^dD^4`$ the product of the half-widths is $`\sqrt H/(8X)\ge A_0^d D`$ for the absolute constant $`A_0`$ of the translated box estimate. Applying it to $`O_F`$ gives at least $`C_B^{-d}\sqrt H/(X\sqrt D)`$ choices. Each index gives a different length because its primary embedding determines $`k`$, and increasing $`C_B`$ puts the full interval in the every-atom range. This proves the count claimed above. [Translated box estimate in LR3](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

If a record has a tube of radius $`s_{a,i}`$, every self-return of length $`\Delta`$ satisfies $`2s_{a,i}\le\Delta`$, including when all other records were omitted. With $`V_i=e^{2s_{a,i}}`$ and $`e^\Delta\le2\cosh\Delta`$, (TR4) gives $`\Pr_i(V_i>u)\le C_B^dD^{5/2}/u`$ up to the every-atom cutoff. The trivial bound covers $`u<2C_B^dD^2`$. A single every-atom return at height $`C_B^dD^4`$ bounds all $`V_i`$. Integrating the tail proves (TR1), since $`\log D=O_B(d\log(2d))`$. The exact-length estimate gives this first moment in each class. Summing the volumes of the actual disjoint tubes improves the corresponding mean physical factor to the discriminant exponent $`9/4`$. [Disjoint tube volume VP1](volume-packing-and-the-weighted-genus-mean.md).


## Many common lengths below the every-record cutoff

Fix $`0<\theta<1`$ and $`0<\alpha<\theta/2`$. At $`H=D^{5/2+\theta}`$, each fixed binary class has a list of at least $`D^{\alpha-o_B(1)}`$ distinct self-return lengths of heights between $`c_B H`$ and $`H`$. One set of quaternion records of probability at least $`1-D^{-\theta+2\alpha+o_{B,\theta}(1)}`$ has **every length on that list**. This gives simultaneous control across the lengths even if their representation events are correlated.

In the translated binary-vector construction of IB1 take $`X_*=D^{1+\alpha}`$. It yields at least $`C_B^{-d}X_*/D`$ distinct norms $`s`$ such that $`|s_0|`$ is between $`c_1 X_*`$ and $`c_2 X_*`$ and $`0<s_\sigma\le1/64`$ elsewhere. Here $`c_1,c_2>0`$ depend only on $`B`$. This is the distinct-ideal counting step in IB3 applied to $`1-s`$. Keep exactly $`\lfloor C_B^{-d}X_*/D\rfloor`$ such norms, enlarging $`C_B`$ if necessary. Choose the same trace integer $`k_m`$ for the entire list, the largest with $`2(1+c_2 X_* k_{m,0})^2-1\le H`$. It exists eventually because $`\sqrt H/X_*\to\infty`$. The bounded successive ratios give the claimed common height interval. Distinct $`s`$ give distinct primary heights since the primary embedding is injective. For each length (TR3) and BM5 give missing probability at most $`D^{-\theta+\alpha+o_{B,\theta}(1)}`$. The union bound proves the assertion. [Distinct binary norms at a prescribed height](returns-between-inverse-binary-classes.md#a-height-interval-independent-of-the-ideal-class).

The common spectrum on every record is denser still at large lengths. For each $`t`$ with $`\cosh t\ge C_B^dD^4`$ set $`K_t=(\cosh(t/2)-1)/X`$. In the translated box with compact coordinates $`k_\sigma\in[2,4]`$ and $`|k_0-K_t|\le C_0^dD`$ there is at least one $`k\in O_F`$, by LR3. Increase the height constant so that $`k_0\ge K_t/2`$ and $`H(k)`$ is in the every-atom range. The derivative of $`2\mathop{\mathrm{arcosh}}(1+Xy)`$ is at most $`2/y`$ for $`y>0`$. Therefore some self-return length on every quaternion record of this binary class satisfies
```math
                    |\Delta(k)-t|\le
                     C_B^dD^2(\cosh t)^{-1/2}.                       \tag{TR5}
```
