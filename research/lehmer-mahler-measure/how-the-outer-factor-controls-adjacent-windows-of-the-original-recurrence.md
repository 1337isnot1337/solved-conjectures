# How the outer factor controls adjacent windows of the original recurrence

Let $`P`$ be real and monic of degree $`d\ge1`$, with $`c=P(0)=\pm1`$ and roots $`\alpha_i`$ counted with multiplicity. Put $`H=\sum_i\ln^+|\alpha_i|`$. For any solution of $`P(S)v=0`$, where $`S`$ shifts the samples forward, let $`T`$ take its first $`d`$ samples to its next $`d`$. Give both sample blocks their Euclidean norm. Set $`b_i=\alpha_i`$ for $`|\alpha_i|\le1`$ and $`b_i=1/\overline{\alpha_i}`$ otherwise. Form $`O(z)=\prod_i(1-b_i z)`$. For an analytic germ $`a`$ at zero let $`L_a`$ be its lower triangular Taylor convolution matrix of size $`d`$, with $`(L_a)_{ij}=[z^{i-j}]a`$ for $`0\le j\le i<d`$. The matrix $`M=L_O^{-1}L_O^{\mathsf T}`$ has exactly reciprocal singular values. The ordinary continuation on the folded roots has a separate expression in (6).

## The ordered singular values

Write $`y_i=\ln\sigma_i(T)`$ and $`u_i=\ln\sigma_i(M)`$, both in decreasing order. Then

```math
 \sum_i(y_i-u_i)_+\le dH,\qquad \sum_i(u_i-y_i)_+\le dH.              \tag{1}
```

The ordered lists have $`\ell^1`$ distance at most $`2dH`$, any sum over the same subset of indices differs by at most $`dH`$, and $`u_{d+1-i}=-u_i`$. Also $`|\ln\det(I+T^*T)-\ln\det(I+M^*M)|\le2dH`$.

Put $`f(z)=z^dP(1/z)=\prod_i(1-\alpha_i z)`$ and $`g(z)=P(z)/c`$, both normalized at zero. With $`x=(v_0,\ldots,v_{d-1})`$ and $`y=(v_d,\ldots,v_{2d-1})`$, the recurrence gives $`L_f y=-c L_g^{\mathsf T}x`$. Thus $`T=-c L_f^{-1}L_g^{\mathsf T}`$ and $`|\det T|=1`$. In the power basis modulo $`P`$, $`T`$ is the transpose of multiplication by $`X^d`$, since the remainder coefficients express $`v_{d+j}`$ in terms of the initial $`v_i`$. This includes repeated roots and their generalized solutions.

On the circle $`|f|=|g|=e^H|O|`$. The ratios $`B=f/(e^HO)`$ and $`B'=g/(e^HO)`$ are finite Blaschke products up to constants of modulus one. The exterior roots in $`f`$ give the reflected factors. Reversal in $`g`$ interchanges the interior and exterior zeros and gives the same normalized outer factor. Conjugation preserves each multiset because the coefficients are real. All unit-circle zeros cancel with their full multiplicities. Both products have constant coefficient $`e^{-H}`$. Multiplication by either product is an isometry on the Hardy space of square-summable Taylor coefficients, so its compression to the first $`d`$ coefficients is a contraction. The exact identity $`L_aL_b=L_{ab}`$ and the triangular determinant give

```math
 T=-c L_B^{-1}M L_{B'}^{\mathsf T},\qquad
 |\det L_B|=|\det L_{B'}|=e^{-dH}.
```

Every singular value of $`M L_{B'}^{\mathsf T}`$ is at most the corresponding singular value of $`M`$. Left multiplication by $`L_B^{-1}`$ raises each singular value. Relative to this one intermediate matrix, the logarithmic increments to each ordered list are nonnegative and sum to $`dH`$ by the determinant identity. This proves (1). Applying the same argument to the increasing function $`t\mapsto\ln(1+e^{2t})`$, of Lipschitz constant two, proves the determinant comparison. The coordinate reversal $`J`$ satisfies $`JL_OJ=L_O^{\mathsf T}`$, so $`JMJ=M^{-1}`$ gives reciprocity.

## An upper bound from angular tails

Let $`V(t)=\ln|O(e^{2\pi it})|`$ on the probability circle. Its integral is zero. For $`0\le r\le d`$ put $`K_r(V)=\inf_{a\in\mathbb R}[ra+d\int(V-a)_+]`$. Then

```math
 \sum_{i=1}^r y_i\le dH+K_r(V)+K_r(-V),\qquad
 \sum_i\ln^+\sigma_i(T)\le dH+d\inf_{a\in\mathbb R}\int |V-a|.         \tag{2}
```

The same bounds hold for the inverse by (1) and reciprocity. The two $`K_r`$ terms give $`d`$ times the integral of $`V`$ over its highest $`r/d`$ fraction minus the integral over its lowest $`r/d`$ fraction. This follows by choosing a quantile in the infimum, with fractional level sets at atoms. For the second inequality use thresholds $`a`$ and $`-a`$ and then maximize over $`r`$.

For $`g=O`$ or $`1/O`$ let $`v=\ln|g|`$ on the circle and fix $`a\in\mathbb R`$. This function is integrable even at unit-circle zeros. In the open disk $`\ln|g|`$ is its Poisson integral, by the expansion of each $`\ln|1-b_i z|`$ and radial approximation in $`L^1`$ for boundary zeros. Take the zero-free analytic function $`F`$ whose logarithmic modulus is the Poisson integral of $`(v-a)_+`$, normalized by $`F(0)>0`$. It exists by taking a harmonic conjugate in the disk and exponentiating. Positivity gives $`\|1/F\|_\infty\le1`$. The inequality $`v-(v-a)_+\le a`$ gives $`\|g/F\|_\infty\le e^a`$. All singular values of $`L_F`$ are at least one and their logarithmic sum is $`\ln|\det L_F|=d\int(v-a)_+`$. Since $`L_g=L_{g/F}L_F`$, we get $`\ln\|\bigwedge^r L_g\|\le ra+d\int(v-a)_+`$. Apply this to both factors of $`M`$ and use (1). A uniform bound on the mean absolute angular oscillation in the prescribed height band remains open.

## A cutoff for the original two-window gains

Suppose $`P`$ is also squarefree and integral. Set $`\rho=e^{-1/d}`$, $`L=-\ln(1-\rho)`$, $`U=dL+2(d-1)H+(d-1)/2`$ and $`C_d=3/2+2\sqrt{LU}`$. For both signs,

```math
 \sum_i(\pm y_i-C_d)_+\le dH.                                         \tag{3}
```

The folded discriminant bound is $`\sum_{j\ge1}\rho^j|\sum_i b_i^j|^2/j\le U`$. Its left side equals $`-\sum_{i,l}\ln|1-\rho b_i\overline{b_l}|`$. Each diagonal term is at most $`L`$. Off the diagonal use $`|1-\rho w|\ge\sqrt{\rho}|1-w|`$ on $`|w|\le1`$ and $`|1-b_i\overline{b_l}|\ge|\alpha_i-\alpha_l|/[\max(1,|\alpha_i|)\max(1,|\alpha_l|)]`$. Multiplication over ordered pairs and $`|\mathrm{disc}(P)|\ge1`$ give the bound. Cauchy–Schwarz on the logarithmic series gives $`\sup_{|z|=1}|\ln|O(\rho z)||\le\sqrt{LU}`$. The same pointwise inequality gives $`\|O\|_\infty\le\exp(1/2+\sqrt{LU})`$. With $`D_\rho=\mathrm{diag}(1,\rho,\ldots,\rho^{d-1})`$, the identity $`L_{1/O(\rho\,\cdot)}=D_\rho L_{1/O}D_\rho^{-1}`$ gives $`\|L_{1/O}\|\le\exp(1+\sqrt{LU})`$. Thus $`|u_i|\le C_d`$ and (1) proves (3). In each fixed band $`H\le B_0`$ one has $`C_d\ll_{B_0}\sqrt d\ln(2d)`$. [Folded discriminant estimate](what-matching-to-a-finite-grid-controls-in-the-scattering-determinant.md).

Let $`J_P=\ln\det(I+T^*T)=\ln D_d(P)`$, where $`D_d(P)`$ is the Gram determinant of the first $`d`$ shifts of the coefficient vector of $`P`$. Indeed, the $`d`$ equations on the two sample blocks have matrix $`[c L_g^{\mathsf T}\mid L_f]`$, whose rows are precisely those consecutive shifts in chronological order. Its Gram determinant is $`(\det L_f)^2\det(I+TT^{\mathsf T})`$, and $`\det L_f=1`$. Since $`|\det T|=1`$,

```math
 J_P=d\ln2+\sum_i\ln\cosh y_i,\qquad
 \sum_i y_i^+=\sum_i y_i^-\ge (J_P-d\ln2)/2.
```

For $`v>0`$ let $`r_\pm`$ count $`\pm y_i\ge v/2`$. The sum of all positive parts for each sign is at most $`dv/2+r_\pm C_d+dH`$ by (3). Thus

```math
 r_\pm\ge\frac{(J_P-d\ln2-dv-2dH)_+}{2C_d}.                          \tag{4}
```

The corresponding right singular subspaces consist of initial sample blocks on which every solution has second-window energy at least $`e^v`$ times the initial energy, or at most $`e^{-v}`$ times that energy, respectively.

Consider nontorsion units all of whose positive powers preserve degree, with log Mahler measures $`H_0\to0`$ and degrees $`d`$. Fix $`h>0`$. Choose $`2^s\asymp1/[H_0\ln(1/H_0)]`$ and $`a=\lceil h/(2^{s-1}H_0)\rceil`$. The minimal polynomial $`P`$ of the power $`a2^{s-1}`$ has $`H\to h`$. The power-congruence and even-column estimate gives $`J_P\ge sd\ln(2)/2`$. Write $`\ell=\ln(1/H_0)`$. For any fixed $`0<\kappa<1/2`$, take $`v=\kappa\ell`$ in (4) to obtain, for each sign,

```math
 r_\pm\gg_{h,\kappa}\frac{\sqrt d\,\ell}{\ln(2d)}.                    \tag{5}
```

This tends to infinity since $`d\to\infty`$ by Northcott. All expanding and contracting conjugates are allowed. For Salem numbers there is also a result on exclusively neutral subspaces. Ruling out the behavior in (5) for the selected powers remains open. [Power congruences and the Gram determinant, (2)–(4)](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#congruences-between-powers-and-their-binary-zonotopes). [Salem’s neutral subspaces](how-many-channels-carry-the-finite-scattering-determinant.md#consequence-for-an-arithmetic-near-counterexample).

## A contraction from the original samples to the finite scattering model

Write $`O^*(z)=z^d O(1/z)`$. On the unit circle $`f(z)g(z)=z^d|f(z)|^2/c`$ and $`O(z)O^*(z)=z^d|O(z)|^2`$. Hence $`O^*=c B B' O`$ as analytic functions. The monic folded polynomial $`O^*`$ gives the ordinary undamped continuation $`T_f=-L_O^{-1}L_{O^*}^{\mathsf T}`$, including repeated nodes. The factor identity and commutativity of lower triangular Taylor multipliers give

```math
 T_f=L_B T L_B^{\mathsf T}.                                            \tag{6}
```

For $`0<\rho<1`$, let $`T_\rho`$ be the finite scattering matrix taking $`d`$ samples on the damped folded roots $`\rho b_i`$ to the next $`d`$ samples. Multiplying each folded solution by $`\rho^j`$ at time $`j`$ works also for repeated roots. With $`D_\rho=\mathrm{diag}(1,\rho,\ldots,\rho^{d-1})`$ this gives $`T_\rho=\rho^d D_\rho T_f D_\rho^{-1}=\rho D_\rho T_f\,\mathrm{diag}(\rho^{d-1-j})_{0\le j<d}`$. Both diagonal matrices in the last product are contractions, as are $`L_B`$ and its transpose. The monic reciprocal polynomial $`f/c`$ has exactly the same folded roots, using conjugation invariance. Reversing the $`2d`$ physical samples interchanges the two windows, so reciprocal continuation is $`JT^{-1}J`$. At each ordered index,

```math
 \sigma_i(T_\rho)\le \rho\,\sigma_i(T_f)
 \le \rho\,\min\{\sigma_i(T),\sigma_i(T^{-1})\}.                        \tag{7}
```

The intermediate comparison $`\sigma_i(T_f)\le\sigma_i(T)`$ costs exactly $`2dH`$ summed in logarithms since $`|\det T_f|=e^{-2dH}`$. The singular vectors may differ between matrices. The inequalities compare the dimensions at each threshold.

If the damped model has $`r`$ directions spanning a subspace where the second-window energy is at least $`G>0`$ times the first, the original recurrence has two subspaces of dimension at least $`r`$. On one the energy ratio is at least $`G/\rho^2`$ and on the other it is at most $`\rho^2/G`$. This holds in every signature. At $`\rho=e^{-1/d}`$ write $`I`$ for the finite scattering integral at section size $`d`$. The damped bound applies with $`r\ge(I-dv)_+/(4\sqrt{LU})`$ and $`G=e^v-1`$ for each $`v>0`$. In particular $`G>1`$ gives simultaneous expansion and contraction for undamped original samples. [Finite scattering integral and its damped sample subspaces, (1)–(5)](how-many-channels-carry-the-finite-scattering-determinant.md#a-single-channel-cannot-carry-the-whole-lower-bound).
