# Geodesic periods in shrinking tempered intervals on the physical five-dimensional quotient

Use the full-level Salem quotient $`X_K`$ of hyperbolic dimension five, with its physical hyperbolic volume. Let $`d\ge2`$ be the trace degree. The binary and quaternion labels describe oriented geodesics of primitive length $`L`$; reversal is the involution (JP4). Work on any collection of geometric axes whose distinct lifts have disjoint open tubes of radius $`b`$. Include self-translates in this condition. Every record of the even-degree finite-split model can be used simultaneously with $`b=d\log(2)/3`$, by (IPR2). Larger radii can be used on selected subsets. [Orbits, stabilizers and reversal](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient). [Separation of all lifted planes](integral-binary-coefficients-and-coplanar-axis-counts.md).

On a geometric axis $`a`$, let $`m_a\in\{1,2\}`$ count its oriented labels and let $`w_a`$ be its pointwise stabilizer order. Put $`c_a=|S^3|Lm_a/(2w_a)`$. For $`p=0`$, use an orthonormal basis $`\phi_j`$ of scalar Laplace eigenfunctions on the compact quotient and write $`P_j(a)=L^{-1}\int_a\phi_j\,ds`$ over a primitive cycle. For $`p=1`$, use coexact Hodge Laplace eigenforms of degree one; write $`P_j(a)=L^{-1}\int_a\phi_j`$ with a chosen orientation. Use only the axes with $`m_a=2`$ in this channel. The integral of a one-form vanishes on a cycle with a reversing symmetry. All eigenvectors use physical volume; components may be handled separately.

There are absolute constants $`A>1,\ b_0,\ c,\ C>0`$ such that, with $`\rho_p=2-p`$ and $`b\ge b_0`$, the *unweighted* spectral interval

```math
 I_p(b)=\left[\rho_p^2+\frac{A^2}{2b^2},
                \rho_p^2+\frac{3A^2}{2b^2}\right]
 \tag{GPW1}
```

satisfies, for arbitrary complex coefficients on the indicated axes,

```math
 c b^{-3}\sum_a |z_a|^2
 \ \le\ \sum_{\lambda_j\in I_p(b)}
       \left|\sum_a \sqrt{c_a}\,z_a\,\overline{P_j(a)}\right|^2
 \ \le\ C b^{-3}\sum_a |z_a|^2 .
 \tag{GPW2}
```

In particular every list of scalar averages, or of oriented one-form periods on the two-label axes, can be interpolated using only eigenvectors in that interval. Its dimension on each component is at least the number of corresponding geometric axes there. The scalar interval tends to $`4`$ from above, and the one-form interval tends to $`1`$ from above. These numbers are spectral parameters for the Laplacian on the original hyperbolic quotient.

Across the components, the scalar interval contains at least $`h|I|/2\ge2hM^2`$ eigenvalues counting multiplicity, where $`h`$ is the binary class count, $`I`$ is the set of proper quaternion labels and $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. Indeed (GPW2) gives full column rank on the geometric axes, each of which has at most two labels. At $`b=d\log(2)/3`$, bounded Salem measure and growing trace degree and root discriminant, this is at least $`D^{7/2-o_B(1)}`$ by the class-number–period estimate. The one-form count is at least $`(h-|C_E[2]|)|I|/2`$, since every label in a binary class outside the two-torsion belongs to a two-element reversal orbit. [Proper quaternion cardinalities, QRC3](ordinary-counts-and-stabilizers-of-quaternion-records.md). [Binary class number and primitive period](the-binary-class-distribution-and-attainable-salem-collars.md#counting-binary-classes-with-a-short-normal).

## Radial extension and its spectral measure

In Fermi coordinates about a lifted axis the metric is $`dr^2+\cosh^2(r)\,ds^2+\sinh^2(r)\,d\omega^2`$, with $`s`$ arclength on the axis and $`\omega\in S^3`$. A radial scalar $`f(r)`$ or tangential form $`f(r)\,ds`$ has squared norm on the tube $`c_a\int |f|^2J_p\,dr`$, where $`J_p=\sinh^3r\,\cosh^{1-2p}r`$. Indeed the oriented stabilizer has translation length $`L`$ and rotation group of order $`w_a`$. Its index in the full axis stabilizer is $`2/m_a`$. The form $`ds`$ descends on the two-label axes; the linear coordinate $`s`$ itself need only be chosen on the lift.

The tangential form is coclosed since its dual vector field has only an axial component independent of $`s`$. In this radial sector the positive Laplacian on its coefficient, as on scalars with their own density, is $`-J_p^{-1}(J_p f')'`$. For the form this follows either by taking the codifferential of $`f'(r)\,dr\wedge ds`$, or by integrating the energy $`\int |f'|^2 J_1\,dr`$. Conjugating by multiplication by $`\sqrt{J_p}`$ gives

```math
 -\partial_r^2+\rho_p^2+V_p(r),\qquad
 V_p(r)=\frac{3}{4\sinh^2 r}+
        \frac{(1-2p)(1+2p)}{4\cosh^2 r}.
 \tag{GPW3}
```

Both potentials are positive, including $`V_1=3(\sinh^{-2}r-\cosh^{-2}r)/4`$. The regular radial solution $`F_{p,\lambda}`$ has $`F(0)=1,F'(0)=0`$. Averaging an eigenfunction over the normal sphere and axial period at radius $`r`$ gives $`P_j(a)F_{0,\lambda_j}(r)`$. For an eigenform take the same average of its coefficient on $`\partial_s`$. This gives $`P_j(a)F_{1,\lambda_j}(r)`$: the radial and axial invariant one-form sectors decouple, as is also seen by testing against every compactly supported tangential form. At the axis the axial field is the unit tangent. Rotation of the normal sphere or translation along a primitive period preserves the average. This is local to a tube and requires no lower bound on the smallest nonzero eigenvalue of $`X_K`$.

For a universal $`v(r)`$ supported in $`0<r<b`$ with $`\int|v|^2dr=1`$, put $`f=v/\sqrt{J_p}`$. Extend the function $`z_a f/\sqrt{c_a}`$, or the form $`z_a f\,ds/\sqrt{c_a}`$, by zero from each disjoint tube. Denote the resulting isometry from counting coordinates by $`U_v`$. Its eigenbasis coefficients are

```math
 \langle U_v z,\phi_j\rangle
   =B_{p,v}(\lambda_j)\sum_a\sqrt{c_a}\,z_a\,\overline{P_j(a)},\qquad
 B_{p,v}(\lambda)=\int v(r)\sqrt{J_p(r)} F_{p,\lambda}(r)\,dr .
 \tag{GPW4}
```

For the tangential test the positive spectrum in this expansion consists of coexact forms: a coclosed form is orthogonal to all exact forms by integration by parts. Possible harmonic mass lies outside (GPW1).

## Two tests for the same interval

Fix real nonnegative $`\chi\in C_c^\infty((1/4,3/4))`$ of unit $`L^2`$ norm. First take $`v=b^{-1/2}\chi(r/b)e^{iAr/b}`$. Equations (GPW3) and disjointness give for every $`z`$

```math
 \left\|\big(\Delta_p-\rho_p^2-A^2/b^2\big)U_v z\right\|
       \le C_0(1+A)b^{-2}\|z\| .
 \tag{GPW5}
```

The derivative terms cost $`\|\chi''\|+2A\|\chi'\|`$ after extracting $`b^{-2}`$; also $`b^2 |V_p(r)|`$ is bounded on the support. Outside (GPW1) the spectral distance from its center is at least $`A^2/(2b^2)`$. Taking $`A`$ a sufficiently large fixed constant puts at least $`3/4`$ of the squared norm inside the interval, simultaneously for every vector. For any specified squared-norm loss $`0<\epsilon<1/2`$, the same calculation permits $`A=C_1/\sqrt\epsilon`$ after enlarging $`b_0`$ as needed.

Write $`u_t=\sqrt{J_p}F_{p,\rho_p^2+t^2}`$. For $`0\le t\le1`$, its value and derivative at $`r=1`$ are uniformly bounded. This follows by integrating $`(J_pF')'=-\lambda J_p F`$ from zero, since $`J_p(r)\asymp r^3`$ on $`(0,1]`$. For $`r\ge1`$, variation of constants in $`u_t''+t^2u_t=V_p u_t`$, with $`|\sin(tx)|/t\le x`$, gives $`|u_t(r)|\le C(1+r)`$. Divide the integral inequality by $`1+r`$ and apply Gronwall using $`\int_1^\infty(1+s)V_p(s)\,ds<\infty`$. Consequently $`|B_{p,v}(\lambda)|\le C b^{3/2}`$ on the interval for $`b\ge b_0(A)`$. Inserting this upper bound into the observed $`3/4`$ mass via (GPW4) proves the lower inequality of (GPW2).

For the other inequality, at $`t=0`$ the regular solution $`u_0\sim r^{3/2}`$ near zero is positive and strictly increasing everywhere since $`u_0''=V_p u_0`$ and $`V_p>0`$. In particular $`u_0(r)\ge c r`$ for $`r\ge1`$. Before the first zero of $`w=u_t/u_0`$ one has $`(u_0^2w')'=-t^2 u_0^2 w`$, with $`w(0)=1`$ and $`u_0^2 w'\to0`$ at zero. Monotonicity gives $`w\le1,\ -w'(r)\le t^2r`$, and hence $`w(r)\ge1-(tr)^2/2`$ throughout $`tr\le1`$. Now use the second, unmodulated test $`v=(b')^{-1/2}\chi(r/b')`$ with $`b'=b/[10(1+A)]`$. On its support $`t r<1`$ for the entire interval. Increasing $`b_0`$ gives $`B_{p,v}(\lambda)\ge c_A b^{3/2}`$ there. The total squared norm in (GPW4) is at most $`\|z\|^2`$ when restricted to this interval. This proves the other half with the same $`I_p(b)`$.

## The unsmoothed collar-weighted operator

Let $`S`$ be the actual normalized binary–quaternion period synthesis, or its centered version, with joint label probability $`\nu_{a,i}=\pi_i/h`$. For any admissible assigned tube weights $`W_j=A_5(s_j)`$, write $`K_W=S D_W S^*`$. For an output $`g`$ start with counting coordinates $`z_j=\sqrt{\nu_j W_j}\,(S^*g)_j`$. In each two-label geometric orbit take the unitary sum and difference $`z_{a,0},z_{a,1}=(z_j\pm z_{\bar j})/\sqrt2`$, with the difference signed using the chosen orientation. At a self-paired orbit take only $`z_{a,0}=z_j`$. Thus $`\sum_{p,a}|z_{a,p}|^2=\langle K_Wg,g\rangle`$. Define $`Q_b(W)`$ by the positive quadratic form that sums the middle of (GPW2) over the two channels with these coefficients. Then

```math
                   cK_W\ \preceq\ b^3 Q_b(W)\ \preceq\ C K_W .
 \tag{GPW6}
```

This holds for the full physical Gram, for every admissible assignment and every output at once. For the entire packet choose the common $`b=d\log(2)/3`$ in sufficiently large degree, independently of the assigned radii used in $`W`$. For a selection already known to admit a larger common radius, apply (GPW6) with that radius on its support. In particular an attained squared norm of order $`c_0^d`$ in the growing-root-discriminant regime of (CTP2) has a centered witness on a single radius $`b\asymp\log D`$ up to a factor $`O(\log D)`$, whose physical energy is detected by these two intervals of width $`O((\log D)^{-2})`$. [Single-radius reduction and physical normalization](the-centered-period-on-large-disjoint-geodesic-tubes.md#reduction-to-one-radius-and-a-set-of-separated-geodesics).

The shrinking spectral bandwidth is independent of the number of labels. The number of Laplace modes in it must grow whenever the corresponding number of geodesics on the components grows. Formula (GPW6) retains arbitrary interference among the actual adjoint values. Estimating their coherent sums against these geometric periods at a field-uniform scale is still needed for the Mahler gap.
