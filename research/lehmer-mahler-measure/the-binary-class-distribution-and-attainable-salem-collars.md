# How the binary class distribution affects attainable Salem collars

In the full-level five-dimensional Salem model, let the even trace degree $`d`$ and trace-field root discriminant $`D^{1/d}`$ tend to infinity. The Salem measure is bounded by $`B`$ and the quaternion algebra is split at all finite places. Write $`C_E`$ for the binary norm-one ideal class group, $`h=|C_E|`$, $`g_2=|C_E[2]|`$, and $`P_J`$ for the least norm of a primitive timelike normal ideal at $`J`$. The constants below are uniform over the binary labels. We give one assignment of disjoint collars whose radius increases with $`P_J`$, determine how many classes can have small $`P_J`$, and compute the leading discriminant exponent of the ordinary period at that assignment.

## Counting binary classes with a short normal

Let $`R=N_F\mathop{\mathrm{rad}}\mathfrak d_{E/F}`$ and let $`\theta:\mathrm{Cl}(E)\to C_E`$ send an ideal to its quotient by its conjugate. The least norm $`m(c)`$ in a preimage class satisfies $`m(J^{-2})\le P_J\le Rm(J^{-2})`$. For every fixed $`u>1`$ and every $`X\ge1`$,

```math
 \begin{aligned}
 g_2 R^{-u}\ \le\ \sum_{J\in C_E}P_J^{-u}
      &\le g_2\,\zeta_E(u),
 \\ \#\{J:P_J\le X\}&\le g_2 X^u\zeta_E(u).
 \end{aligned}
 \tag{BC1}
```

The square map has fibers of size $`g_2`$ on its image. Sum over the distinct images, choosing one integral ideal realizing each least norm. Those ideals are different, so the Dirichlet series bounds their reciprocal moment. For the lower bound, all two-torsion labels have trivial image and $`m(1)=1`$. The same argument with the cutoff $`X`$ gives the counting bound. The small-prime estimate (LF6) yields $`\log\zeta_E(u)=o_{B,u}(d)`$ by the Euler argument for $`F`$ and $`\zeta_E(u)\le\zeta_F(u)^2`$. Also $`\log R=o_B(d)`$. Thus the reciprocal moment equals $`g_2\exp(o_{B,u}(d))`$. [Normal ideals (EN1)](finite-geodesic-counts-on-every-even-binary-direction.md). [Small-norm primes and Euler products](relative-lvalue-damping.md).

The Salem case of (UR1) gives $`hL_*=\sqrt D(2\pi)^{-d}\exp(o_B(d))`$. The primitive $`L_*`$ satisfies $`\log L_*=o_B(d)`$: a primitive relative unit with positive expanding value generates $`E`$, since a power equals the original Salem unit up to sign, and Dobrowolski's lower bound applies to it. Its logarithm is at most $`\log B`$. In particular $`h=D^{1/2+o_B(1)}`$. The detected two-torsion subgroup $`H_2`$ has index at most $`2^{r_f}=\exp(o_B(d))`$ in $`C_E[2]`$. For every fixed $`0<\alpha<1/2`$ this gives a dichotomy, applied field by field:

* If $`|H_2|\ge D^\alpha`$, the assignment below realizes at least $`D^\alpha`$ ordinary Gram eigenvalues of size at least $`c_B^dD^{-7/5}`$.
* At the fields with $`|H_2|<D^\alpha`$, for every fixed $`0<\rho<1/2-\alpha`$, the fraction of binary classes with $`P_J\le D^\rho`$ is at most $`D^{\alpha+\rho-1/2+o_B(1)}`$.

For the second assertion apply (BC1) at fixed $`u=1+\epsilon`$ and let $`\epsilon`$ tend to zero after the discriminant limit. [Class number times primitive period (UR1)](class-numbers-relative-regulators-and-the-translated-unit-count.md). [Primitive period bound](sharp-period-scale-from-the-dyadic-weil-action.md). [Index of the detected two-torsion (FSH2)](two-torsion-in-the-first-cusp-frequency.md).

## One assignment at class-dependent radii

Choose $`a_B>1`$ sufficiently large and define a distance-cosine cutoff and tube radius by

```math
 H_J=a_B^{-d}\min(D^{3/5}P_J^{2/5},D^{6/7}),\qquad
 r_J=\tfrac12\mathop{\mathrm{arcosh}}H_J .
 \tag{BC2}
```

All cutoffs tend to infinity. Retain exactly the records with no incoming self-return or common perpendicular from any binary class through their own cutoff, and give their lifts radius $`r_J`$. Omit the others. Conjugation preserves the norm ideals and timelike condition, so $`P_{J^{-1}}=P_J`$ and reversal respects the choice. For two retained lifts, the endpoint with the larger radius tested the other axis at distance at least the sum of both radii. Distinct lifts of the same record are covered by the self-return test. The separation theorem (IPR2) excludes intersections. Thus these open tubes are simultaneously disjoint.

The omission probability is $`O(2^{-d})`$ on every label. Indeed (WC3) gives at most $`C_B^d D^{-3/2}H_J^{5/2}/P_J`$ for the mean coplanar count. The skew contribution (WC4) is bounded by $`C_B^d D^{-5/2}H_J^{3/2}(1+H_J+H_J^2/\sqrt D)`$. For the last summand $`D^{-3}(D^{6/7})^{7/2}=1`$, and the other two summands save a fixed power of $`D`$. Increasing $`a_B`$ absorbs all constants. On classes with $`P_J\ge D^\rho`$, $`0<\rho<1/2`$, the retained radius is at least $`((3+2\rho)/10-o_B(1))\log D`$. [Both incoming counts (WC3–WC4)](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md). [Separation of distinct lifts](integral-binary-coefficients-and-coplanar-axis-counts.md).

All retained weights $`W=A_5(r_J)`$ dominate a common weight of order $`a_B^{-d}D^{3/5}`$. Apply (DO1) at this common weight on the very same retained set. The per-label retained fractions tend uniformly to one, the centered error satisfies $`\|S_c\|^2\le D^{-5/2+o_B(1)}`$, and the unit frequencies have $`|H_2|`$ singular directions at squared scale at least $`c_B^dD^{-2}`$. Positive order then gives the first branch of the dichotomy and

```math
 \lambda_{|H_2|}(S D_W S^*)\ge c_B^dD^{-7/5}.
 \tag{BC3}
```

Here $`S=\sqrt{hL_*}\,\mathcal T`$ is the ordinary normalized synthesis in the Petersson output norm. [Gram comparison and the common-radius band](period-eigenvalues-on-simultaneous-collars-and-determinant-orbits.md).

## The price of placing the larger radii on these classes

For any weight assignment with $`0\le W_{J,i}\le C_B^dD^{3/5}P_J^{2/5}`$, the ordinary normalized Gram satisfies

```math
 \lambda_1(SD_WS^*)\le D^{-7/5+o_B(1)}.
 \tag{BC4}
```

This upper bound includes (BC2), since $`A_5(r_J)\ll H_J`$. To prove it, first recall that $`P_J\le D`$ eventually, uniformly by (EN1) and Minkowski's bound in degree $`2d`$. Therefore $`\sup W\le D^{1+o_B(1)}`$. The centered map, whose unweighted squared norm is at most $`D^{-5/2+o_B(1)}`$, contributes squared norm at most $`D^{-3/2+o_B(1)}`$.

For the genus mean let $`m_0(J)`$ be the smallest common effective norm of a nonzero pure row in that binary class, with infinity allowed. Equation (BSP3) applied to the common denominator, an extended base ideal, constructs a timelike normal with $`P_J\le C_B^d m_0(J)`$ at every finite minimum. The compression estimate used in (CTP1) gives squared norm at most $`D^{-2+o_B(1)}/V`$ on $`m_0(J)\ge V`$, uniformly for $`1\le V\le D`$. A shell $`U\le P_J<2U`$, $`1\le U\le D`$, lies in this compression with $`V=\max(1,U/C_B^d)`$ (enlarge the constant so $`C_B\ge1`$). Its mean weight at each class is at most $`C_B^dD^{3/5}(2U)^{2/5}`$. Consequently the shell contributes at most $`D^{-7/5+o_B(1)}U^{-3/5}`$ to the squared norm of the weighted genus mean. Its output covariances add over disjoint shells. Summing over dyadic $`U`$, then applying the triangle inequality to the centered and genus-mean synthesis maps, proves (BC4). [Common-denominator compression](the-centered-period-on-large-disjoint-geodesic-tubes.md#the-weighted-genus-mean-on-the-whole-quotient). [Construction of the normal (BSP3)](sphere-packing-in-binary-classes-of-small-effective-norm.md).

Together (BC3) and (BC4) determine the leading eigenvalue of (BC2) to the discriminant exponent $`D^{-7/5+o_B(1)}`$, including when most binary classes have the larger collars. To reach a bound of order $`c^d`$ by these physical periods, some record's weight must exceed the scale assumed in (BC4) by more than any fixed degree-exponential factor along a family with growing root discriminant. This tests the specified method of allocating larger collars. A maximizing admissible assignment and a Mahler gap remain open.
