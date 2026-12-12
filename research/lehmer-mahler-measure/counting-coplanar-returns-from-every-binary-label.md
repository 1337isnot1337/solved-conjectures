# Counting coplanar returns from every binary label

In the full-level Salem packet in hyperbolic dimension five, fix a binary ideal label $`J`$ and a quaternion record $`M_i`$ as target. Count incoming geometric axis lifts from **all** binary and quaternion labels, including self-translates, modulo pure translations of the target. Let $`N_{J,i}(H)`$ count the distinct incoming lifts with parallel transported tangents and distance cosine at most $`H`$. A projective timelike line on the target and one quaternion vector suffice to enumerate this entire count. At a split prime the distance parameter determines which of two local source lattices occurs. Thus summation over all binary labels introduces no class-number multiplier. The limiting density is explicit on each individual record.

Use a Salem extension $`E/F`$ of even trace degree $`d`$ with the quaternion algebra split at all finite places. Write $`D=|\mathrm{disc}(F)|`$ and $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. The target lattice is $`J\perp M_i`$ with $`J\bar J=O_E`$ and the usual norm form. All binary labels are represented by relative-norm-one ideals. The positive primitive relative unit is $`\beta`$. A physical geometric lift has a unique axis even when two oriented source labels are related by reversal. [Geometric marking and stabilizers](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient). [Disjointness and coefficient integrality](integral-binary-coefficients-and-coplanar-axis-counts.md).

## One source lattice for each normal line and height

Take one representative of each $`\beta^{\mathbb Z}`$-orbit of rational primary-timelike lines $`Fn\subset E`$, and fix a future generator $`n`$. Put
```math
 s=N_{E/F}(n),\qquad \mathfrak b=\{c\in F:cn\in J\},\qquad
 \mathfrak q=(s)\mathfrak b^2,\qquad
 \mathfrak l=(n)\mathfrak b J^{-1}.                                   \tag{CR1}
```
The integral $`E`$-ideal $`\mathfrak l`$ has relative norm $`\mathfrak q`$. It is primitive with respect to extended base ideals, by the definition of $`\mathfrak b`$. The spacelike tangent is its perpendicular line in $`E`$, generated for example by $`v=n(\lambda-\lambda^{-1})`$. Let $`R_v`$ be the norm reflection fixing $`v`$ and negating $`n`$. It acts by $`R_v(x)=-(n/\bar n)\bar x`$.

For each such normal line sum over $`k\in O_F`$ with
```math
  0\lt k_0\le(H-1)/2,\qquad -1\lt k_\sigma<0\ (\sigma\ne0),\qquad
                    \mathfrak q\mid(k(k+1)).                          \tag{CR2}
```
Write $`w=1+2k`$. Each vector
```math
         z\in 2s\mathfrak b M_i,\qquad N_B(z)=(1-w^2)s                \tag{CR3}
```
gives one lift of height $`w_0`$, by the embedding $`e(v)=v,\ e(n)=wn+z`$. These vectors over all the indicated lines and heights count $`N_{J,i}(H)`$ exactly.

To prove necessity, the two coplanar axes have a unique common perpendicular. Its tangent directions coincide as unoriented spacelike lines in the ambient Lorentz space, giving the rational common line of their binary two-planes. Its orthogonal line in the target is $`Fn`$. Take an integral parametrization of the incoming plane and the preimage of $`v`$. Its binary norm is $`N(v)`$, so multiply the parameter plane by the relative-norm-one ratio taking that preimage to $`v`$. A binary reflection fixing $`v`$ can correct the time sheet. This gives the unique rational isometry $`e`$ onto the incoming plane fixing $`v`$ and preserving the future sheet. The transformed source ideal $`I`$ still has relative norm one. Its binary projection has eigenvalues one on $`v`$ and $`w`$ on $`n`$, where $`w_0=\cosh\Delta>1`$. In particular its formula is
```math
                         C=(1+k)\,\mathrm{id}-k R_v.                   \tag{CR4}
```
Both separate coefficient norms in (CR4) are integral by IPR1; thus $`k^2\in O_F`$ and $`k\in O_F`$. Positivity of the nonzero quaternion norm in (CR3) at all compact places gives $`|w_\sigma|<1`$. The saturated source and target lattices agree on their common tangent, since both are the intersections of their rational planes with the ambient lattice.

At a nonsplit finite prime the norm-one ideals $`I,J`$ are both the local maximal order and $`R_v`$ preserves it. At a split prime write the two exponents of $`J`$ as $`(j,-j)`$ and those of $`n`$ as $`(c,d')`$. Reflection sends the first exponent to $`j'=c-d'-j`$. The two valuations of $`v`$ differ by the same amount as those of $`n`$ because the two valuations of $`\lambda-\lambda^{-1}`$ agree here. Equality of the saturated tangent lines forces the first exponent $`i`$ of $`I`$ to satisfy
```math
                 |2i-c+d'|=|2j-c+d'|=v_{\mathfrak p}(\mathfrak q).
```
Indeed the scalar ideal taking $`n`$ into a lattice of exponent $`i`$ has valuation $`\max(i-c,-i-d')`$, and the valuation for $`v`$ differs from this by a fixed constant. This gives exactly $`I=J`$ or $`I=R_v J`$ locally. In particular $`\{a:an\in I\}=\mathfrak b`$ globally. When $`j\ne j'`$ the choice $`I=J`$ requires $`v_{\mathfrak p}(k)\ge|j-j'|`$ by separate integrality, and $`I=R_v J`$ requires $`v_{\mathfrak p}(k+1)\ge|j-j'|`$. Conversely the indicated divisibility makes $`C:I\to J`$ and $`C^\dagger:J\to I`$ integral. This works at split dyadic primes as well. Since consecutive integers are coprime, (CR2) thus specifies one local lattice everywhere, even when both descriptions coincide.

For the quaternion projection one has $`Z(x)=B_E(x,n)z/(2s)`$ with the full norm-polar form $`B_E`$. Its exact integral condition, including integrality of its adjoint, is $`Z(I^\#)\subset M_i`$, since $`M_i`$ is polar-unimodular and $`I\subset I^\#`$. By polar duality $`B_E(I^\#,n)=\mathfrak b^{-1}`$: the inverse of this fractional ideal consists precisely of the scalars taking $`n`$ into $`I`$. This proves the lattice condition (CR3). Its norm equation requires the effective ideal
```math
                     \mathfrak m=(k(k+1))\,\mathfrak q^{-1}             \tag{CR5}
```
to be integral. Conversely for (CR2) and any vector in (CR3), choose the local source ideals just specified and glue them to the norm-one ideal $`I`$. The map is an integral isometry with integral adjoint and splits off $`I`$. Its local complementary lattice is polar-unimodular and rationally split, hence splits as two integral hyperbolic planes at every finite prime. This is the full-level completion argument, including proper orientation and residue characteristic two. Therefore the plane belongs to an actual incoming marked record. Its common tangent, future foot and the prescribed norm $`s`$ recover $`n`$ up to the chosen convention, then $`w,z`$. Nontrivial pure translations move its target foot. Counting line orbits and their vectors gives precisely one count per geometric incoming lift orbit. [Full-level completion](realized-rank-one-perpendiculars.md#completing-a-binary-embedding-to-a-marked-record).

## Density summed over all normal directions

The proper quaternion mean of (CR3) is exactly $`\sigma_1(\mathfrak m)/M`$, with $`\sigma_1`$ the absolute ideal divisor sum; this is the fractional one-vector Brandt formula. At fixed field define
```math
 c(\mathfrak q)=\frac{3}{8\pi^2}\left(\frac{2\pi^2}{3}\right)^dD^{-2}
 \prod_{\mathfrak p\nmid\mathfrak q}(1+(N\mathfrak p)^{-2})
 \prod_{\mathfrak p^e\parallel\mathfrak q}2(N\mathfrak p)^{-2e},
 \qquad c_J=\sum_{[Fn]} c(\mathfrak q_n).                             \tag{CR6}
```
For each target quaternion record separately,
```math
          \lim_{H\to\infty}
             \frac{N_{J,i}(H)}{V_4(\mathop{\mathrm{arcosh}}H)}=c_J,
 \qquad V_4(R)=2\pi^2\int_0^R\sinh^3t\,dt .                          \tag{CR7}
```
For one fixed line this is the unit-marked height integral with $`\mathfrak q`$ in place of the squarefree parity ideal. In the divisor expansion $`\sigma_1(\mathfrak m)=N\mathfrak m\sum_{\mathfrak a\mid\mathfrak m}(N\mathfrak a)^{-1}`$, the congruence on $`k`$ has $`2^{\omega(\mathfrak q\mathfrak a)}`$ residues modulo $`\mathfrak q\mathfrak a`$ even at arbitrary prime powers. At $`\mathfrak p^e\parallel\mathfrak q`$ its local density sum is $`2(N\mathfrak p)^{-e}/(1-(N\mathfrak p)^{-2})`$; (CR5) supplies the second factor $`(N\mathfrak p)^{-e}`$. The remaining local factors and the primary and compact integrals are exactly those of UT1. [Fractional Brandt mean](sphere-packing-in-binary-classes-of-small-effective-norm.md#the-determinant-ideal-in-the-quaternion-count). [Height integral and Euler factors](saturated-unit-orthogonal-perpendiculars.md#the-height-limit-including-the-divisor-tail).

There are at most $`2\cdot2^{\omega(\mathfrak q)}`$ normal-line orbits over a given ideal $`\mathfrak q`$. At a split prime primitivity puts its entire exponent in $`\mathfrak l`$ on one side. At an inert prime the exponent is zero and at a ramified prime it is zero or one. This gives at most $`2^{\omega(\mathfrak q)}`$ choices of $`\mathfrak l`$. For two lines with the same $`\mathfrak l`$ the ratio $`u=n'/n`$ generates an extended fractional ideal, so $`u/\bar u`$ is a norm-one unit. It is primary-positive since both lines are timelike. Writing it as $`\beta^j`$, the parity of $`j`$ determines the line orbit: for even $`j=2m`$ one has $`u/\beta^m\in F^\times`$. This proves the bound and absolute convergence of (CR6).

Here are details for interchanging the infinite sum with the limit. Put $`Q=N\mathfrak q`$ and $`A=N\mathfrak a`$. Only $`QA\ll H^2`$ occur, by the norm of $`k(k+1)`$. In each residue modulo $`\mathfrak q\mathfrak a`$ distinct allowable $`k`$ have primary spacing at least $`QA`$ by the product of their compact differences. The contribution beyond $`Q>T`$ to the normalized mean is therefore at most a field-dependent constant times
```math
 H^{-1}\sum_{QA\ll H^2}\frac{2^{\omega(\mathfrak q)+\omega(\mathfrak q\mathfrak a)}}{QA}
       +\sum_{Q>T,A\ge1}\frac{2^{\omega(\mathfrak q)+\omega(\mathfrak q\mathfrak a)}}{Q^2A^2}.
```
The first term vanishes by Rankin summation at a fixed exponent just above one, and the second tends to zero with $`T`$. For individual records the pointwise Brandt error per represented norm is $`O_{F,e}((N\mathfrak m)^{1/2+e})`$. There are $`O_F(H)`$ possible $`k`$ by spacing, and each allows at most $`H^{o_F(1)}`$ total normal lines by the ideal-divisor bound and (CR2). Summing gives error $`O_{F,e}(H^{2+e})`$ after adjusting $`e>0`$. This proves (CR7) on each target. Uniform estimates when the field varies are given in the [quantitative count and joint collar bound](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md).

## Which binary labels carry the density

Let $`h=|C_E|`$ and let $`\mathcal S`$ be the group of totally positive relative norms in $`F^\times`$ with even valuations at all finite primes, modulo $`F^{\times2}`$. Denote its image under the first-frequency map FSH4 by $`H_2\subset C_E[2]`$. This same group controls the total density after averaging over all binary labels. For bounded Salem measure as $`d\to\infty`$,
```math
 \frac1h\sum_{J\in C_E}c_J=
 \frac{3}{8\pi^2}\left(\frac{2\pi^2}{3}\right)^d D^{-2}
                \frac{|\mathcal S|}{h}\exp(o_B(d)).                   \tag{CR9}
```
The following finite-ideal description gives the precise sum underlying the degree-exponential estimate.

Fix a primitive integral ideal $`\mathfrak l`$ and $`\mathfrak q=N_{E/F}\mathfrak l`$. Across all target labels and their normal lines, the number of occurrences of this $`\mathfrak l`$ is either zero or exactly $`|\mathcal S|`$. It equals the number of squareclasses $`s\in F^\times/F^{\times2}`$ satisfying three conditions: $`s`$ is a relative element norm, its primary sign is negative and all compact signs positive, and the fractional ideal $`\mathfrak q(s)^{-1}`$ is a square. In fact select $`n`$ with $`N_{E/F}(n)=s`$ and the unique ideal $`\mathfrak b`$ with $`(s)\mathfrak b^2=\mathfrak q`$. Then $`J=(n)\mathfrak b\,\mathfrak l^{-1}`$ is a norm-one ideal. Primitivity gives $`\mathfrak l^{-1}\cap F=O_F`$, hence $`(J/n)\cap F=\mathfrak b`$ as required. The choices of a generator $`n`$ at fixed norm differ by a norm-one scalar, identifying the two target labels and the two lines together. Its primary sign can be corrected by minus one. Rescaling $`n`$ by $`F^\times`$ leaves this pair unchanged, and the stabilizer units of the target act on its lines precisely by pure translations up to sign. This proves bijectivity. If one such squareclass exists the others are its products by $`\mathcal S`$.

More precisely the target labels for this ideal form one coset of $`H_2`$ with multiplicity $`|\ker(\mathcal S\to H_2)|\le2`$ at each label: multiplying $`s`$ by $`N(u)`$ multiplies $`J`$ by $`(u)\mathfrak t`$ with $`\mathfrak t^2(Nu)=O_F`$, exactly FSH4. Thus (CR6) can be averaged by summing $`c(\mathfrak q)|\mathcal S|/h`$ over the primitive ideals passing this norm and sign test. [The norm squareclasses, their image and kernel](two-torsion-in-the-first-cusp-frequency.md#the-kernel-and-the-missing-binary-two-torsion).

For the lower bound in (CR9), take the primitive ideal from $`J=O_E`$ and $`n=\lambda-\lambda^{-1}`$. Its $`\mathfrak q`$ is the squarefree parity ideal $`\mathfrak r`$ in UT2, with norm $`\exp(o_B(d))`$. For the upper bound drop the norm and sign test. There are at most $`2^{\omega(\mathfrak q)}`$ primitive ideals for each relative norm, giving an Euler product bounded by $`\zeta_F(2)^{O(1)}=\exp(o_B(d))`$ after removing the displayed archimedean and discriminant factors. This uses sparsity of bounded-norm primes in a bounded Salem family. The single lower-bound term, after counting its entire squareclass fiber, differs from the full sum by at most a subexponential factor in the degree. [Prime sparsity and relative discriminant](relative-lvalue-damping.md). [Parity ideal of the marked direction](saturated-unit-orthogonal-perpendiculars.md#exact-integral-parametrization).

For example, along $`D^{1/d}\to\infty`$ and for fixed $`\epsilon>0`$, all but $`D^{-\epsilon+o_B(1)}`$ of the total limiting density is carried by at most $`|H_2|D^{\epsilon+o_B(1)}`$ binary labels. Keep the cosets of primitive ideals with $`N\mathfrak q\le D^\epsilon`$. Rankin summation at any fixed exponent above one bounds their number by $`D^{\epsilon+o_B(1)}`$, and bounds the omitted Euler sum at exponent two by $`D^{-\epsilon+o_B(1)}`$. Take the degree limsup and then let the excess above one tend to zero. Divide by the single lower-bound term above. This is a concentration statement for **coplanar arc density**. The collar-weighted spectral energy involves an additional, unbounded factor on individual records.

## The density gain in the icosian model

Take $`F=\mathbb Q(\phi)`$, $`\phi=(1+\sqrt5)/2`$, $`\lambda+\lambda^{-1}=\phi^2`$ and $`J=O_E`$. Here both rings have class number one and $`\beta=\lambda`$. Every primitive integral ideal $`\mathfrak l`$ gives exactly one timelike line orbit in (CR6). Indeed take a generator, whose primary norm sign can be made negative by multiplying by the unit $`\lambda-1`$ of negative primary norm. Primitivity then gives $`\mathfrak b=O_F`$. Conversely for any other line with this ideal we may rescale its generator by $`F^\times`$ to arrange the same $`\mathfrak b`$. The two generators differ by a unit of positive primary norm. If its ratio to its conjugate were an odd power of $`\lambda`$, dividing by a power of $`\lambda`$ would give a unit proportional over $`F`$ to $`1+\lambda`$. But $`N_{E/F}(1+\lambda)=2+\phi^2`$ generates a prime ideal of norm eleven, which a base square cannot turn into a unit. Even powers give the same line orbit. [Class groups, primitive period and first unmarked return](first-perpendicular-return-in-the-icosian-model.md).

At split primes of $`E/F`$ each positive exponent gives two primitive ideals. At the sole ramified prime $`\mathfrak p_{11}`$ there is just one nontrivial option to exponent one. The marked unit count takes only $`\mathfrak q=\mathfrak p_{11}`$ for its single marked direction. Dividing the full (CR6) by that marked intensity gives
```math
        \frac{c_{O_E}}{c(\mathfrak p_{11})}
              =62\prod_{\mathfrak p\ {\rm split\ in}\ E/F}
                      \left(1+\frac{4(N\mathfrak p)^2}{(N\mathfrak p)^4-1}\right).
                                                                        \tag{CR8}
```
In particular the all-coplanar density is between **66.8505 and 66.8613 times the marked-unit density**. The [exact PARI/GP check](verify_unit_marked_shells.gp) rounds the finite product outward and bounds the omitted logarithm by $`8/[P(1-P^{-4})]`$ at rational prime cutoff $`P=50000`$. It also tests a split-prime switch: $`n=2\lambda-\phi`$ has primitive ideal of relative norm $`(3)`$, and $`k=3\phi^4-1`$ selects the reflected source lattice over three. There are exactly 1,440 lifts for this line and height. These are counts of actual lifts modulo pure translations of the target; an orbifold count quotienting by all target rotations has different weights.
