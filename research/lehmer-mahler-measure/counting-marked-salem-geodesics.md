# Counting primitive marked Salem geodesics

Fix a Salem extension $`E/F`$, a quaternion norm lattice, and the marked
finite-level special orthogonal quotient of [JP2–JP4](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient).
The physical real place has hyperbolic dimension five. Put $`d=[F:\mathbb Q]`$,
$`D=|\mathop{\mathrm{disc}}F|`$, and let $`L=\log\beta`$ for the primitive
positive relative norm-one unit. We count the images of primitive
geodesic records across the components of this quotient, identifying
axis reversal. Iterates and choices of a normal rotation have multiplicity one
in this count.

## Exact count and total length

Write $`h=|C_E|`$ for the norm-one ideal class count, $`k=|I_H|`$ for
the proper class number of the auxiliary quaternion norm lattice, and
$`k_{\rm rev}`$ for the number of auxiliary classes fixed by quaternion
conjugation. The number of distinct unoriented marked geodesics is

```math
 N_{\rm geo}=\frac{hk+|C_E[2]|\,k_{\rm rev}}{2}.                      \tag{MG1}
```

Indeed the oriented labels in JP3 are exactly the pairs in
$`C_E\times I_H`$. Their primitive translation lengths are all $`L`$.
JP4 identifies precisely the pairs in the same orbit of
$`(a,i)\mapsto(a^{-1},i^\vee)`$. Counting its singleton and two-element
orbits proves MG1.

For a geometric record $`j`$ let $`w_j`$ be the order of its pointwise
axis stabilizer. Write $`\rho_j=2`$ if the setwise stabilizer contains
a reversal and $`\rho_j=1`$ otherwise. The effective one-dimensional
quotient has length $`L/\rho_j`$, an interval in the reversal case.
Its weight in normal-bundle volume is $`s_j=L/(\rho_j w_j)`$. Since
there are $`2/\rho_j`$ oriented labels per geometric record and the
weights of inverse labels agree, we obtain

```math
 \sum_j s_j=\frac{hLm_H}{2},\qquad
 m_H=\sum_{i\in I_H}\frac{1}{w_i}.                                    \tag{MG2}
```

The same argument on the principal binary slice gives $`Lm_H/2`$.
These equalities keep the component labels. A formula involving a
volume in the denominator must sum within each component first.

## From weighted mass to actual numbers

Uniformly in this family,
```math
 2\le w_i\le W_d=(1+32d^2)^{16},\qquad
 h m_H\le N_{\rm geo}\le W_d h m_H.                                   \tag{MG3}
```

In the positive real quaternion space each finite group acts faithfully
as orthogonal four-by-four matrices. Both scalar signs are proper
isometries. For any nonidentity element, a nontrivial eigenvalue is a
root of unity of some exact order $`n`$. Its minimal polynomial over
$`F`$ has degree at most four, so $`\varphi(n)\le4d`$. The prime-power
factorization gives $`\varphi(n)^2/n\ge1/2`$, since each factor
$`p^{a-2}(p-1)^2`$ is at least one except for $`p^a=2`$.
Thus $`n\le32d^2`$. The distance of this eigenvalue from one is at least
$`2\sin(\pi/n)\ge4/n`$. Every two distinct group matrices are
separated by at least $`1/(8d^2)`$ in Frobenius norm. Balls of radius
$`1/(16d^2)`$ around them have disjoint interiors and lie in the
concentric ball of radius $`2+1/(16d^2)`$ around the zero matrix in
real dimension 16. Volume comparison proves the bound on $`w_i`$.
Now $`2m_H\le k\le W_dm_H`$ and $`hk/2\le N_{\rm geo}\le hk`$.

For the even-degree finite-split source the
[proper genus mass](quaternion-auxiliary-rallis-interface.md#14-exact-mass-of-the-proper-quaternion-genus)
is $`2D^3(16\pi^4)^{-d}\zeta_F(2)^2`$. Along any bounded-Salem-measure
sequence in this class, as $`d\to\infty`$,
```math
 \left(\frac{N_{\rm geo}}{hD^3}\right)^{1/d}\longrightarrow
 \frac{1}{16\pi^4}.                                                    \tag{MG4}
```
Indeed the [sparse-prime estimate](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
gives $`\zeta_F(2)=\exp(o(d))`$, and $`W_d^{1/d}\to1`$.
In particular, if the root discriminant grows, these are many distinct
geodesics of the same bounded length in the marked family.

## Five exactly counted examples

Let $`F=\mathbb Q(\phi)`$, $`\phi=(1+\sqrt5)/2`$. For odd $`j>0`$,
let $`t_j=2+\phi^j`$ and let $`\lambda_j>1`$ solve
$`X^2-t_jX+1=0`$. At the other embedding the trace is
$`2-\phi^{-j}\in(1,2)`$. The negative discriminant there proves
irreducibility over $`F`$, and the two other roots have modulus one.
As $`t_j`$ generates $`F`$, the resulting Salem field $`E`$ has degree four.

Take the icosian maximal order $`\mathbb I`$ in the Hamilton algebra over
$`F`$. Its one-sided ideals are principal. The quaternion algebra splits at
all finite places since the ramified rational prime 2 is inert of degree
two in $`F`$, and base change multiplies the local invariant by two.
Every proper norm-lattice genus representative is locally of the form
$`a_v\mathbb I_v b_v^{-1}`$ with equal reduced norms of $`a_v,b_v`$.
This follows from the proper quaternion similitude description, with
unit multiplier one. Choose global principal generators $`a,b`$ of
the two corresponding right ideals. Then the lattice is globally
$`a\mathbb I b^{-1}`$, and $`N_B(a)/N_B(b)`$ is a totally positive
unit. Every totally positive unit of $`F`$ is a square, since
$`O_F^\times=\{\pm\phi^n\}`$. Rescaling a generator by a central unit
therefore makes the two norms equal. This proves $`k=k_{\rm rev}=1`$.
[Baake, Heuer and Moody, p. 4](https://arxiv.org/pdf/math/0702448#page=4).

There is an isomorphism $`C_E\simeq\mathrm{Cl}(E)^2`$, the subgroup
of squares in the ordinary class group. To see this, represent a
norm-one idele by its fractional ideal. Norm-one ideals have opposite
valuations at split pairs and zero valuation at nonsplit primes, so each
has the form $`J/\bar J`$ and each admits local norm-one generators.
The base class group is trivial by Minkowski's bound $`\sqrt5/2`$.
It follows that $`[\bar J]=[J]^{-1}`$ and the image is the square
subgroup. For injectivity, if the norm-one ideal is $`(x)`$, its relative
norm $`Nx`$ is a base unit positive at the compact real place. Base-unit
squares and $`-\phi^j`$ generate all such units, since $`j`$ is odd.
Both are relative norms of units, the latter by
$`N(\lambda_j-1)=2-t_j=-\phi^j`$. Dividing $`x`$ by the corresponding
unit produces a norm-one generator.

| $`j`$ | $`\mathop{\mathrm{disc}}(E)`$ | Invariant factors of $`\mathrm{Cl}(E)`$ | $`h`$ | 2-torsion count | Unoriented geodesics |
| ---: | ---: | --- | ---: | ---: | ---: |
| 13 | −52,475 | 3 | 3 | 1 | **2** |
| 21 | −2,447,975 | 15 | 15 | 1 | **8** |
| 23 | −6,408,275 | 12 | 6 | 2 | **4** |
| 33 | −788,119,975 | 192 | 96 | 2 | **49** |
| 37 | −5,401,852,475 | 56, 8 | 112 | 4 | **58** |

The [PARI/GP verifier](verify_marked_geodesic_counts.gp) certifies the
unit and class-group data with flag-free `bnfcertify` and checks that the
free-unit coordinates of $`\lambda_j`$ are coprime. In particular each of
the five lengths is exactly $`L_j=\mathop{\mathrm{arcosh}}(t_j/2)`$.
The final column follows from MG1, across the full marked quotient.
These fixed-trace-field examples have increasing lengths.
[PARI number-field documentation](https://pari.math.u-bordeaux.fr/dochtml/html/General_number_fields.html#bnfcertify).

## A sequence of actual perpendicular lengths

For the principal record of each example put $`m_0=3`$ if $`3\mid j`$
and $`m_0=5`$ otherwise. At the unique dyadic prime the residue field
of $`F`$ is $`\mathbb F_4`$, and $`t_j\bmod2=\phi^j\bmod2`$ is nonzero.
The polynomial $`X^2-t_jX+1`$ is separable modulo 2, so the resulting
étale algebra is the full reduction of $`O_E`$ there. When $`3\mid j`$
it splits with roots of exact order three. Otherwise its roots cannot
lie in $`\mathbb F_4`$, since none of its units has the required trace
$`x+x^{-1}`$. They have norm one in $`\mathbb F_{16}/\mathbb F_4`$
and exact order five. Thus $`\lambda_j^{2m_0}\equiv1\bmod 2O_E`$.
For each integer $`b\ge1`$, [the integral reflection construction ER1](explicit-returns-of-the-principal-salem-axis.md#the-integral-isometry)
gives a perpendicular from this geodesic to itself of length
$`2b m_0 L_j`$. Distinct lengths give distinct arcs even after reversal.
Hence its unweighted count through cutoff $`T`$ is at least
$`\lfloor T/(2m_0L_j)\rfloor`$. Other self-returns can occur earlier.
