# The first physical frequency on the binary two-torsion

Use the even trace degree, finite-split quaternion genus mean $`\mathcal T_{\rm m}\xi=(\mathcal B\xi)\Theta_{\rm gen}`$ on the original coefficient space $`X=\ell^2(C_E,1/h)`$. Write $`E/F`$ for the Salem quadratic extension, $`h=|C_E|`$, $`d=[F:\mathbb Q]`$, $`D=|D_F|`$, and $`L=\log\beta`$ for the primitive positive relative-unit period. Let $`s_f`$ count the ramified finite primes of $`E/F`$. Take one finite diagonal cusp chart above each ordinary ideal class of $`F`$ at the adapted scalar level. On these charts the smallest possible physical frequency is $`1/D`$. Keep every nonzero row at that frequency, with its embedded region of normalized height above one.

The Gram of these rows on $`X`$, multiplied by the original normalization $`hL`$, is exactly
```math
              G_1=k\Lambda_0 P_H,\qquad
 \Lambda_0=\frac{2\kappa'\pi^d}{L D^2\zeta_F(2)}J_d(D^{-1/d}).
                                                                  \tag{FSH1}
```
Here $`H`$ is a subgroup of the binary torus two-torsion $`C_E[2]`$, $`P_H`$ is the coordinate projection onto its labels, $`k\in\{1,2\}`$, and $`J_d`$ is the positive gamma integral in EC3. With $`\mathrm{Cl}(F)`$ the ordinary class group,
```math
 [C_E[2]:H]\le 2^{s_f},\qquad
 k|H|\ge 2^{-s_f}|\mathrm{Cl}(F)[2]|,\qquad
 hL\,\mathcal T_{\rm m}^*\mathcal T_{\rm m}\succeq G_1 .
                                                                  \tag{FSH2}
```
In particular $`\mathop{\mathrm{tr}}G_1=k|H|\Lambda_0`$ while $`\|G_1\|\le2\Lambda_0`$, independently of the number of cusp classes. At bounded Salem measure $`s_f=o(d)`$. Thus this one frequency recovers the binary two-torsion up to a subexponential index. The frequency $`1/D`$ is inside the critical cutoff $`D^{-1/2}`$.

## Which rows occur

Parametrize the retained rows by the finite multiplicative group
```math
 \mathcal S=
 \{\eta\in F^{\times,+}:\ \eta\in N_{E/F}(E^\times),\quad
             v_{\mathfrak p}(\eta)\equiv0\pmod2\ \text{at every finite prime}\}
/F^{\times2}.                                                     \tag{FSH3}
```
For a representative $`\eta`$ there is a unique fractional ideal $`\mathfrak t`$ with $`\mathfrak t^2(\eta)=O_F`$. Scaling $`\mathfrak t`$ by $`b\in F^\times`$ scales $`\eta`$ by $`b^{-2}`$. Hence, after fixing one $`\mathfrak t`$ for each ordinary class, the representatives of FSH3 give exactly the allowed norm generators modulo $`O_F^{\times2}`$ at these ideals.

Write $`t`$ for a finite idèle generating $`\mathfrak t`$ and $`A=N\mathfrak t`$. Use the chart at $`m(t)=\mathop{\mathrm{diag}}(t,t^{-1})`$ in the relative coordinates of MR1. Its translations are $`\mathfrak D^{-1}\mathfrak t^2`$, its full diagonal stabilizer is $`O_F^\times`$, and its physical frequency at index $`\eta`$ is $`A^2|N_{F/\mathbb Q}\eta|/D`$. These are actual charts on the specified level by strong approximation. Their images at the maximal adapted level are distinct cusps for distinct ideal classes: if $`m(t')^{-1}\gamma m(t)`$ lies in the maximal compact for an upper triangular rational $`\gamma`$ with diagonal $`b,b^{-1}`$, its diagonal entries are finite units, forcing $`\mathfrak t'=b\mathfrak t`$. The normalized height regions above one for distinct such cusps are disjoint by the two-column determinant inequality. [Diagonal patch MR1](physical-split-prime-rows-on-the-genus-mean.md#where-a-finite-diagonal-probe-sits-in-the-original-quotient). [Distinct cusp regions AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md#ideal-classes-widths-and-normalized-height).

The binary positive frequencies belong to $`\mathfrak t^{-2}`$ and the nonconstant quaternion frequencies to $`4\mathfrak t^{-2}`$ in the same positive cone. The geometric mean on this cone is superadditive. If both factors have nonconstant frequency, then for their sum $`\eta`$ one has $`(A^2N_{F/\mathbb Q}\eta)^{1/d}\ge1+4`$. At $`A^2N_{F/\mathbb Q}\eta=1`$ only the quaternion constant contributes. A binary norm at this value necessarily satisfies $`(\eta)\mathfrak t^2=O_F`$. Conversely, fix any such totally positive $`\eta=N_{E/F}x`$.

Identify $`C_E`$ with fractional $`E`$-ideals of relative ideal norm $`O_F`$ modulo principal ideals $`(q)`$ with $`N_{E/F}q=1`$. At split places opposite valuations give a norm-one idèle locally; at nonsplit places the valuation must be zero. The kernel of the map from finite norm-one idèles to these ideals is the maximal compact torus. Hence
```math
           \eta\longmapsto a_\eta=[\mathfrak t O_E(x)]\in C_E      \tag{FSH4}
```
is well defined: changing $`x`$ by a rational norm-one element preserves its class, and the rescaling by $`b`$ above leaves its ideal unchanged after $`x`$ is replaced by $`b^{-1}x`$. It is a homomorphism on $`\mathcal S`$, which has exponent two. Set $`H`$ equal to its image.

In the binary orbital integral the support requires $`t x/a`$ integral locally for the norm-one finite integration variable $`a`$. Its norm $`t^2\eta`$ is everywhere a finite unit, so integrality forces $`t x/a`$ to be a unit in every factor. Exactly one coset of the compact torus has this property, by the preceding ideal description, and its class is $`a_\eta`$. The actual finite vector has modulus one on these units and its torus equivariance makes the phased integrand constant on that coset. Its measure is one. The real positive-norm orbit supplies the factor two; the finite binary diagonal multiplier has modulus $`A^{-1}`$. With the quaternion constant of modulus $`A^{-2}`$, the actual product row has modulus
```math
                    \frac{2}{hL A^3}|\xi(a_\eta)|.                    \tag{FSH5}
```
This computation includes ramified and dyadic places. [Original binary synthesis AC1](all-binary-genus-covariance.md#1-the-binary-hilbert-space-and-its-actual-phases). [Finite cutoff CT7–CT8](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector). [Orbital integral HF6–HF8](hilbert-odd-torus-coefficients.md#2-the-hilbert-kernel-and-its-orbital-integrals).

## The kernel and the missing binary two-torsion

If $`\eta`$ maps to the identity in FSH4, write $`\mathfrak t O_E(x)=(q)`$ with $`Nq=1`$ and put $`z=x/q`$. Then $`(z)=\mathfrak t^{-1} O_E`$, $`Nz=\eta`$, and $`z/\bar z`$ is a norm-one unit, positive at the primary real place. It belongs to $`\beta^{\mathbb Z}`$. Changing the norm-one generator $`q`$ changes $`z/\bar z`$ by a square in the norm-one units $`U^1=\{\pm\beta^n\}`$. Changing $`x`$ by a rational norm-one factor can be absorbed into $`q`$; changing the ideal representative only multiplies $`z`$ by a base scalar. Thus $`\eta\mapsto z/\bar z`$ defines a homomorphism of the kernel into $`\beta^{\mathbb Z}/\beta^{2\mathbb Z}`$. If $`z/\bar z=u^2`$ for $`u\in U^1`$, then $`z/u\in F^\times`$ and $`\eta`$ is a base square. This proves injectivity and $`k=|\ker(\mathcal S\to H)|\le2`$. [Relative unit convention HF2](hilbert-odd-torus-coefficients.md#1-haar-measure-and-the-finite-character).

For an arbitrary $`a\in C_E[2]`$ let $`I`$ be its norm-one ideal and write $`I^2=(q)`$ with $`Nq=1`$. Choose the sign of $`q`$ positive at the primary split place. Take $`x=1+q`$; then $`x/\bar x=q`$ and $`Nx`$ is totally positive. Since $`I\bar I=O_E`$, the ideal $`J=I/(x)`$ is fixed by conjugation. An invariant fractional ideal descends from $`F`$ precisely when its valuations at the $`s_f`$ ramified primes are all even. Indeed at a split prime its valuations agree, and at an unramified field prime the ramification index is one.

Let $`p(J)`$ be this vector of parities. For each positive norm-one unit $`u`$ the ideal $`(1+u)`$ is invariant. The map $`u\mapsto p((1+u))`$ is a homomorphism: $`(1+u)(1+v)/(1+uv)`$ is fixed by conjugation and every base element has even valuation at a ramified prime. Changing the chosen positive $`q`$ by $`u`$ changes $`p(J)`$ by this vector. Changing $`I`$ by $`(w)`$ with $`Nw=1`$ allows $`q`$ to change to $`qw^2`$ and $`x`$ to $`xw`$; the latter differs from $`1+qw^2`$ by a base scalar. Therefore $`a\mapsto p(J)`$ in the parity space modulo the positive-unit image is a well-defined homomorphism. Multiplication uses the same base-scalar identity for the two choices of $`x`$. Its kernel is $`H`$. Indeed when the parity vanishes in the quotient, change $`q`$ by a positive unit so that $`J=\mathfrak t O_E`$. Then $`\eta=Nx`$ satisfies $`\mathfrak t^2(\eta)=O_F`$ and FSH4 gives $`a`$. Conversely for $`I=\mathfrak t O_E(x)`$ with $`Nx\gg0`$ take $`q=x/\bar x`$; then $`I^2=(q)`$ and all the parities vanish. This proves the first inequality of FSH2.

To compare with base-field two-torsion, first omit positivity and the norm condition in FSH3. Sending a squareclass to the class of the square root of its principal ideal surjects onto $`\mathrm{Cl}(F)[2]`$ and has kernel $`O_F^\times/O_F^{\times2}`$, of order $`2^d`$. Requiring total positivity costs index at most $`2^d`$. For the remaining classes the local norm condition holds automatically at the real places and at every unramified finite place, because the inert valuations are even and the unit norm map there is surjective. Each ramified place costs index at most two. The cyclic Hasse norm theorem makes these conditions sufficient. This gives $`|\mathcal S|\ge 2^{-s_f}|\mathrm{Cl}(F)[2]|`$. Finally, the norm of the relative discriminant is at most $`4^dB^2`$ at Salem ceiling $`B`$. For fixed $`M>1`$ there are $`o_B(d)`$ prime ideals of norm at most $`M`$ by LF6. Primes of greater norm dividing that discriminant number at most $`\log(4^dB^2)/\log M`$. Taking the degree limit and then $`M\to\infty`$ proves $`s_f=o_B(d)`$. [Milne, *Class Field Theory*, III.1–2 and VIII.3.1](https://www.jmilne.org/math/CourseNotes/CFT.pdf). [Prime sparsity LF6 and relative discriminant LF11](relative-lvalue-damping.md).

## The contribution in the original probability norm

Use horizontal Parseval on the disjoint region $`Y=\prod_j y_j>A^2/D`$ of the chart at $`m(t)`$, and unfold each orbit of positive generators modulo unit squares. The horizontal volume is $`A^2/\sqrt D`$ and the finite measure factor is $`\kappa'/(2V_{\rm src})`$, where $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$. The archimedean integral of the retained orbit is $`A^4J_d(D^{-1/d})`$: under the substitution $`v_j=\eta_j y_j`$ the measure is $`\prod_j y_j\,dy_j=(N\eta)^{-2}\prod_j v_j\,dv_j=A^4\prod_j v_j\,dv_j`$ and the region changes from $`Y>A^2/D`$ to $`\prod_j v_j>1/D`$. Together with the squared coefficient in FSH5, these factors cancel all six powers of $`A`$. In the scaled Gram, each retained row therefore contributes precisely $`\Lambda_0`$ times the projection onto its label in the probability coefficient norm, in which $`\|\xi\|^2=h^{-1}\sum_a|\xi(a)|^2`$. The probability normalization, orbit unfolding and $`J_d`$ are given in [EC3](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level).

Distinct unit-square orbits at the same cusp contribute additively by Parseval. Distinct ordinary classes have disjoint normalized regions as above, even after lifting to the chosen scalar sheets. Every nonzero retained orbit arises from FSH3, and every label in its image has exactly $`k`$ preimages. This proves FSH1 and the operator inequality in FSH2. It supplies $`|H|`$ squared singular values at least $`k\Lambda_0/(hL)`$ for the actual genus-mean synthesis. Other sheets and higher frequencies can increase its mass. Establishing what fraction of the full covariance they carry, or a uniform Salem gap, requires further estimates.
