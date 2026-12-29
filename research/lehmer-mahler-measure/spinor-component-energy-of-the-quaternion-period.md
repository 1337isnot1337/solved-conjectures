# Equal period covariance on every spinor component of the Salem packet

Work in the principal unit-marked Salem construction over a totally real field $`F`$ of even degree, with the definite quaternion algebra $`B`$ split at every finite place. Let $`I`$ be the set of proper quaternion records with its probability $`\pi_i`$ proportional to reciprocal stabilizer order. Each record $`i`$ has a spinor component $`c(i)\in C`$. Every component has probability $`1/|C|`$. Let $`D_s`$ be multiplication by the indicator of $`c(i)=s`$. For the actual scalar period synthesis $`\mathcal T`$ and its quaternion-centered version $`\mathcal T_{\rm c}`$, extended by zero on quaternion constants, one has the following identity of positive operators for every $`s\in C`$:
```math
 |C|\, A(I\otimes D_s)A^*=AA^*,
 \qquad A\in\{\mathcal T,\mathcal T_{\rm c}\}.                          \tag{SCV1}
```
In particular, the restriction of a period adjoint to **any single component**, with conditional probability there, retains its full norm. This applies before spherical smoothing and with constants independent of the field and the number of records. The weights in this identity are the proper-genus probabilities. A collar weight varying between records in the same component requires further information. [Physical synthesis AC6](all-binary-genus-covariance.md#4-the-full-tensor-domain-and-its-centered-part). [The marked spinor component group](spinor-components-of-unit-marked-salem-lattices.md).

## The Salem sign excludes the quadratic stabilizer fields

Put $`\delta=(\lambda-\lambda^{-1})^2`$ and let $`\mathfrak r`$ be the product of finite primes at which $`\delta`$ has odd valuation. The group $`C`$ is the narrow class group modulo squares and the classes of primes dividing $`\mathfrak r`$. For any nontrivial character $`\chi`$ of $`C`$ let $`K_\chi/F`$ be its quadratic class field. It is unramified at all finite primes and splits at the primes dividing $`\mathfrak r`$. Its real place over the primary Salem embedding is also split. Indeed $`(-\delta)`$ is a square ideal times a product of primes dividing $`\mathfrak r`$, so its ideal character is one. At infinity $`-\delta`$ is negative at exactly the primary embedding. The global Artin relation for this principal element therefore forces the real local character at that place to be trivial. [Milne, *Class Field Theory*, Chapters V–VI](https://www.jmilne.org/math/CourseNotes/CFT.pdf).

Let $`H=\mathrm{SO}(N_B)`$ and consider its action on two rational quaternions $`x,y`$. If they are independent, $`x`$ is invertible and $`z=x^{-1}y`$ is nonscalar. The quadratic subfield $`K=F(z)`$ is imaginary at every real place. Indeed the reduced characteristic polynomial of a nonscalar Hamilton quaternion has strictly negative discriminant, and its nonzero discriminant stays nonzero under each embedding. Thus $`K\ne K_\chi`$. By Chebotarev applied to their biquadratic compositum, there is a finite prime $`v`$ split in $`K`$ and inert in $`K_\chi`$. Choose it away from any prescribed finite set.

At this place diagonalize $`K_v`$ in $`B_v=M_2(F_v)`$. Inner conjugation by the split torus fixes $`1,z`$. Conjugation by $`\mathrm{diag}(t,1)`$ acts by $`t,t^{-1}`$ on the two off-diagonal coordinates in the determinant form, a hyperbolic pair, and has spinor class $`t`$ modulo squares. Transport by left multiplication by $`x`$ gives an element of the stabilizer of $`x,y`$ of the same spinor class. Transport by a similitude or change of basis preserves the spinor norm of a proper isometry, since the scale occurs an even number of times in the reflection formula. Take $`t`$ to be a uniformizer. The resulting local stabilizer element, extended by the identity elsewhere, has component character $`-1`$. When the pair has rank one the same argument uses the whole conjugation group fixing its nonzero generator after transport. The zero pair has stabilizer $`H`$.

## Two independent modular arguments

For two compact-level invariant quaternion Schwartz tests $`\varphi,\psi`$, let $`\Theta_i(\varphi)`$ and $`\Theta_i(\psi)`$ denote their theta sums on the proper record $`i`$. At the compact real places use rotation-invariant tests, including at the primary embedding where the quaternion space itself is definite. The common scalar modular test of AC6 and each of its modular translates satisfies these conditions because the Weil action commutes with $`H`$. For a vector-valued test one can first average over the quaternion compact level. Then at any two modular arguments,
```math
 \mathbb E_\pi[\Theta_i(\varphi)\overline{\Theta_i(\psi)}\mid c(i)=s]
 =\mathbb E_\pi[\Theta_i(\varphi)\overline{\Theta_i(\psi)}].            \tag{SCV2}
```
Indeed the Fourier coefficient at $`\chi\ne1`$ of the left-hand function of $`s`$ is the average of the product against $`\chi`$ on the adelic orthogonal quotient. Expand it over pairs of rational vectors. For each rational orbit unfold along its stabilizer. The product of the tests is constant in the inner stabilizer variable. That quotient has finite invariant volume by definiteness, and its integral of $`\chi`$ vanishes by right translation by the element just constructed. Compactness of the ambient adelic quotient and Schwartz decay justify summing the absolute values before unfolding. All nontrivial Fourier coefficients vanish, giving SCV2. The same single-vector argument gives the corresponding first-moment equality. At the original cusp the codimension-three first-moment statement is the classical spinor-genus representation identity. [Schulze-Pillot, *Representation of Quadratic Forms*, slides 15–16](https://www.math.uni-sb.de/ag/schulze/Talks/schulzepillot_beijing_2012_handout.pdf#page=8).

On each binary label $`a`$ the vector of adjoint values $`p_i=(\mathcal T^*g)_{ai}`$ belongs to the linear span of the quaternion evaluation vectors or their conjugates, according to the convention for the scalar product. Indeed there are finitely many records. A relation on all their evaluation vectors is an identity of scalar sections. Multiplication by the common binary section $`\widetilde H_a`$ and pairing with $`g`$ preserve that identity. Centering subtracts a constant in $`i`$. SCV2, its polarized form and the first-moment identity consequently apply to these adjoints, including centering. Averaging in $`a`$ proves SCV1. Restriction of the adjoint to any component is thus an isometry on its image in the conditional probability norm. If $`h`$ is the number of binary labels and $`n_s`$ the number of records in component $`s`$, then
```math
  \mathop{\rm rank}\mathcal T\le h\min_s n_s,\qquad
  \mathop{\rm rank}\mathcal T_{\rm c}\le h\min_s(n_s-1).
```
For the second inequality the first-moment identity gives conditional mean zero in every binary slice of a centered adjoint. Controlling the remaining singular values inside one component would still be needed for a degree-uniform bound on their size.

## A bound on each quaternion spinor label before joining components

The argument also controls labels finer than those of the marked hyperbolic orbifolds. Each proper quaternion record has a label $`b(i)`$ in $`C_0=\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2`$ given by the ideal of its finite spinor norm. Rational spinor norms at the definite real places are positive. On the integral stabilizer of the two hyperbolic planes at a finite place the spinor norm has even valuation, including at dyadic places. Indeed the integral hyperbolic-pair reduction for UCQ1 applies verbatim with zero residual space once the last pair is removed. Every unit class occurs by the two unit reflections in that proof. Finite elements with arbitrary uniformizer spinor class are given by the diagonal quaternion conjugations above. Right translation therefore pushes invariant probability to uniform probability on $`C_0`$. Only this label and its measure are needed. [Local integral reduction](spinor-components-of-unit-marked-salem-lattices.md#the-spinor-norm-of-the-local-marked-stabilizer).

Write $`\tau=[(-\delta)]\in C_0`$. Let $`E(b)`$ be the conditional second moment of any of the preceding period vectors on the label $`b`$, or a polarized two-test average, and $`E_*`$ the global moment. Any nontrivial character with nonzero Fourier coefficient must give a totally imaginary quadratic field, by the pair-orbit argument. Every such character evaluates to $`-1`$ on $`\tau`$, by the primary sign of $`-\delta`$ and the principal idele relation. Therefore
```math
                 E(b)+E(b\tau)=2E_* .                                   \tag{SCV4}
```
For positive energies an individual spinor label carries at most $`2/|C_0|`$ of the total energy. Every class of $`C_0/\langle\tau\rangle`$ has exactly the global conditional covariance. This refines SCV1 because $`\tau=\prod_{\mathfrak p\mid\mathfrak r}[\mathfrak p]`$, while passage to the marked hyperbolic components kills each of those classes separately. For any principal ideal $`(t)`$, all the surviving nontrivial characters evaluate to $`\mathop{\rm sign} N_{F/\mathbb Q}(t)`$. Translation by its class thus multiplies $`E(b)-E_*`$ by that sign. In particular a unit of norm $`-1`$ to the rationals forces exact covariance equality on every single $`C_0`$ label.

## Finite-radius counts on each component

Let $`N_i(R)`$ be the total number of distinct positive-distance feet in the common-unit-tangent count at target $`i`$. For each admissible $`k`$, the integral parametrization counts precisely
```math
 n_i(k)=\#\{z\in\mathfrak a M_i:N_B(z)=\delta k(k+1)\},
 \qquad \mathfrak a=(\lambda-\lambda^{-1})O_E\cap F .
```
These norm counts have the same one- and two-vector orbit expansions. Restrict respectively to the rational orbits of the prescribed norm or pair of norms and use the indicator of the common finite lattice $`\mathfrak a\widehat M`$. Compactness and definiteness make the counts finite. Thus both moments agree componentwise, including mixed moments for different norms. Summing the finite sets of parameters up to two arbitrary cutoffs gives
```math
 \begin{aligned}
 \mathbb E_\pi[N_i(R)\mid s]&=\mathbb E_\pi N_i(R),
 \\ \mathop{\rm Cov}_\pi(N_i(R),N_i(S)\mid s)&=
                  \mathop{\rm Cov}_\pi(N_i(R),N_i(S)).
 \end{aligned}                                                         \tag{SCV3}
```
For every admissible $`k`$ the exact global mean of $`n_i(k)`$ is strictly positive by the Brandt formula. Hence **every component realizes every admissible height** at some target. Its shortest perpendicular in this marked family has exactly the same height in every component, and is the minimum of $`1+2k_0`$ under the integral congruence and real inequalities of UT2. When the global mean $`\mu_R`$ is positive, Cauchy–Schwarz gives incidence probability at least $`\mu_R^2/\mathbb E_\pi[N_i(R)^2]`$ in each component separately. All statements here sum over the possible incoming records. A return may join two lifts of one geodesic or lifts of two different marked records. [Integral shell conditions UT2 and the Brandt mean](saturated-unit-orthogonal-perpendiculars.md).

## A packet with two distinct marked components

Take $`F=\mathbb Q(\sqrt{15})`$ and Salem trace $`T=6+2\sqrt{15}`$. Its other conjugate belongs to $`(-2,2)`$, and the Salem polynomial is $`X^4-12X^3-22X^2-12X+1`$. Here $`\delta=4(23+6\sqrt{15})`$ and $`\mathfrak r=(23+6\sqrt{15})`$ is a prime of norm eleven.

The narrow ideal class group has type $`(2,2)`$. Indeed the Minkowski bound $`\sqrt{15}`$ leaves ideals of norm two or three besides the identity. Their ramified prime ideals have the same wide class by $`N(3+\sqrt{15})=-6`$. Neither norm $`2`$ nor $`-2`$ is possible for a generator, by reduction modulo three and five respectively. The wide class number is two. There is no negative-norm unit by reduction modulo three, so the narrow group has order four. The ramified prime above two lifts the nontrivial wide class with order two, since its square has the positive generator two. The sign kernel also has order two. The generator of $`\mathfrak r`$ has negative norm, so its narrow class is the nontrivial sign-kernel element. Hence the marked group $`C`$ has order two.

For $`k=A+B\sqrt{15}`$ the compact condition forces $`A=\lfloor B\sqrt{15}\rfloor`$ with $`B>0`$ for positive primary $`k`$. Reduction modulo $`\mathfrak r`$ sends $`\sqrt{15}`$ to $`-2`$. The first six residues of $`k`$ are $`1,3,5,7,9,0`$, so the first admissible height is $`47+12\sqrt{15}`$. Its effective ideal $`(k(k+1))/\mathfrak r=(24+6\sqrt{15})`$ is the product of the squares of the primes above two and three, with divisor sum $`(1+2+4)(1+3+9)=91`$. The quadratic Bernoulli formula gives $`\zeta_F(-1)=2`$, using $`\sum_{j=1}^{60}j^2\bigl(\frac{60}{j}\bigr)=2880`$. Thus the mass $`M=|\zeta_F(-1)|/4=1/2`$ and the first shell has weighted mean **182 distinct feet on each of the two components**. [Mass normalization](ordinary-counts-and-stabilizers-of-quaternion-records.md#counts-on-a-component-and-the-records-representing-one). [Exact PARI/GP verification](verify_unit_marked_shells.gp).
