# A Salem family attaining the geometric frame bound

There are bounded Salem numbers in arbitrarily large even trace degrees $`d`$ for which every nonzero realized geometric frame in the rank-six construction has dimension $`256^d\exp(o(d))`$. The exponential rate holds for every permitted dyadic scalar extension of the binary torus character in CT. A congruence subgroup distinguishes the translated vectors even after the theta lift. The [smaller dyadic frame](dyadic-conductor-and-smaller-orthogonal-frame.md) gives a family at the other extreme.

## 1. A Fourier character identifies its residue plane

Suppose $`F_v/\mathbb Q_2`$ is unramified with residue field $`k`$ of size $`q`$ and $`E_v/F_v`$ is unramified quadratic or split. The quaternion algebra at $`v`$ is split. In the rank-six integral lattice $`M=O_E\perp M_2(O_F)`$ the two summands have nonsingular polar forms modulo two. Denote the binary residue plane by $`P_0`$. The finite seed is the binary unit cutoff times $`(c,\cdot)_E`$, tensored with the indicator of $`2M_2(O_F)`$, for a unit anti-invariant $`c`$. It factors through $`M/4M`$. [Local source CT3–CT8](odd-twisted-km-period.md).

Consider any integral isometry translate taking $`P_0`$ to a residue plane $`P`$. Over a residue point $`x_0\in M/2M`$, Fourier-transform the finite function in the variable $`y\in M/2M`$ of the fiber $`\widetilde x_0+2y`$. Different choices of $`\widetilde x_0`$ preserve the frequency support. Any nonzero fiber has $`x_0\in P`$ with unit binary coordinate before translation. On this fiber the unit cutoff is constant. Multiplicativity and triviality on $`1+4O_E`$ give a single additive character in $`y`$, times a constant. That character is trivial on the translated auxiliary directions $`P^\perp`$. Represent it as $`(-1)^{\mathop{\rm Tr}_{k/\mathbb F_2}\overline B(z,y)}`$ for the nonsingular polar pairing $`\overline B`$. Nondegeneracy of the field trace then gives $`z\in P`$.

For $`y=t x_0`$, the lifting operation is scalar multiplication by $`1+2\widetilde t`$ modulo four. The scalar character on $`F_v^\times`$ is
```math
 (c,a)_E=(N_{E/F}c,a)_F=(-1,a)_F(c^2,a)_F.
```
The last factor is the unramified quadratic character or the trivial character, hence trivial on units. The character $`(-1,\cdot)_F`$ has conductor exponent two. Indeed $`i-1`$ has Eisenstein polynomial $`X^2+2X+2`$ over this unramified field, generates the integral ring in its totally ramified quadratic extension, and its integral basis discriminant is $`-4`$. By the conductor-discriminant formula the scalar character is nontrivial on $`1+2O_F`$ and trivial on $`1+4O_F`$. Consequently $`\overline B(z,x_0)\ne0`$. The residual polar form is alternating, so $`z`$ and $`x_0`$ are linearly independent over $`k`$. Each nonzero transformed pair recovers the entire plane,
```math
 P=\mathop{\rm span}_k\{x_0,z\}.                                     \tag{FP1}
```
Thus translates belonging to different planes have disjoint support in this fiberwise Fourier transform. Parseval makes them pairwise orthogonal in the original finite space as well.

## 2. The exact number of planes

Use $`\varepsilon=+1`$ when $`E_v`$ is split and $`\varepsilon=-1`$ when it is the unramified field. The ambient reduction is a binary plane of type $`\varepsilon`$ orthogonal to two hyperbolic planes. The orthogonal group acts transitively on the nondegenerate planes of that binary type by extension of isometries. Their orthogonal complements are split of dimension four. The actual stabilizer is the product of the orthogonal groups of the two nondegenerate summands. Hence the number of planes is
```math
 N_\varepsilon(q)=\frac{|O_6^\varepsilon(q)|}
 {|O_2^\varepsilon(q)|\,|O_4^+(q)|}
 =\frac{q^4}{2}(q^2+\varepsilon q+1)(q^2+1)
 \ge\frac38q^8.                                                      \tag{FP2}
```
The orders used here are $`2q^6(q^3-\varepsilon)(q^2-1)(q^4-1)`$, $`2(q-\varepsilon)`$ and $`2q^2(q^2-1)^2`$, obtained by counting hyperbolic pairs. At $`q=2`$ this gives 280 split planes and 120 nonsplit planes. [Quadratic-space count QO4–QO5](quaternion-auxiliary-orbit-rank.md).

Every residual isometry lifts. Given an isometry to precision $`2^j`$, the next correction has linearized quadratic polynomial $`X\mapsto \overline B(gx,Xx)`$. The six diagonal coefficients and fifteen mixed coefficients can be prescribed independently, since the polar matrix and $`g`$ are invertible. Successive corrections converge to an integral isometry. The proper integral group has the same orbit of planes. For a lift of determinant minus one, compose on the right with conjugation on the initial binary plane, extended by the identity on the auxiliary directions. This stabilizes the initial plane and corrects the determinant.

Selecting one translate per plane now gives a lower bound $`N_\varepsilon(q)`$ on the actual local linear span. No faithfulness of a theta map on those directions is used.

## 3. A Coxeter family with every dyadic place unramified

Take $`n=60j+16`$, $`j\ge0`$, and put
```math
 C_n(x)=\frac{x^{n-2}Q(x)+R(x)}{x-1},\qquad
 Q=x^3-x-1,\qquad R=x^3+x^2-1 .
```
Gross, Hironaka and McMullen identify this as the Coxeter polynomial of their $`E_n`$ graph. By their Corollary 1.4 it is irreducible Salem for this congruence class. Its trace degree $`d=n/2`$ is even. Their underlying integral quadratic form has signature $`(n-1,1)`$. [Gross–Hironaka–McMullen, pp. 2–3](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf).

Reduce the numerator $`A=x^{n-2}Q+R`$ modulo two. A repeated root would be a zero of $`Q'A+QA'=Q'R+QR'=(x^2+x+1)^2`$, using that $`n`$ is even. At a primitive cube root $`\zeta`$ in characteristic two,
```math
 A(\zeta)=\zeta^{n-1}+\zeta^2\ne0
```
since $`3\nmid n`$. Thus $`A`$ and its divisor $`C_n`$ are squarefree modulo two. The discriminant of the order generated by a root of $`C_n`$ is odd. The entire Salem field, and consequently its trace field, is unramified above two. All trace-field dyadic places therefore have $`e_v=1`$ and satisfy the local hypotheses of FP1–FP2. In the notation of DF2 this is the case $`S=d`$.

Write $`\lambda_n`$ for the Salem root. Let $`\theta>1`$ solve $`\theta^3-\theta-1=0`$, the plastic constant. The numerator is positive at $`\theta`$ and throughout $`x\ge\theta`$. For each fixed $`1<x<\theta`$ it is negative for all sufficiently large $`n`$. Hence $`1<\lambda_n<\theta`$ and $`\lambda_n\to\theta`$. In the real hyperbolic space of the Coxeter form the element translates its axis by $`\log\lambda_n`$, which tends to the positive number $`\log\theta`$.

The finite Schwartz orbit of a restricted tensor product spans the tensor product of the local spans, since the compact group elements at finite places may be varied independently. At good places these spans are lines. Multiply FP2 over the dyadic places using $`\sum f_v=d`$ and $`b_2=o(d)`$ from LF6. For the finite orthogonal span this gives
```math
 (3/8)^{b_2}256^d
 \le\dim\mathop{\rm span}(K_f\Psi)
 \le256^d\exp(o(d)).                                                  \tag{FP3}
```
The upper inequality is the previously checked finite-span bound. Both displayed Salem families have measures bounded away from one. [Upper bound QO12](quaternion-auxiliary-orbit-rank.md). [Residue counts LF6](relative-lvalue-damping.md).

## 4. Distinct characters survive the geometric quotient

Write $`K(2)`$ and $`K(4)`$ for the integral congruence subgroups in the local special orthogonal group. Modulo four an element of $`K(2)`$ acts as $`1+2X`$, where $`X`$ is an endomorphism of the residue space $`V=M/2M`$. The quadratic equation to this precision is $`\overline B(u,Xu)=0`$ for every $`u`$. Thus $`\beta_X(u,v)=\overline B(u,Xv)`$ is alternating, and every alternating form occurs. Indeed its matrix determines $`X`$ because $`\overline B`$ is nonsingular, and the mod-four isometry lifts by the corrections of Section 2. Such a lift is proper. In a symplectic basis the trace of $`X`$ is a sum of pairs of equal off-diagonal entries of the alternating matrix of $`\beta_X`$, hence is zero. The determinant of the lift is therefore congruent to one modulo four, distinguishing it from minus one. The resulting map identifies $`K(2)/K(4)`$ with the additive group of alternating forms on $`V`$.

In every nonzero fiber of a translated seed the character on $`y=t x_0`$ from Section 1 is the same nontrivial character of $`k`$. Hence there is a fixed $`b\in k^\times`$ such that $`\overline B(z,x_0)=b`$, by nondegeneracy of the field trace. It follows that $`z\wedge x_0`$ is the unique element $`\alpha_P\in\bigwedge^2 P`$ pairing to $`b`$ with the ambient polar form. Acting on that fiber by $`1+2X`$ changes $`y`$ by $`Xx_0`$, including for the inverse action in characteristic two. The entire translated seed at $`P`$ consequently transforms by the single character
```math
 \chi_P(1+2X)
 =(-1)^{\mathop{\rm Tr}_{k/\mathbb F_2}\beta_X(\alpha_P)}.            \tag{FP4}
```
Different planes have different nonzero decomposable bivectors $`\alpha_P`$. Alternating forms pair perfectly with $`\bigwedge^2 V`$, and multiplying a separating form by any element of $`k`$ is allowed. The trace pairing therefore distinguishes their characters in FP4.

For a fixed cyclic modular input $`h`$, the map from the finite Schwartz orbit span to the realized form sends $`\Psi`$ to $`\Omega_6(h)`$ and is equivariant for $`K_M=\mathop{\rm Stab}_{SO}(\widehat M)`$. In the actual construction its first map sends $`v`$ to $`\sum_i\overline{h_i}\otimes P_i v`$ with $`P_i`$ modular operators commuting with $`K_M`$. The theta map that follows is also equivariant. [Actual quotient QL4–QL5](quaternary-cyclic-orbit-collar.md#2-a-single-schwartz-quotient-bounds-the-realized-orbit-rank). [Rank-six realization and frame](quaternion-auxiliary-rallis-interface.md#12-the-same-compact-frame-and-the-mass-weighted-tube-bound).

If $`\Omega_6(h)\ne0`$, the image of each chosen translate is a translate of this same nonzero vector. The product of the local $`K_v(2)`$ acts on these images through pairwise distinct tuples of characters. They are linearly independent, even if other directions are killed by realization. Every period-two input gives a nonzero form. Thus on this Coxeter family the actual dimension charged in the tube estimate satisfies, uniformly over all its nonzero cyclic inputs,
```math
 (3/8)^{b_2}256^d\le r(h)\le\dim\mathop{\rm span}(K_M\Psi)
 \le256^d\exp(o(d)),\qquad r(h)^{1/d}\longrightarrow256.             \tag{FP5}
```
This proves that a uniform saving in the exponential frame dimension for this source fails on actual bounded Salem fields. The bound concerns dimension. The scalar Rallis operator entering the energy estimate on this family has norm at most $`4^{-d}\exp(o(d))`$. [Compact averaging and scalar compression](dyadic-compact-type-rallis-gain.md).

The complete FP1–FP5 written proof was independently reviewed at SHA-256 4aad9d94038a848256dac3368e47f71dee56d3b8765a8518e7f04d81f543baa8. Review covered the local conductor, the congruence lifting and character separation, the actual special-orthogonal realization map, and the use of the Coxeter polynomial and Corollary 1.4 of Gross–Hironaka–McMullen. The finite group counts and squarefree reductions were also checked by exact arithmetic.
