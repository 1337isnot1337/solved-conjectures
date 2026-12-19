# The binary compact Gram controls the split quaternion Rallis operator

In the rank-six Salem construction with quaternion algebra split at every finite place, the finite Rallis operator is comparable **in both directions** to a product of compact Gram operators. The comparison costs only $`\exp(o_B(d))`$ at bounded Salem measure $`B`$ and trace degree $`d`$. At every dyadic place a single unipotent subgroup also gives a global norm saving of $`4^{-d}`$. At relatively unramified dyadic places of even absolute ramification, the compact Gram for the DF vector has just one possible positive eigenvalue. These statements are about the operators in the actual scalar period metric. [Rank-six source and physical normalization](quaternion-auxiliary-rallis-interface.md). [Character retuning](dyadic-conductor-and-smaller-orthogonal-frame.md).

## 1. A two-sided comparison at a split place

Transport the additive character to one of conductor $`O`$ as in QB. At dyadic places make the unitary dilation of QB10. Write the resulting unit seed as $`b\otimes u`$, where $`b`$ is the binary seed and $`u=1_{M_2(O)}`$ has norm one in the split quaternion norm space. At odd places the auxiliary cutoff is already $`O_B`$. Write $`K=SL_2(O)`$, with mass one, and let $`q`$ be the residue size. On the actual conjugate tempered scalar block $`\bar\pi`$ set
```math
 \Sigma=\bar\pi\otimes\omega_E,\qquad J_bx=x\otimes b,\qquad
 G_b=J_b^*P_K^{\Sigma}J_b .
```
All operators below are transported back to the same scalar block when used globally. If $`A`$ denotes the raw finite rank-six scalar integral, then
```math
 (1-q^{-1})G_b\preceq A\preceq
 \frac{(1+q^{-1})^2}{1-q^{-1}}G_b .                                \tag{SC1}
```

The split quaternion indicator is $`K`$-fixed. Its coefficient on the $`j`$th Cartan shell is $`q^{-2j}`$ by dilation of its four coordinates, with trivial diagonal character. Thus the truncated integral is exactly the compression by $`J_b`$ of radial convolution on $`\Sigma`$ with these shell coefficients. Tensoring a tempered representation with a unitary one preserves weak containment in the regular representation. Indeed its matrix coefficients on finite sums of tensors are approximated on compact sets by those of an amplification of the regular representation tensored with the unitary factor, using the coefficient criterion for weak containment. The latter tensor product is an amplification of the regular representation by the pointwise unitary change $`f(x)\mapsto\omega_E(x)^{-1}f(x)`$. This argument also applies to direct sums and multiplicities.

Here is the radial multiplier giving SC1. On the $`(q+1)`$-regular tree write $`T`$ for adjacency and $`D_n`$ for the distance-$`n`$ sum. Its norm satisfies $`\|T\|\le2\sqrt q`$ by orienting each vertex toward one fixed end and writing adjacency as the sum of the child operator of norm $`\sqrt q`$ and its adjoint. The walk recurrence gives $`D_0=I`$, $`D_1=T`$, $`D_2=T^2-(q+1)I`$ and $`D_{n+1}=TD_n-qD_{n-1}`$ for $`n\ge2`$. Consequently
```math
 \sum_{n\ge0}D_n s^n=(1-s^2)((1+q s^2)I-sT)^{-1}.
```
This series converges in norm for $`|s|<1/\sqrt q`$ by the recurrence and the Chebyshev bound $`\|D_n\|\le2(n+1)q^{n/2}`$. At $`s=1/q`$ take its even part. On the even vertices $`SL_2(F_v)/K`$, the result is
```math
 \sum_{j\ge0}q^{-2j}D_{2j}
 =(1-q^{-2})(1+q^{-1})
 \big((1+q^{-1})^2I-q^{-2}T^2\big)^{-1}.                          \tag{SC2}
```
Cartan distance $`2j`$ labels the $`j`$th shell with counting measure on its right cosets because $`K`$ has mass one. Convolution is zero away from the compact projection. The spectrum of $`T^2`$ lies in $`[0,4q]`$, so SC2 lies between the two scalar multiples of the compact projection in SC1. The inequalities pass from the regular representation to $`\Sigma`$ by weak containment and then through $`J_b`$. On smooth test vectors the norm limit gives the original scalar integral by the convergence in QB. This is the split rank-four multiplier applied to the tensor representation before compression by the binary seed. [Quaternion multiplier CQ6](binary-multiplier-and-centered-covariance.md#3-actual-finite-scalar-factors). [Even-vertex Hecke action, Casselman](https://personal.math.ubc.ca/~cass/research/pdf/Tree.pdf).

For the all-finite-split global source define $`\mathcal G`$ blockwise as the product of the transported $`G_b`$ at the bad places and the transported spherical projections at good places. A bad place here divides two or the relative discriminant. At a good place the binary unit indicator is compact-fixed, so its compact Gram is that spherical projection as well. At good places H6.5 yields a positive multiplier on that range whose logarithm has absolute value $`O(q^{-2})`$ uniformly in the tempered parameter. The good product and its inverse are bounded by $`\exp(o_B(d))`$ since $`\log\zeta_F(2)=o_B(d)`$. At each bad place the constants of SC1 lie between $`1/2`$ and $`9/2`$, and there are $`o_B(d)`$ bad places. After cancellation of the bad normalizing Euler factors as in QB11 this proves, for some $`\epsilon_d=o_B(d)`$,
```math
 e^{-\epsilon_d}\mathcal G\preceq\mathcal A_6
 \preceq e^{\epsilon_d}\mathcal G .                                \tag{SC3}
```
The tensor product comparison uses positivity at each place. It survives a common compression to the original finite-level space. There the kernels coincide, and the same pair of factors compares the two Moore–Penrose inverse quadratic forms on their common positive range. This includes the actual joint period vectors. In particular any exponential-scale enhancement of their inverse norm must already occur in this compact comparison. [Good local factors H6.5–6](quaternion-auxiliary-rallis-interface.md#3-real-gaussian-and-good-finite-factors). [Euler product and relative discriminant](relative-lvalue-damping.md).

## 2. Averaging the entire upper unipotent

At a dyadic place put $`e=v(2)`$ and $`S=O_{E_v}`$. With the transported seed $`b(x)`$ proportional to $`\phi_E(2x)`$, $`z=2x`$ has probability multiplicative Haar on $`S^\times`$ under the measure $`|b(x)|^2dx`$. Indeed the binary character has modulus one there and additive measure restricted to the unit group is multiplicatively invariant. The subgroup $`U=\{n(t):t\in O\}`$ acts by the characters $`t\mapsto\psi(tN(z)/4)`$, while the integral quaternion indicator has trivial upper character there. The pushforward on characters is uniform on the image of the unit norm group modulo $`4O`$. Write $`m_v`$ for the size of this image. Then
```math
 G_b\preceq J_b^*P_U^{\Sigma}J_b=m_v^{-1}\Pi_U,\qquad
 m_v\ge\tfrac12(1-q^{-1})q^{2e}.                                  \tag{SC4}
```
Here $`\Pi_U`$ is the sum of the scalar character projections which pair with the seed characters to give the trivial character. The formula on each isotypic space is just orthogonality on the compact abelian group $`U`$. The unit norm index is at most two for a quadratic local field and one in the split or unramified case. In the field case this follows from the local quadratic norm criterion, since any preimage of a unit is a unit. The split assertion follows directly on units. [Norm image and CT support](ramified-dyadic-compact-rallis-bound.md#61-a-shorter-normal-quotient-with-square-form-labels).

The upper bound also applies to the full seed Gram when the quaternion algebra is division at a dyadic place, because its norm is integral on its maximal order. Applying the full matrix bound KR11 there or at a split place gives the local raw norm at most $`16/m_v`$. Thus for either of the sources of KR2, for the original character and for the DF choice,
```math
 \|\mathcal A_6\|\le 4^{-d}\exp(o_B(d)).                            \tag{SC5}
```
Indeed $`\prod_{v\mid2}q_v^{2e_v}=4^d`$, the number of such places is $`o_B(d)`$, and the other factors have the cumulative QB11 upper bound. There is no assumption on the residue-degree sum or relative dyadic ramification in SC5.

For the even-degree DF source with $`S_{\rm odd}=o(d)`$ in its notation, the fixed-radius cost coefficient is now $`c=3/(64\pi^3)`$. Against the established $`6000^{-d}`$ covariance ceiling the required common tube-factor base becomes $`6000c\simeq9.071`$. On the explicit Eisenstein family ER2 still gives the upper base $`3+2\sqrt2`$. Even the largest common radius leaves a factor of base at least $`6000c/(3+2\sqrt2)>1.55`$ between this sufficient comparison and the available covariance. [Frame cost DF4](dyadic-conductor-and-smaller-orthogonal-frame.md). [Geometric return ER1–ER4](explicit-returns-of-the-principal-salem-axis.md).

## 3. One positive compact eigenvalue at even, relatively unramified places

Assume the local binary algebra is unramified or split, $`e`$ is even, and take the DF choice. After dilation the binary function $`b`$ is periodic modulo $`S`$ and supported on $`(1/2)S^\times`$. Its polar Fourier transform is supported on $`S`$, since the relative polar pairing on $`S`$ is unimodular. Every lower unipotent in $`K`$ fixes $`b`$ by Fourier conjugation. Every diagonal $`m(a)`$ for $`a\in O^\times`$ acts by a character $`\eta(a)`$ trivial on $`1+\pi^e O`$ by the DF period and the unramified binary Weil character. In particular $`e\ge2`$. Set
```math
 H_j=\{k\in K:k_{12}\in\pi^jO\},\qquad j=2e-1,2e .
```
On both groups $`k\mapsto\eta(k_{11})`$ is a character by multiplication of matrices and its conductor bound. Write $`P_j`$ for the normalized compact projection in the scalar representation onto the character inverse to this seed character on $`H_j`$. One has $`P_{2e-1}\preceq P_{2e}`$ and the exact identity
```math
 G_b=\frac{q^{-2e}}{1-q^{-2}}(P_{2e}-P_{2e-1}).                    \tag{SC6}
```

To compute the binary coefficient, first take an upper unipotent $`n(t)`$. Its coefficient is the mean of $`\psi(tu/4)`$ over all units $`u\bmod 4`$, by surjectivity of the unit norm. Subtract the sum over nonunits from the sum over all residues. The result is one if $`v(t)\ge2e`$, $`-1/(q-1)`$ if $`v(t)=2e-1`$, and zero otherwise. If $`k_{12}`$ is a nonunit, factor $`k`$ as a lower unipotent, $`m(k_{11})`$ and $`n(k_{12}/k_{11})`$. If $`k_{12}`$ is a unit, elementary lower row and column operations write it as two integral lower unipotents around a diagonal unit times the Weyl element. The Weyl transform of $`b`$ is supported on $`S`$ and is orthogonal to $`b`$, so its coefficient on this whole cell vanishes. The compact kernel is thus $`\eta(k_{11})`$ times $`\tfrac q{q-1}1_{H_{2e}}-\tfrac1{q-1}1_{H_{2e-1}}`$ on its support. Finally $`[K:H_j]=(1+q^{-1})q^j`$ for $`j\ge1`$ by primitive lines modulo $`\pi^j`$. Integration gives SC6, including a zero operator when the projection difference vanishes in the scalar block.

In SC3 each such dyadic place contributes the explicit scalar in SC6 on the support of the packet. Over a set $`V`$ of such places this scalar is $`4^{-d_V}\exp(o_B(d))`$, with $`d_V=\sum_{v\in V}e_vf_v`$. This describes the uncompressed local factors. The application to the full scalar evaluation space below checks its range explicitly.

## 4. Positive eigenvalues at odd ramified places

Let the residue characteristic be odd and let $`E_v/F_v`$ be ramified. For the literal CT seed at this place, on any scalar block the compact Gram is a scalar multiple of a projection, with its only possible positive eigenvalue
```math
                         \frac{2}{ q^2-1}.                             \tag{SC7}
```
Write $`E_v=F_v(\theta)`$ where $`\theta^2=\pi u`$ for a unit $`u`$, and $`S=O+O\theta`$. This is an integral basis since $`\theta`$ is an Eisenstein uniformizer. Every anti-invariant element has odd valuation in $`E_v`$. Its quadratic Hilbert-symbol character on units is the nontrivial residue quadratic character: its associated quadratic extension is ramified, so a unit norm has square residue, and any unit with square residue is itself a square by Hensel's lemma. Hence the binary function at $`x+y\theta`$ is proportional to the residue quadratic character of $`x`$ on $`x\in O^\times`$, times $`1_O(y)`$, and is zero elsewhere. [CT5–CT8](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector).

Replace the seed by its Weyl transform $`b'`$, conjugating the scalar Gram unitarily by the same compact element. In relative polar coordinates, the Fourier characters pair $`x`$ against $`2X`$ and $`y`$ against $`-2\pi uY`$. The magnitude of the Fourier transform is constant and nonzero on
```math
          X\in\pi^{-1}O^\times,\qquad Y\in\pi^{-1}O
```
and is zero elsewhere. Indeed the Fourier transform of the nontrivial residue character extended by zero at zero vanishes at frequency zero, and all its other Fourier values have the same magnitude by unit scaling, hence are nonzero by Parseval. The transform of the second coordinate is the indicator of its annihilator up to scale. In particular $`b'`$ is orthogonal to its Weyl transform, whose support is integral. Lower integral unipotents fix $`b'`$ since upper integral unipotents fixed the original seed. Diagonal units act by a character trivial on $`1+\pi O`$.

The upper character of $`b'`$ has frequency $`(x_1^2-\pi u y_1^2)/\pi^2`$ for independent uniform $`x_1\in O^\times`$, $`y_1\in O`$. The numerator modulo $`\pi^2`$ is uniformly distributed over all units with square residue: the term $`x_1^2`$ is uniform there by unit squaring and Hensel lifting, and translation by $`-\pi u y_1^2`$ permutes this same set for each $`y_1`$. It follows that the upper coefficient vanishes when its argument is a unit, by summing each complete fiber modulo $`\pi`$. At argument $`\pi t`$ it is the mean of $`\bar\psi(at)`$ over the $`m=(q-1)/2`$ nonzero squares $`a`$ of the residue field, with $`\bar\psi`$ primitive. At depth two it is one.

As in Section 3, factors through lower unipotents and the Weyl element give zero coefficient on the cell with unit upper-right entry. On the remaining Gauss cell the preceding upper coefficient applies, with the diagonal character retained. Thus the coefficient is supported on $`H_1`$, and $`H_2`$ preserves the seed line. In the compact orbit choose representatives of $`K/H_2`$ by first taking a representative of $`K/H_1`$, then $`n(\pi t)`$ for the $`q`$ cosets of $`H_2`$ in $`H_1`$. The latter cosets are distinguished by their upper entry divided by their lower-right unit modulo $`\pi^2`$. The Gram matrix of these $`N=q(q+1)`$ unit vectors has zero entries between different $`H_1`$ cosets. Within each block it is the circulant matrix with entries $`m^{-1}\sum_a\bar\psi(a(t-t'))`$, up to conjugation. Additive-character orthogonality gives eigenvalue $`q/m`$ on $`m`$ characters and zero otherwise.

The orbit frame $`\int_K|\omega_E(k)b'\rangle\langle\omega_E(k)b'|\,dk`$ consequently equals $`q/(Nm)`$ times the projection onto its span: it is the synthesis times its adjoint divided by $`N`$, and the nonzero eigenvalues equal those of the displayed Gram matrix divided by $`N`$. If $`f(k)=\langle\omega_E(k)b',b'\rangle`$, inserting this frame between $`\omega_E(g)b'`$ and $`b'`$ yields $`f*f=(q/(Nm))f`$. Integration against any unitary scalar representation gives $`G_{b'}^2=(q/(Nm))G_{b'}`$. Positivity gives SC7 since $`q/(Nm)=2/(q^2-1)`$.

## 5. A class of fields with a flat positive spectrum at exponential scale

Suppose the quaternion algebra is split at every finite place, every dyadic absolute ramification index is even, and the binary algebra is relatively unramified or split at every dyadic place. Take the DF vector. Then on the positive range $`V_+`$ of the actual finite Rallis operator, uniformly over its complete spectrum at bounded Salem measure,
```math
 4^{-d}\exp(-o_B(d)) I_{V_+}\preceq
 \mathcal A_6|_{V_+}\preceq4^{-d}\exp(o_B(d))I_{V_+}.                 \tag{SC8}
```
Indeed on the full scalar representations the product compact Gram is a scalar times an orthogonal projection. Its common scalar is
```math
 \gamma=4^{-d}\prod_{v\mid2}(1-q_v^{-2})^{-1}
               \prod_{v\mid\mathfrak d_{E/F},\ v\nmid2}
                         \frac{2}{ q_v^2-1}.
```
The first correction is $`\exp(o_B(d))`$ since there are $`o_B(d)`$ dyadic places. The logarithm of the reciprocal odd product is at most $`2\log N\mathfrak d_{E/F}=o_B(d)`$. Good spherical projections have scalar one. SC3 on the full scalar blocks therefore gives SC8 on their positive range.

For the range check, extend each actual scalar convolution by its integral on the full scalar block. Averaging over the original modular compact on both sides of the full tensor integral gives $`A=E R_C E^*`$ there, where $`E`$ is the original normalized evaluation. In particular this integral annihilates the orthogonal complement of the original evaluation image. This holds already for bi-compact Cartan truncations of the full matrix integral, by left and right changes of variables; the scalar integral is its compression by insertion of the seed. The same argument blockwise at finite places identifies the extended global operator with the original one on that image and zero outside. Since its support by SC3 is precisely the support projection of the product Gram, that entire support is contained in the physical scalar evaluation space. Restriction to the physical space therefore retains the positive spectrum used in SC8. All joint period vectors belong to this range, and it is nonempty by the nonzero principal unit coefficient. [Evaluation and compact averaging](cyclic-riesz-energy-frame.md#1-the-actual-cyclic-invariant-source). [Nonzero period and its range](joint-binary-quaternion-packet.md#5-minimum-energy-and-the-exact-remaining-lower-target).

For these fields taking the inverse Rallis weight multiplies every positive squared norm by $`4^d\exp(o_B(d))`$, uniformly in the vector. In particular the degree-root conclusions of [EC1 for the two discarded sectors](covariance-outside-the-unit-return-sector.md) hold for the inverse-weighted synthesis when $`D_F^{1/d}\to\infty`$ within this class. This follows by applying both sides of SC8 on the period range to $`\mathcal T`$ and $`\mathcal TP`$ before dividing their squared operator norms. The unweighted and inverse-weighted statements elsewhere need their own range and spectrum estimates.

## 6. An explicit sequence realizing SC8

For $`d=2^j`$, $`j\ge1`$, use the integral monic trace polynomial
```math
 Q_d(t)=2T_d(t/2)+1-2U_{d-1}(t/2).                                  \tag{SC9}
```
The added constant changes the relative dyadic splitting in the [earlier Eisenstein construction](global-upper-bound-for-the-genus-multiplication-norm.md#5-toric-spectrum-and-an-explicit-family). Modulo two this polynomial is $`t^d+1`$ by the doubling identity for $`2T_d(t/2)`$. Also $`2T_d(1/2)=-1`$ and $`U_{d-1}(1/2)=\pm1`$ since $`d`$ is two or four modulo six. Thus $`Q_d(t+1)`$ is Eisenstein at two. For $`1\le k\le d-1`$ its values at $`2\cos(k\pi/d)`$ are $`2(-1)^k+1`$, and $`Q_d(-2)=3+2d`$, $`Q_d(2)=3-2d`$. This gives $`d-1`$ distinct roots strictly between minus two and two and one above two. The trace field is totally real. At an interior embedding the discriminant of $`X^2-tX+1`$ is negative, so it is irreducible over this field. Its root $`\lambda_d>1`$ at the expanding place is a Salem number of degree $`2d`$.

The trace field has one dyadic place, of ramification index $`d`$, with $`t-1`$ a uniformizer. Reducing $`X^2-tX+1`$ gives $`X^2+X+1`$ over the field of two elements, irreducible and separable. Thus the relative dyadic extension is unramified as required by SC8. The norm of the whole relative discriminant divides $`|Q_d(2)Q_d(-2)|=4d^2-9`$. Finally if $`u=\log\lambda_d`$ then $`\sinh u=\sinh(du)/(\cosh(du)+1/2)`$. For $`u=\log(3/2)`$ the right side exceeds the left already at $`d=2`$ and increases with $`d`$. At $`u=\log(1+\sqrt2)`$ the left side is one and the right is smaller. Uniqueness of the real root above two bounds $`\lambda_d`$ between those constants. Taking the limit gives $`\lambda_d\to1+\sqrt2`$. Consequently the degree-root of **every positive Rallis eigenvalue** tends to $`1/4`$ on an actual sequence of unbounded degrees. This gives a spectral obstruction to finding additional exponential inverse mass in a small-eigenvalue tail on this family. The limiting Mahler measure stays above one.

## Written-proof review

An independent reader checked the complete SC1–SC9 proof at SHA-256 32af3704d00f5c9c279e52ab08c90ac2ca37955b32b4629cae4234f64e777c38, including weak containment, both compact-kernel calculations, and the physical scalar range. A second reader independently checked SC7–SC9 at the same version, including the odd-place cyclic frame, both endpoints for the explicit family and its global spectral consequence. The review concerns the written proof. The cited tree and Rallis inputs retain their established scope.
