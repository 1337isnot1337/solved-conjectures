# Where the covariance is carried as the root discriminant grows

Fix a ceiling $`B`$ on the Salem measure. Let $`F`$ have even degree $`d`$, discriminant $`D`$ and root discriminant $`r=D^{1/d}`$, and use the quaternion algebra split at every finite place. Let $`\mathcal T`$ be the joint synthesis map in its original probability norm, $`h`$ the binary packet size and $`L`$ the primitive axis length. Write $`P_{\rm c}`$ for the orthogonal projection onto quaternion coefficients of mean zero in each binary class and $`P_{\rm u}`$ for the coordinate projection onto the records where the two lattices represent a common totally positive unit. These two projections need not commute.

If $`r\to\infty`$ then the following holds for both projections:
```math
 \left(\frac{\|\mathcal T P\|^2}{\|\mathcal T\|^2}\right)^{1/d}
 \longrightarrow0,\qquad P=P_{\rm c},P_{\rm u}.                     \tag{EC1}
```
Thus deleting every common-unit record preserves the top ordinary covariance to relative error smaller than $`a^d`$ for every fixed $`a>0`$ eventually. Restricting instead to coefficients constant on each quaternion genus fiber has the same accuracy. The two statements retain cross terms on the actual joint packet wherever they occur. The field discriminant enters through an unconditional lower bound for the actual norm.

## A cusp at the adapted compact level

Write $`\mathfrak D`$ for the absolute different. At each finite place take the compact $`b_vK_0(\pi^{n_v})b_v^{-1}`$ of SU1–SU2, with $`b_v=\mathop{\rm diag}(d_v^{-1},1)`$ and $`d_v`$ a local generator of $`\mathfrak D`$. For the DF binary character one can use its shorter levels from MC10. Write $`K'`$ for the product and $`\kappa'`$ for its volume in the original Haar measure with standard maximal compact of mass one. The compact preserves the actual product line. Indeed the binary character and line are those of SU. In the relative character the auxiliary cutoff $`1_{2O_B}`$ is fixed by integral upper unipotents, unit diagonals and lower unipotents at depth $`2v(2)`$ by polar Fourier duality of the unimodular split quaternion order. All the stated binary levels have at least this depth. At a place of depth zero both factors are fixed by the full relative compact. Conjugating back proves the assertion for the original global character. In particular
```math
 (\kappa')^{-1}\le16^d\exp(o_B(d)),\qquad
 (\kappa')^{-1}\le4^d2^{2S}\exp(o_B(d))\quad\text{for DF}.           \tag{EC2}
```
The second bound uses DF's residue-degree sum $`S`$. [Binary compact SU1–SU2](binary-multiplier-and-centered-covariance.md#4-the-actual-adapted-binary-line-fixer). [Shorter levels MC10](discriminant-decay-of-the-full-multiplication-packet.md#4-centered-coefficients-and-the-actual-dyadic-level).

In $`\Gamma'=SL_2(F)\cap K'`$ the upper translations are exactly $`\mathfrak D^{-1}`$. The diagonal part of its upper triangular subgroup consists of $`m(\epsilon)`$ for all units $`\epsilon\in O_F^\times`$, since the diagonal entries have to be integral units locally. For every $`\gamma\in\Gamma'`$ with nonzero lower-left entry $`c`$, that entry belongs to $`\mathfrak D`$. In particular $`|N(c)|\ge D`$. For $`y_j=\mathop{\rm Im}\tau_j`$ the product of the transformed heights is at most $`1/(D^2\prod y_j)`$. It follows that the region $`\prod y_j>1/D`$ embeds modulo its precise upper triangular subgroup in the identity finite patch.

Apply this to the original principal binary input of norm one with constant quaternion coefficient. Its scalar product $`g_{\rm pr}`$ has Fourier coefficient of absolute value $`2/(\sqrt h L)`$ at each index $`\epsilon^2`$, since the auxiliary constant term is one and the other auxiliary indices lie in $`4O_F^+`$. The real function on this identity patch is unchanged. The covolume of the translation lattice in the real embeddings is now $`1/\sqrt D`$, and its trace-dual frequency lattice is $`O_F`$. Horizontal Parseval followed by the unfolding of the unit-square indices gives
```math
 \begin{aligned}
 \Lambda=hL\|\mathcal T\|^2\ \ge\ hL\|\mathcal T_{\rm m}\|^2
 &\ge \frac{2\kappa'\pi^d}{L D^2\zeta_F(2)}J_d(1/r),
 \\ J_d(t)&=\int_{y_j>0,\ \prod_jy_j>t^d}
         e^{-4\pi\sum_j y_j}\prod_j y_j\,dy_1\cdots dy_d .
 \end{aligned} \tag{EC3}
```
The effective sign quotient has order two. More explicitly, the finite patch factor is $`\kappa'/(2 V_{\rm src})`$ in the effective upper half-plane measure, the horizontal factor is $`1/\sqrt D`$, and the squared coefficient is $`4/(hL^2)`$. Multiplying these and using $`V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d`$ yields EC3. This argument retains the full scalar probability norm and discards other finite components only for its lower bound. [Normalization and principal coefficient in AW1–AW4](all-binary-genus-covariance.md#8-the-literal-line-level-and-the-exact-cusp-measure).

If $`X_j`$ are independent gamma variables of shape two and scale one, then $`\mathbb E X_j^{-1}=1`$. Markov's inequality gives, for $`r>4\pi`$,
```math
 J_d(1/r)\ge(4\pi)^{-2d}\big(1-(4\pi/r)^d\big).
```
The eventual bound $`r\ge58`$ and $`\log\zeta_F(2)=o_B(d)`$ therefore imply
```math
 \Lambda\ \ge\ hL\|\mathcal T_{\rm m}\|^2
 \ge \frac{(256\pi)^{-d}}{L D^2}\exp(-o_B(d)).                      \tag{EC4}
```
With the DF choice and $`S=o(d)`$ the numerator improves to $`(64\pi)^{-d}\exp(-o_B(d))`$. The threshold $`1/D`$ keeps almost the entire gamma integral in this calculation. The surviving factor $`D^{-2}`$ includes both the physical volume and the width of this cusp. [Discriminant and Euler estimates](relative-lvalue-damping.md).

## Relative error for removing an entire class of coefficients

The [centered bound MC8](discriminant-decay-of-the-full-multiplication-packet.md#4-centered-coefficients-and-the-actual-dyadic-level) and the [common-unit covariance bound US16](unit-representing-packet-mass.md) yield, for every fixed $`\epsilon>0`$,
```math
 hL\|\mathcal T P\|^2\le C_{B,\epsilon}^{d}D^{-5/2+\epsilon}
 \qquad(P=P_{\rm c},P_{\rm u}).
```
Since $`L\le\log B`$, division by EC4 gives
```math
 \frac{\|\mathcal T P\|^2}{\|\mathcal T\|^2}
 \le C'_{B,\epsilon}{}^{d}D^{-1/2+\epsilon}.                         \tag{EC5}
```
Taking degree roots with $`0<\epsilon<1/2`$ proves EC1. In fact for either choice of $`P`$ the full output covariance minus the surviving output covariance is the positive operator $`\mathcal T P\mathcal T^*`$. Its norm is $`\|\mathcal T P\|^2`$. Thus EC5 controls each ordered covariance eigenvalue in units of the full top eigenvalue. For any unit right singular vector $`v`$ with singular value $`s\ge\sqrt\rho\,\|\mathcal T\|>0`$, one also has
```math
 \|Pv\|^2\le\rho^{-1}\frac{\|\mathcal T P\|^2}{\|\mathcal T\|^2}.
```
Indeed $`v=\mathcal T^*w/s`$ for a unit left singular vector $`w`$. The same estimate holds for unit vectors in the whole right singular subspace above this threshold by using the singular inverse there.

EC1 identifies the location of leading ordinary covariance for growing root discriminant. The nonunit records may have other short returns, and the estimate leaves both the geometric radii of those records and inverse-Rallis-weighted relative errors open. For sequences of bounded root discriminant EC5 only gives its stated numerical comparison. The Salem and general Mahler gaps remain open.

## Common represented norms up to a growing cutoff

For $`X\ge1`$ write $`P_X`$ for the coordinate projection onto records $`(a,i)`$ such that the **unscaled** lattices $`I_a`$ and $`M_i`$ represent a common totally positive $`\nu\in O_F`$ with $`N_{F/\mathbb Q}\nu\le X`$. Let $`p(X)`$ be the maximum over $`a`$ of the auxiliary probability of such records in that binary class. For each fixed $`\epsilon>0`$,
```math
 p(X)\le
 \frac{(4\pi^2)^d}{D^{3/2}\zeta_F(2)}
       X^{2+\epsilon}\zeta_F(1+\epsilon)^4 .                        \tag{EC6}
```
In particular for every fixed $`0<\delta<3/4`$, if $`r\to\infty`$ then
```math
 \left(\frac{\|\mathcal T P_X\|^2}{\|\mathcal T\|^2}\right)^{1/d}
 \longrightarrow0,\qquad X=D^{3/4-\delta}.                          \tag{EC7}
```
This removes all records with such a common norm at once. On bounded-root-discriminant sequences the estimate retains its explicit factor $`(4\pi^2)^d`$.

### Counting one prescribed quaternion norm

Fix a totally positive $`\nu`$ with $`(\nu)=\mathfrak n`$. If $`b\in M_i`$ has reduced norm $`\nu`$, then $`J=b^{-1}M_i`$ contains $`1`$ and is a locally principal right fractional ideal for its maximal right order $`R`$. To see this, locally express $`M_i=\alpha O_B\beta^{-1}`$ with $`N_B\alpha=N_B\beta`$. Then $`b=\alpha v\beta^{-1}`$ for an integral nonzero $`v`$ invertible over the local field algebra, and $`J=\beta v^{-1}O_B\beta^{-1}`$. Thus $`J\supseteq R`$, and the reduced norm ideal of $`J`$ is $`\mathfrak n^{-1}`$ since $`M_i`$ has unit norm ideal. Conjugate $`R`$ to a representative of its rational order type and transport $`J`$ with it.

For a fixed type representative $`R`$, the number of right $`R`$-superideals $`J\supseteq R`$ of norm ideal $`\mathfrak n^{-1}`$ is
```math
 \sigma_1(\mathfrak n)
 =\prod_{\mathfrak p^k\parallel\mathfrak n}
   (1+q_{\mathfrak p}+\cdots+q_{\mathfrak p}^{k}).
```
At a finite place identify the split maximal order with $`M_2(O)`$. Stability under matrix units says the two columns of $`J`$ independently range over one superlattice of $`O^2`$. Its determinant ideal is $`\pi^{-k}O`$. By duality this count equals the number of sublattices of $`O^2`$ of index $`q^k`$. Triangular normal form with diagonal valuations $`j,k-j`$ gives $`q^j`$ possibilities for each $`0\le j\le k`$. At places away from $`\mathfrak n`$ there is a single choice. The local lattices determine the global one by intersection.

Fix a rational quaternion $`b_\nu`$ of norm $`\nu`$, for example any one of the representing vectors if there is one. The represented classes of this type occur among $`b_\nu J`$ up to proper isometry, by left multiplication of norm one and the conjugation used above. The normalizer $`N(R)/F^\times`$ acts on the superideals by conjugation. Those in one orbit give the same proper class. The stabilizer of a superideal acts on its norm lattice by proper isometries fixing $`1`$. Together with multiplication by $`-1`$, it contributes twice its order to the automorphism group of the scaled lattice, by transport under multiplication by $`b_\nu`$. Sum the resulting upper bound for the reciprocal automorphism weights over normalizer **orbits**. Orbit–stabilizer gives $`\sigma_1(\mathfrak n)/(2P_R)`$, where $`P_R=|N(R)/F^\times|`$. Counting any duplicate proper classes only increases this upper bound. Sum over types and divide by $`m_H`$. The exact type-normalizer mass US8 and the finite-split proper genus mass give
```math
 \Pr_i[M_i\text{ represents }\nu]
 \le \sigma_1(\mathfrak n)
            \frac{(4\pi^2)^d}{2D^{3/2}\zeta_F(2)} .                   \tag{EC8}
```
[Normalizer and proper genus weights, US4–US10](unit-representing-packet-mass.md).

### Norm generators in a fixed binary class

If $`x\in I_a`$ has positive norm generating $`\mathfrak n`$, the fractional $`O_E`$-ideal $`x^{-1}I_a`$ contains $`O_E`$ and has relative ideal norm $`\mathfrak n^{-1}`$. Here $`I_a`$ is locally generated by a norm-one element. At a split prime of exponent $`k`$ in $`\mathfrak n`$ there are $`k+1`$ possible pairs of ideal exponents. At a nonsplit prime there is at most one. Hence there are at most $`\tau_F(\mathfrak n)`$ such superideals. For a fixed superideal, all possible $`x`$ differ by $`O_E^\times`$. Their positive norms modulo $`O_F^{\times2}`$ thus occupy at most two classes by US3a, used in US10. Multiplication by a base unit preserves the quaternion lattice, so its representation condition is identical for two generators in the same square class. Applying EC8 to at most $`2\tau_F(\mathfrak n)`$ representatives and summing over ideals gives EC6: use $`\sigma_1(\mathfrak n)\le N(\mathfrak n)\tau_F(\mathfrak n)`$ and $`\sum \tau_F(\mathfrak n)^2/N(\mathfrak n)^{1+\epsilon}\le\zeta_F(1+\epsilon)^4`$ by the local Euler series.

### What is left after discarding small norms

Let $`J`$ now denote averaging the quaternion coefficients at each binary class as in US13. The diagonal entries of $`JP_XJ^*`$ are the corresponding auxiliary probabilities and are at most $`p(X)`$. The retained mean Gram therefore dominates $`(1-p(X))\mathcal T_{\rm m}\mathcal T_{\rm m}^*`$. For the full synthesis, the triangle inequality applied to its mean and centered pieces gives
```math
 \frac{\|\mathcal T P_X\|}{\|\mathcal T\|}
 \le\sqrt{p(X)}+\frac{\|\mathcal T P_{\rm c}\|}{\|\mathcal T\|}.
```
For EC7 choose $`\epsilon>0`$ with $`(3/4-\delta)\epsilon<2\delta`$. At bounded measure $`\zeta_F(1+\epsilon)^4=\exp(o_{B,\epsilon}(d))`$ by LF7. The degree-root of EC6 then tends to zero for $`r\to\infty`$, and EC1 proves EC7. The absolute-error and right singular subspace consequences following EC5 hold with $`P_X`$ as well. On the [flat-spectrum class of fields in SC8](split-quaternion-comparison-with-the-binary-compact-gram.md#5-a-class-of-fields-with-a-flat-positive-spectrum-at-exponential-scale), EC7 also holds for the squared norm of inverse-Rallis-weighted synthesis relative to its own full squared norm.

Even without $`r\to\infty`$, taking $`X=(16/5)^d`$, using $`r\ge58`$ eventually and then letting the fixed $`\epsilon`$ tend to zero gives
```math
 \limsup_{d\to\infty}p((16/5)^d)^{1/d}
 \le \frac{4\pi^2(16/5)^2}{58^{3/2}} < 0.916.                       \tag{EC9}
```
Consequently the complementary records retain a $`1-O(0.92^d)`$ fraction of the **mean-part** covariance in positive operator order on every such sequence. This comparison concerns the synthesis obtained by taking the auxiliary mean after the coordinate restriction; the full truncated synthesis also has centered and cross terms.

Finally, on any ER5 return tested by $`\lambda^{2m}=1\bmod 2\nu O_E`$, the nonzero element $`y=(\lambda^m-\lambda^{-m})/2`$ belongs to $`\nu O_E`$. The two real absolute values of $`y`$ at the expanding and contracting places equal $`\sinh(m\log\lambda)`$. At all other embeddings they are at most one. Taking the field norm gives
```math
                         \sinh(m\log\lambda)\ge N_{F/\mathbb Q}\nu .
                                                                          \tag{EC10}
```
On the complement in EC9, **every** common-norm return supplied by ER5 has half-distance greater than $`\mathop{\rm arsinh}((16/5)^d)`$. At such a distance the degree-root of the five-dimensional energy factor has lower limit at least $`(16/5)^2=10.24`$, above the current comparison threshold $`9.071`$ for DF with $`S=o(d)`$. Thus none of these explicit returns can, by itself, cap the surviving mean sector below that threshold. On the complement in EC7 their half-distances exceed $`\mathop{\rm arsinh}(D^{3/4-\delta})`$. Distinct lifts can still approach by isometries outside the ER5 construction, including lifts of other records. Controlling those distances, or obtaining the necessary independent norm lower bound, remains open. [Explicit isometries ER5](explicit-returns-of-the-principal-salem-axis.md#an-arithmetic-upper-radius-for-any-individual-record).

## Written-proof review

Two independent readers checked EC1–EC5 at SHA-256 a8b15cce995f589a348e7948ad4ead00da9254205f5b2517c6de72b410097aaa, including the adapted absolute-different cusp, its precise volume, and the comparison to the actual covariance. A reader checked EC6–EC10 at SHA-256 260bcba92f3de38faa36bd6618e8dd2f62a4df9f6ab390e142518213da9496d9, including both ideal counts, the positive-unit ambiguity, the two limit regimes and the scope of the return bound. The final formatting moves the EC3 tag outside the aligned environment and the binary-unit citation points to US3a.
