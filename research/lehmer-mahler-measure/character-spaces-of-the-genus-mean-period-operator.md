# Character spaces of the genus-mean period operator

Use the family in EGM1. The Salem measure has fixed ceiling $`B`$, the trace field $`F`$ has even degree $`d`$ and discriminant $`D`$, the quaternion algebra splits at every finite place, and $`D^{1/d}`$ tends to infinity. Let $`E/F`$ be the Salem extension, $`C_E`$ its norm-one ideal class group of order $`h`$, and $`L`$ its primitive positive unit period. On $`X=\ell^2(C_E,1/h)`$ take the original genus-mean synthesis $`T\xi=(\mathcal B\xi)\Theta_{\rm gen}`$ and $`A=hL T^*T`$. Let $`H\subset C_E[2]`$ be the image of the totally positive global norms with even finite valuations modulo squares under FSH4. Write $`k`$ for the size of the kernel, which is one or two, and $`\Lambda_0`$ for the mass of one first-frequency row. [First-frequency normalization and map FSH1–FSH4](two-torsion-in-the-first-cusp-frequency.md). [Genus mean and hypotheses EGM1–EGM2](global-genus-mean-mass-from-eisenstein-unfolding.md).

For each character $`\omega`$ of $`H`$ put $`X_\omega=\{\xi:\xi(sa)=\omega(s)\xi(a)\text{ for }s\in H\}`$. These spaces are orthogonal and each has dimension $`h/|H|`$. The operator $`A`$ preserves every $`X_\omega`$. For its restriction $`A_\omega`$, order eigenvalues with multiplicity, starting at one. For fixed $`0<\epsilon<1`$, eventually
```math
 k\Lambda_0\le\lambda_1(A_\omega),\qquad
 \mathop{\mathrm{tr}} A_\omega\le C_B^d\Lambda_0,\qquad
 \lambda_j(A_\omega)\le C_{B,\epsilon}^d\Lambda_0\,j^{-2+\epsilon}.
 \tag{1}
```
The same constants work for all characters. The number of spaces can grow. Equation (1) locates one forced large direction in each space and bounds the tail within that space independently of its dimension and of the number of spaces. The base $`C_{B,\epsilon}`$ and first-frequency scale still enter the bound.

## The symmetry on the physical quotient

Represent an element $`s\in H`$ by a totally positive $`\alpha=N_{E/F}x_0`$. Choose a finite base idèle $`t_0`$ whose ideal squared times $`(\alpha)`$ is $`O_F`$. Write $`e=\alpha t_0^2\in\widehat O_F^\times`$. The ideal of $`t_0 x_0`$ has norm one. At each split place its valuations are opposite and at every nonsplit place its valuation is zero. Choose a finite norm-one idèle $`a_0`$ generating that ideal. Then $`[a_0]=s`$ and $`v=t_0x_0/a_0`$ belongs to $`\widehat O_E^\times`$ with $`Nv=e`$. All norms without a subscript on elements of $`E`$ in this argument are relative norms.

Write $`D_z=\mathrm{diag}(z,1)`$, $`m(z)=\mathrm{diag}(z,z^{-1})`$, and take the central scalar idèle $`c`$ with $`c_f=t_0`$ and $`c_j=\alpha_j^{-1/2}`$ at real places. On the determinant-one adelic group put
```math
 J(g)=D_\alpha g\, c\,D_{e,f}^{-1},
 \qquad D_{e,f}=(D_e\text{ at finite places},\,1\text{ at infinity}).
 \tag{2}
```
The determinants cancel at every place. Conjugation by the rational matrix $`D_\alpha`$ preserves the rational determinant-one group. Thus (2) is that conjugation followed by right translation by $`J(1)`$, and preserves Haar probability on the automorphic quotient. Integrals may be taken on the adelic quotient before dividing out the finite and real compact factors. By EGM2, $`\Theta_{\rm gen}(g)=4^{-d}D^{-1}E_2(1,gbu_2)`$ where the finite translates $`b,u_2`$ are diagonal. In $`J(g)bu_2`$ the left rational matrix and the central scalar drop out of the projective Eisenstein series. The finite right factor $`D_e^{-1}`$ belongs to its spherical compact. Total positivity preserves all archimedean components. Consequently $`\Theta_{\rm gen}(J(g))=\Theta_{\rm gen}(g)`$. [Signed real section and finite spherical translate EGM2](global-genus-mean-mass-from-eisenstein-unfolding.md#completing-the-specified-genus-factor).

For the binary factor let $`L_v f(z)=f(vz)`$ and let $`\rho`$ be the finite binary Weil representation for the norm form. Then
```math
 L_v\rho(g_f)=\rho(D_e g_f D_e^{-1})L_v,\qquad
 L_v\phi_f=\lambda(v)\phi_f,\qquad |\lambda(v)|=1.                 \tag{3}
```
For the upper unipotent the first equality follows from $`N(vz)=eNz`$, and for the diagonal torus the two substitutions commute. For the Fourier generator $`w`$, one has $`D_e w D_e^{-1}=m(e)w`$. Change variables by $`v`$ in the Fourier integral. Its local Jacobian is one, the polar form satisfies $`\langle ex,v^{-1}y\rangle=\langle vx,y\rangle`$, and the binary discriminant character of $`e=Nv`$ is one. This proves (3) on generators, including the ramified and dyadic places, for the actual additive character. The second identity follows directly from the unit support and multiplicative character in CT7 at every place dividing the cutoff and from the integral indicator elsewhere. [Finite seed CT7](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector). [Weil similitudes over a local field, Popa §2.2](https://doi.org/10.1112/S0010437X06002259a).

Use the orbital Fourier expansion HF5–HF7 in the probability trivialization AC1. At finite $`g_f`$, its coefficient at a positive norm $`\eta=Nx_\eta`$ integrates $`\xi([a])\chi_f(a)^{-1}(\rho(g_f)\phi_f)(a^{-1}x_\eta)`$ over the finite norm-one torus, with the primary sign of $`x_\eta`$. At infinity its invariant frame includes $`(\prod_j y_j)^{1/2}`$, its signed compact type, and the exponential of the actual frequency. In (2) each real upper half-plane coordinate is multiplied by $`\alpha_j`$, leaving the compact angle fixed. Pair $`\eta`$ at $`g`$ with $`\eta/\alpha`$ at $`J(g)`$ and take $`x_{\eta/\alpha}=x_\eta/x_0`$. In that coefficient put $`a'=a/a_0`$. Since
```math
 J(g)_f=m(t_0^{-1})D_e g_f D_e^{-1},\qquad
 v t_0^{-1}(a')^{-1}x_{\eta/\alpha}=a^{-1}x_\eta,
```
(3) identifies the two finite integrands up to the input change $`\xi([a])\mapsto\xi(s^{-1}[a])`$, the diagonal factor $`|t_0|_f^{-1}`$, and a phase independent of the input, frequency and modular variable. Indeed the other factors are the diagonal discriminant character of $`t_0^{-1}`$, the character of $`a_0`$, the inverse unit eigenvalue in (3) and the primary sign of $`x_0`$. The real weight contributes $`|N_{F/\mathbb Q}\alpha|^{1/2}=|t_0|_f`$ by the ideal relation. All nonzero terms are in these positive orbits and the zero coefficient vanishes. It follows that for $`R_s\xi(a)=\xi(s^{-1}a)`$ and some $`|z_s|=1`$,
```math
 (T\xi)(J(g))=z_s(T R_s\xi)(g).
 \tag{4}
```
Haar invariance and polarization give $`R_s^* A R_s=A`$. This proves the asserted exact orthogonal decomposition. [Orbital integral HF5–HF7](hilbert-odd-torus-coefficients.md#2-the-hilbert-kernel-and-its-orbital-integrals). [Input phases AC1–AC2](all-binary-genus-covariance.md#1-the-binary-hilbert-space-and-its-actual-phases).

## Counting the independent rows within one character space

In a maximal cusp chart $`m(t)k_f`$, write $`\mathfrak t=(t)`$ and use the common support ideal $`\mathfrak b`$ of LGM3. A pure row is the binary Fourier functional at $`\eta`$ times the quaternion constant on this chart. Its effective ideal is $`\mathfrak n=(\mathfrak b\mathfrak t)^2(\eta)`$. The map (2) sends the finite chart to $`m(t/t_0) D_e k_f D_e^{-1}`$. In passing from $`g`$ to $`J(g)`$ the matched index is $`\eta/\alpha`$. Hence its effective ideal is unchanged since $`(t_0)^2(\alpha)=O_F`$. The different correction commutes with $`D_e`$, and conjugation by this finite unit diagonal permutes the adapted maximal compact. The normalized rational-line height in the matching cusp is unchanged. In particular the finite factor $`H_f(k_0 u_2)`$ of EGM3 is unchanged after $`k_0\mapsto D_e k_0D_e^{-1}`$, since left multiplication by an upper diagonal unit preserves the inducing height and right multiplication by a finite compact element preserves the spherical section. The quaternion constant is nonzero on every such chart. Comparing the single binary coefficients as in (4) therefore identifies the two pure row lines by translation on $`X`$. Replacing a cusp ideal representative by a principal multiple only changes the chart by the rational cusp stabilizer, including its unit action on the finite sheets. [Finite charts and pure rows LGM3–LGM4](critical-low-frequency-mass-of-the-genus-mean.md#majorizing-the-actual-finite-translates). [Finite branch constants and unit averaging EGM3–EGM4](global-genus-mean-mass-from-eisenstein-unfolding.md#the-pairing-and-its-right-hand-line).

For a fixed nonempty ideal the admissible pairs of cusp and index form a torsor under the squareclass group $`\mathcal S`$ of FSH3. Fix one pair. Every other pair is obtained by the preceding transformation for some representative $`\alpha`$, followed by a principal rescaling. Allowing every $`k_f`$ at the initial pair supplies at most $`C_B^d`$ row lines by LGM3. Thus all rows for this ideal are among the $`H`$-translates of at most $`C_B^d`$ lines. In $`X_\omega`$ the projections of all translates of a fixed line lie on one line. For $`1\le U\le D`$, let $`V_{U,\omega}`$ be the span in $`X_\omega`$ of the projected rows with $`N\mathfrak n\le U`$ and let $`Q`$ be its orthogonal complement projection in $`X_\omega`$. Counting ideals as in GET2 gives
```math
 \dim V_{U,\omega}\le C_B^d U^{1+\eta_d},\qquad \eta_d=1/\log d.
 \tag{5}
```

For the trace estimate, write $`r`$ for one raw row in the Euclidean coordinates of LGM3 and $`\Pi_\omega`$ for the character projection. On each $`H`$-coset its projection has squared norm equal to the squared absolute character sum of the entries divided by $`|H|`$. Summing the cosets gives $`\|\Pi_\omega r\|_2^2\le\|r\|_1^2/|H|`$. LGM3 bounds $`\|r\|_1`$ by $`C_B^d\tau_F(\mathfrak n)`$. There are at most $`k|H|`$ pairs for this ideal. Multiplying by the probability conversion and the gamma weight LGM4, then summing the sheets and ideals, bounds the pure squared weights in any dyadic block $`Y\le N\mathfrak n<2Y`$ on a basis of $`X_\omega`$ by
```math
 C_B^d\Lambda_0
 \sum_{Y\le N\mathfrak n<2Y}\frac{\tau_F(\mathfrak n)^2}{(N\mathfrak n)^2}
 \le C_B^d\Lambda_0 Y^{-1+\eta_d}.                                \tag{6}
```
Bessel's inequality gives the same bound on any orthonormal subset. On a basis of the range of $`Q`$ the pure terms with $`N\mathfrak n\le U`$ vanish. Use the global EGM3 pairing on this basis, with $`M=\mathop{\mathrm{tr}}(QA_\omega Q)`$. Its other factor is the actual output, so HB3 gives its full block bound in terms of $`M`$. Inserting (6) in EGM6 and summing only $`2Y>U`$ as in GET3 gives the right-boundary bound $`C_B^d\sqrt{\Lambda_0 M/U}`$. The same reflection and three-lines argument gives this bound for $`M`$ at one. The calculation on a full basis uses every block and takes $`U=1`$ in the summation estimate. Therefore
```math
 \mathop{\mathrm{tr}} A_\omega\le C_B^d\Lambda_0,\qquad
 \mathop{\mathrm{tr}}(QA_\omega Q)\le C_B^d\Lambda_0/U.            \tag{7}
```
[Global pairing and reflection EGM3–EGM6](global-genus-mean-mass-from-eisenstein-unfolding.md#the-pairing-and-its-right-hand-line). [Tail summation and eigenvalue variational argument GET2–GET3](global-eigenvalue-tail-of-the-genus-mean.md#the-global-norm-on-the-unobserved-inputs).

Take $`U=(j/(2C_B^d))^{1/(1+\eta_d)}`$ for $`j\ge 2C_B^d`$, using the constant in (5). The packet size $`h\le D^{1/2+o_B(1)}`$ ensures $`U\le D`$. At most $`j/2`$ directions are retained, so the sum of eigenvalues after these directions is bounded by (7) and $`\lambda_j(A_\omega)\le 2C_B^d\Lambda_0/(jU)`$. For smaller $`j`$, enlarge the exponential constant in the trace bound. This gives the upper eigenvalue bound in (1). The vectors of $`X_\omega`$ supported on the single coset $`H`$ form a one-dimensional subspace. The exact first-frequency inequality $`A\succeq k\Lambda_0P_H`$ gives its lower Rayleigh bound $`k\Lambda_0`$. Thus retaining at most $`D^{\delta+o_B(1)}`$ explicit directions in each space leaves at most $`D^{-\delta+o_B(1)}`$ of its trace for fixed $`0<\delta<1`$. The full genus-mean norm is the maximum of the block norms. To prove the Salem gap one still needs an estimate on the absolute period scale that is effective as the degree varies. [Packet-size bound OA6](orthonormal-output-mass-and-the-quaternion-dimension.md). [First-frequency projection FSH1–FSH2](two-torsion-in-the-first-cusp-frequency.md).

## An explicit finite matrix for the top of each block

Write $`P_{\rm all}`$ for the positive Gram of every pure row on the unrestricted cusp strips with its full shape-two gamma weight. For $`g'=gbu_2`$ the uncompleted spherical Eisenstein series at two is $`E_0(2,g')=\sum_\ell H_\ell(g')^2`$, summed over rational lines. Absolute unfolding of this positive series gives
```math
 \langle P_{\rm all}\xi,\xi\rangle=
 hL\,16^{-d}D^{-2}\int |\mathcal B\xi(g)|^2 E_0(2,g')\,d\mu(g).
 \tag{8}
```
Indeed at the rational line in its chart the integrand is the square of the original weight-one binary form times the squared modulus of its weight-two inducing factor at one. Its phase has modulus one. Horizontal integration gives the pure squared coefficients at every positive frequency. The real integral is the unrestricted shape-two gamma weight, and the finite height gives the squared branch constant of EGM3. Tonelli justifies the line unfolding and LGM4 bounds the resulting positive sum. The same calculation (2) preserves this spherical factor and the binary factor transforms by (4) before multiplication. In particular $`P_{\rm all}`$ preserves the same character spaces. [Full pure Gram comparison (7)](global-period-energy-from-the-maximal-cusp-term.md). [Cross-weight normalization EGM3–EGM4](global-genus-mean-mass-from-eisenstein-unfolding.md#the-pairing-and-its-right-hand-line).

Let $`P_{\le U,\omega}`$ consist only of the projected pure rows with $`N\mathfrak n\le U`$ and those same weights. Its matrix can be formed by summing squared linear functionals on $`V_{U,\omega}`$. The absolute operator error from (7) of the full pure Gram comparison is at most $`\Lambda_0D^{-1/2+o_B(1)}`$, by EGM1. The positive tail of its compression to $`X_\omega`$ has trace at most $`C_B^d\Lambda_0 U^{-1+\eta_d}`$ by summing (6). The lower eigenvalue in (1) therefore gives, uniformly in $`\omega`$, for $`1\le U\le D`$,
```math
 \frac{|\lambda_1(A_\omega)-\lambda_1(P_{\le U,\omega})|}
      {\lambda_1(A_\omega)}
 \le D^{-1/2+o_B(1)}+C_B^d U^{-1+\eta_d}.                            \tag{9}
```
In particular the top of each block can be approximated to any fixed relative precision with at most $`\exp(O_B(d))`$ rows after projection and choice of one pair per ideal, allowing the implicit constant also to depend on the precision. To obtain that size choose $`U=\exp(c d)`$ with $`c`$ sufficiently large, use (5), and group all translated copies of each projected row by adding their known positive weights. Formula (9) applies also after taking the maximum over all characters. Determining that maximum with the exponential base required for the period bound remains open.
