# Brandt projectors in the principal Salem period adjoint

Let $`F`$ be a totally real Salem trace field of even degree $`d`$. Take the proper genus of a maximal order of the totally definite quaternion algebra split at all finite places. Write $`M=D_F^{3/2}\zeta_F(2)/(4\pi^2)^d`$ for the norm-one ideal-class mass and $`K_d=\max(60,16d^2)`$. Fix the principal binary label. Its scalar period adjoint has quaternion rank between $`2^{-d}M`$ and $`4K_dM`$. On each quaternion spinor label its image identifies with an explicit commutative algebra of exact-norm Brandt matrices. Every joint spectral projector of this algebra is attained on that label. In particular, for an arbitrary collar weight one can compute the optimal **relative** energy concentration by a matrix with at most $`2K_dM`$ rows. For filters on just one of the two quaternion ideal coordinates there is also a lower bound in terms of their ordinary mean. [Principal binary multiplication and the known dimension estimates OA1–OA5](orthonormal-output-mass-and-the-quaternion-dimension.md).

## Two ideal coordinates on a quaternion spinor label

Let $`H=\mathrm{SO}(B,N_B)`$, $`G=B^1`$ and $`C_0=\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2`$. Use the quaternion spinor label before quotienting by the primes in the relative different. In each $`b\in C_0`$ there is a base maximal order $`R`$. Conjugate the initial order at finite places by matrices whose determinant idele has ideal class $`b`$, using the split matrix model there. This conjugation has the required spinor norm, and the resulting local orders are the completions of one global order.

Put $`Y=G(F)\backslash G(\mathbb A_f)/\widehat R^1`$, let $`u_x`$ be the norm-one stabilizer order at $`x`$, and set $`\mu_x=1/(Mu_x)`$. The map
```math
 (x,y)\longmapsto M_{xy}=B\cap x\widehat R y^{-1}                 \tag{BP1}
```
surjects onto the proper records of label $`b`$ and pushes $`\mu\otimes\mu`$ to their conditional reciprocal-stabilizer probability. To see surjectivity, take the finite proper isometry relative to $`R`$. Its spinor idele has ideal a totally positive principal ideal times an ideal square. Cancel the principal factor by rational quaternion conjugation, using the reduced norm theorem. The remaining unit squareclasses at all finite places are spinor norms of integral conjugations, by local determinant surjectivity. The resulting isometry lifts to $`G(\mathbb A_f)^2`$ acting by left and inverse right multiplication. Local unit lifts can be taken in the integral spin group at almost all places. Rational and integral adjustments preserve the target record.

For the probability assertion use the usual compact adelic norm-one quotient, with the compact infinite factors removed. The quotient measure pushed through the spin covering and averaged on the right by the stabilizer of $`\widehat R`$ is the invariant quotient measure on this spinor label. More explicitly, the adelic spin image is normal, its product with the integral stabilizer is an open subgroup, and Haar measure on that product is obtained by integrating first on the spin image and then on the compact stabilizer. The spin covering has compact adelic kernel. Rational isometries in its finite-adelic image lift rationally since a totally positive element that is a square at every finite place is a global square. The extra rational cosets in the open subgroup have totally positive spinor class with even valuations, a finite group modulo squares by the ideal class and unit theorems. Passing through that finite quotient and normalizing preserves the pushforward probability. Double cosets for the compact level then have weight proportional to reciprocal stabilizer order. [The ideal-class mass BM2](brandt-mixing-for-realized-rank-one-returns.md#fixing-the-right-order). [The quaternion spinor label and conditional energy SCV4](spinor-component-energy-of-the-quaternion-period.md#a-bound-on-each-quaternion-spinor-label-before-joining-components).

## The algebra of all fractional norm rows

For $`\nu\gg0`$ in $`F`$ and a fractional ideal $`\mathfrak t`$ with $`\mathfrak n=\mathfrak t^2(\nu)`$ integral, take the row
```math
 r_{xy}(\nu,\mathfrak t)=\#\{v\in\mathfrak t^{-1}M_{xy}:N_B(v)=\nu\}.
```
Associate a matrix $`T(\nu,\mathfrak t)`$ on $`\ell^2(Y,\mu)`$ by $`T(x,y)=r_{xy}/u_y`$ in point coordinates. Its integral kernel for probability $`\mu`$ is $`M r_{xy}`$. Indeed take $`b_\nu\in B^\times(F)`$ of norm $`\nu`$. For $`h\in\mathfrak t^{-1}\widehat R`$ of determinant $`\nu`$ modulo right $`\widehat R^1`$, test whether $`[b_\nu^{-1}x h]=[y]`$. A successful coset contributes exactly $`u_y`$ rational vectors. The row sum is $`\sigma_1(\mathfrak n)`$ by local sublattice counting. Conjugating vectors exchanges $`x,y`$ since both have norm one, so these matrices are self-adjoint. The choice $`(1,O_F)`$ gives the identity matrix. [Exact determinant counting BM3](brandt-mixing-for-realized-rank-one-returns.md#the-exact-norm-brandt-correspondence).

For $`\mathfrak m=\mathfrak u^2(\eta)`$ the precise multiplication rule is
```math
 T(\nu,\mathfrak t)T(\eta,\mathfrak u)
 =\sum_{\mathfrak c\mid (\mathfrak n,\mathfrak m)}
       N\mathfrak c\ T(\nu\eta,\mathfrak t\mathfrak u\mathfrak c^{-1}).  \tag{BP2}
```
The left rational corrections in two steps multiply to a quaternion of norm $`\nu\eta`$. Its choice disappears in the left rational norm-one quotient. For the right factors choose local generators of the fractional ideals. At a split place with residue size $`q`$ the norm-$`\nu`$ cosets move a tree vertex by the sum $`P_e`$ of the spheres of radii $`e,e-2,\ldots`$, where $`e=v(\mathfrak n)`$. In a fixed homothety class there is a unique lattice of prescribed determinant ideal, and a fixed determinant element specifies its basis modulo $`\mathrm{SL}_2(O_v)`$. Two successive steps therefore count actual lattice chains by their homothety classes with the final exact determinant retained. From $`P_0=1`$, $`P_1=A`$ and $`P_{e+1}=A P_e-qP_{e-1}`$ for tree adjacency $`A`$, induction gives $`P_eP_f=\sum_{j=0}^{\min(e,f)}q^jP_{e+f-2j}`$. At that same final determinant, the $`j`$th term tightens the original product lattice by $`\mathfrak p^j`$. Taking all places gives BP2, including nonprincipal divisors. Keeping all fractional contents makes the linear span an algebra.

All these rows occur in the principal adjoint row space. On the finite chart $`m(t)`$ the actual quaternion seed is, up to a common scalar, the indicator of $`2\mathfrak t^{-1}\widehat M_i`$. Its coefficient at $`4\nu`$ recovers the row. The principal binary multiplier is nonzero, so an input annihilated by the product synthesis annihilates the quaternion theta on the connected archimedean chart and hence on every finite chart by strong approximation. Finite-dimensional duality gives row attainment. Conversely the Fourier expansion on the original chart uses just the integral norm rows and the constant. The constant is in the span of the positive-index rows: a positive parallel weight modular form whose positive coefficients vanish would be constant, and automorphy under a lower unipotent then makes it zero. Thus the restricted row space, with the fixed kernel identification above, is precisely the algebra in BP2. Global centering removes its constant kernel because the mean of every fractional row is $`\sigma_1(\mathfrak n)/M`$ both globally and conditionally on $`b`$. [Principal-slice recovery SCA1](shell-counts-in-the-centered-period-adjoint.md#recovering-the-shell-on-the-original-scalar-section). [Positive rows span all scalar evaluations](individual-collars-from-quaternion-fourier-coefficients.md#an-arithmetic-bound-for-the-unsmoothed-weighted-period).

## Attainable projectors and the two-component bound

The algebra is unital and its generators are commuting real self-adjoint matrices. It is the span of the orthogonal projectors $`P_\alpha`$ on its distinct simultaneous eigenspaces. Indeed a real linear combination of finitely many separating generators has different eigenvalues on those spaces, so interpolation gives each projector. Constants form one whole eigenspace with projector $`P_0`$. For an elementary check choose a nonzero integral vector in each $`M_{xy}`$ and add the finitely many corresponding norm operators. The sum has positive entries and constant row sum, hence its leading eigenvalue is simple. Every other projector therefore occurs as the restriction of an actual **centered** principal adjoint direction. On this label the restricted centered space has dimension at most $`|Y|-1`$.

For a global bound put $`\tau=[-(\lambda-\lambda^{-1})^2]\in C_0`$. The conditional squared norms on $`b`$ and $`b\tau`$ sum to twice the global squared norm by SCV4, for every vector in the whole row space. Thus restriction to these two labels is injective, also when they coincide. Since $`u_y\le2K_d`$ and $`\sum_y u_y^{-1}=M`$, the global rank bound is
```math
 2^{-d}M\ \le\ \mathop{\rm rank}\mathcal T_1\ \le\ 4K_dM,             \tag{BP3}
```
where $`\mathcal T_1`$ is principal-slice synthesis. If $`\tau=1`$ the upper bound improves to $`2K_dM`$. The lower estimate follows from the norm-one matrices of OA1 with the fixed principal binary multiplier. OA5 already gives the discriminant exponent $`3/2`$ for the larger joint output. BP3 supplies an explicit degree-polynomial factor times the mass for this slice. For any nonnegative weight $`W`$ on actual records the largest eigenvalue of $`\mathcal T_{1,\mathrm{c}}D_W\mathcal T_{1,\mathrm{c}}^*`$ is at least its trace divided by $`4K_dM`$, since multiplication by $`W`$ cannot raise the output rank. [Ordinary quaternion stabilizer bound QRC1](ordinary-counts-and-stabilizers-of-quaternion-records.md). [Unweighted principal covariance and its trace](quaternion-class-covariance.md).

## A lower comparison for every weight on an actual shell

Fix $`b`$ and use its conditional probability. For one fractional norm row $`n_i`$ put $`A=N\mathfrak n`$, $`v=\sigma_1(\mathfrak n)`$ and $`p_i=n_i-v/M`$. Suppose $`v<2M`$. This actual centered principal adjoint direction has positive variance since its mean is strictly between zero and two while its values before centering are even nonnegative integers. For **every** nonnegative weight $`W_i`$ on the physical records, including the characteristic function of any subset of one shell's incident targets, one has
```math
 \frac{\mathbb E_b[W|p|^2]}{\mathbb E_b |p|^2}
 \ \ge\ \left(1-\frac{v}{2M}\right)^2
      \frac{v}{K_d A\,\tau_F(\mathfrak n)^2}
      \frac{\mathbb E_b[W n]}{\mathbb E_b n}.                         \tag{BP4}
```
Here $`\tau_F`$ is the ideal divisor count. Indeed on a represented record $`(n-v/M)^2\ge2(1-v/(2M))^2 n`$, by the involution sending a nonzero vector to its negative. At an unrepresented record the right side is zero. Under BP1 the variance is $`M^{-2}\|T-vP_0\|_{\rm HS}^2`$. On the mean-zero space the norm of $`T`$ is at most $`\sqrt A\,\tau_F(\mathfrak n)`$: the local sphere polynomial in BP2 has this bound on the tempered spectrum and the rational conjugation of BM3 is unitary. The fractional local scaling changes only the local exponent to $`v_{\mathfrak p}(\mathfrak n)`$, preserving this argument even for nonprincipal contents. Consequently the variance is at most $`(|Y|-1)A\tau_F(\mathfrak n)^2/M^2`$, whereas $`\mathbb E_b n=v/M`$. Substitution proves BP4. The same bound holds globally or on any union of quaternion spinor labels, by the common first moment, the pointwise lower estimate and the uniform variance bound. If $`v\le M`$ and $`A\le D_F^{C}`$ for fixed $`C`$, the multiplicative loss is at most $`4K_d\tau_F(\mathfrak n)^2`$, which is at most exponential in $`d`$ in the bounded Salem family. [Tempered exact-norm estimate BM4](brandt-mixing-for-realized-rank-one-returns.md#tempered-spectrum-and-the-local-norm). [Divisor estimate at polynomial norm](second-moment-of-realized-rank-one-returns.md).

For a unit-marked shell with $`\nu=(\lambda-\lambda^{-1})^2 k(k+1)`$ and the fractional content of UT2, $`n_i`$ counts distinct incoming feet with their actual multiplicities. Thus the last ratio in BP4 is the mean weight at the target of a random foot, counting target records with their proper mass. BP4 compares this measurable endpoint distribution with a single realized centered adjoint, for weights varying even within the incident set. It leaves the size of that endpoint mean open when $`W`$ selects large collars. At full level an incident target at height $`H`$ has individual radius at most $`\mathop{\rm arcosh}H`$. [Arithmetic shell UT2](saturated-unit-orthogonal-perpendiculars.md). [Individual doubling bound](individual-collars-from-quaternion-fourier-coefficients.md#doubling-any-perpendicular).

There is an exact special case including nontrivial squareclasses. If $`\mathfrak t^2(\nu)=O_F`$, the row sum is one and $`T`$ permutes $`Y`$. It is self-adjoint, so its permutation $`\sigma`$ is a measure-preserving involution. BP2 also gives $`T^2=I`$ by central rescaling. The probability kernel of $`T-P_0`$ has value $`1/\mu_x-1`$ at $`(x,\sigma x)`$ and value $`-1`$ elsewhere. For $`N=|Y|>1`$, its conditional relative energy at arbitrary nonnegative $`W=W(x,y)`$ is exactly
```math
 \frac{\sum_x(1-\mu_x)^2 W(x,\sigma x)
          +\sum_{y\ne\sigma x}\mu_x\mu_y W(x,y)}{N-1}.               \tag{BP5}
```
This gives nearly the ordinary mean of the collar weights along each such permutation graph as a lower bound when $`M`$ is large. For the identity graph every lattice $`M_{xx}`$ represents one, and the explicit dyadic return bounds its individual collar. In particular for $`W=\mathbf1_{\rho>m\log\lambda}`$, with $`\lambda^{2m}\equiv1\bmod 2O_E`$, the entire first sum in BP5 vanishes for this graph. Even a lower bound on the *number* of large collars somewhere on the label does not put them on this arithmetic graph. [The principal norm-one return ER1](explicit-returns-of-the-principal-salem-axis.md#the-integral-isometry).

## The exact finite comparison for general collars

On the same label write $`k_\alpha(x,y)`$ for the probability kernel of $`P_\alpha`$, and $`m_\alpha=\mathop{\rm rank}P_\alpha`$. On a nonzero centered slice the maximum of $`\mathbb E_b[W|p|^2]/\mathbb E_b|p|^2`$ over **actual** centered principal adjoints is the largest eigenvalue of the matrix with entries
```math
 \frac{\sum_{x,y}\mu_x\mu_y W(x,y)
                 \overline{k_\alpha(x,y)}k_\beta(x,y)}
      {\sqrt{m_\alpha m_\beta}},\qquad \alpha,\beta\ne0.             \tag{BP6}
```
For a physical assignment pull $`W`$ back by BP1. The Hilbert–Schmidt inner products of the projectors are zero for distinct indices and $`m_\alpha`$ for equal indices, and their linear combinations exhaust the slice. For $`W(x,y)=w(x)`$ the matrix is diagonal by idempotence and orthogonality. Thus the maximum is exactly $`\max_{\alpha\ne0}\mathop{\rm tr}(D_wP_\alpha)/m_\alpha`$. The rank-weighted average gives the unconditional lower bound
```math
        \frac{\sum_x w(x)-\sum_x\mu_x w(x)}{|Y|-1}.                   \tag{BP7}
```
The unit kernel $`I-P_0`$ itself realizes this average simultaneously for every one-coordinate filter. The same statements hold in the other coordinate. In particular BP7 can use $`w(y)=\min_x W(x,y)`$ for arbitrary physical weights. At collar cutoffs where the unit graph is excluded this lower envelope is zero on every coordinate.

## Which records can any degree-one row detect?

Let $`R_x=B\cap x\widehat R x^{-1}`$ be the left order of the right ideal represented by $`x`$. In BP1 the left and right orders of $`M_{xy}`$ are respectively $`R_x,R_y`$. Write $`S`$ for the physical event that these orders are rationally conjugate. The permutations from **all** effective unit ideals form a finite group $`\Gamma`$ by BP2. Its orbit through $`x`$ consists exactly of the $`y`$ for which $`(x,y)\in S`$. Indeed a degree-one representation gives a rational quaternion $`b`$ for which $`x^{-1}by`$ is a scalar fractional ideal times a local order unit everywhere. It conjugates the two orders. Conversely if $`bR_yb^{-1}=R_x`$, then $`x^{-1}by`$ normalizes $`\widehat R`$. The normalizer at a split finite place is $`F_v^\times R_v^\times`$, since an order stabilizes its unique vertex in the lattice tree. Choose the fractional ideal $`\mathfrak t`$ cancelling all these scalar valuations. Then $`b\in\mathfrak t^{-1}M_{xy}`$ and $`\mathfrak t^2(N_B b)=O_F`$, as required.

Averaging the first sum in BP5 over this group makes $`\sigma x`$ uniform on $`\Gamma x`$. Thus, for every actual nonnegative collar weight $`W`$ and $`N=|Y|>1`$, there is a **single** centered degree-one principal adjoint whose relative squared energy on this spinor label is at least
```math
  (1-\max_x\mu_x)^2\frac{N}{N-1}\,
  \frac1N\sum_x\frac1{|\Gamma x|}\sum_{y\in\Gamma x}W(x,y).           \tag{BP8}
```
This compares with the ordinary mean obtained by choosing the first ideal uniformly, then choosing the second uniformly among ideals of its order type. It costs no factor for the number of squareclasses.

There is a joint converse. Let $`s_b=\Pr_b(S)`$. Scaling by a central rational identifies the same norm label modulo $`F^{\times2}`$ when the effective ideal is one. The group of totally positive squareclasses with even valuations maps to $`\mathrm{Cl}(F)[2]`$ by taking the square root of the principal ideal. Its kernel comes from totally positive units modulo unit squares, of order at most $`2^d`$. Every orbit thus has size at most $`2^d|\mathrm{Cl}(F)[2]|`$, and every atom of $`\mu`$ has mass at most $`1/(2M)`$. For every centered linear combination $`p`$ of degree-one rows,
```math
 \mathbb E_b[|p|^2\mathbf1_{S^c}]\le s_b\mathbb E_b|p|^2,\qquad
 s_b\le \frac{2^{d-1}|\mathrm{Cl}(F)[2]|}{M}.                          \tag{BP9}
```
In fact all uncentered rows vanish off $`S`$, and $`p`$ has conditional mean zero. Its constant value $`c`$ off $`S`$ satisfies $`|c|^2(1-s_b)^2\le s_b\mathbb E_b[|p|^2\mathbf1_S]`$ by Cauchy–Schwarz, which gives BP9 including its endpoint cases. Along growing root discriminants the rightmost bound is $`D_F^{-1+o(1)}`$. Indeed Minkowski gives an integral ideal of norm at most $`\sqrt{D_F}`$ in each ordinary class, and for every fixed $`\epsilon>0`$ their count is at most $`D_F^{(1+\epsilon)/2}\zeta(1+\epsilon)^d`$. Hence $`h_F\le D_F^{1/2+o(1)}`$ while $`M=D_F^{3/2+o(1)}`$. The physical records missed by every unit-effective norm have nearly full probability and carry at most this small fraction of the energy of their whole centered span.

There is also one explicit choice independent of the collar assignment. Average the norm matrices over the finite group of all totally positive squareclasses with even valuations and subtract $`P_0`$. Choose the corresponding global centered fractional row and multiply by $`M`$ to put it in probability-kernel normalization. On every spinor label at once the resulting kernel is
```math
      p(x,y)=\frac{\mathbf1_{y\in\Gamma x}}{\mu(\Gamma x)}-1 .          \tag{BP10}
```
The group average is the orthogonal projection onto functions constant on each orbit. Its kernel has the displayed expression, since the invariant measure is constant on the finite orbit. For the orbits $`O_1,\ldots,O_j`$ of one label set $`t_i=\mu(O_i)`$ and write $`W_{ii}`$ for the average over two independent points of $`O_i`$. The exact conditional weighted numerator and unweighted denominator are
```math
 \mathbb E_b[W|p|^2]=\sum_{i=1}^j(1-t_i)^2 W_{ii}
                      +\mathbb E_b[W\mathbf1_{S^c}],\qquad
 \mathbb E_b|p|^2=j-1.                                                  \tag{BP11}
```
Thus the same actual centered adjoint samples the ordinary same-type averages with essentially equal weights **by type**, uniformly over all choices of $`W`$, as soon as $`\max_i t_i\le 2^{d-1}|\mathrm{Cl}(F)[2]|/M=o(1)`$. For the global ratio sum the numerators and denominators in BP11 over the quaternion spinor labels, which are equiprobable. The chart rows used in this average are the same on all labels. If there is only one type on a label its two contributions vanish; a positive global denominator is necessary for the ratio. This occurs throughout the stated growing-root-discriminant regime.

These are relative comparisons on the principal slice. Recovering a direction in that slice may require a large Hilbert norm for the output realizing it. The absolute test for the Salem gap still needs control of that inverse cost and sufficient physical collar weight. [Exact inverse cost for a prescribed slice](shell-counts-in-the-centered-period-adjoint.md#cost-of-realizing-a-prescribed-slice). [Weighted absolute period criterion CTP2](the-centered-period-on-large-disjoint-geodesic-tubes.md#reduction-to-one-radius-and-a-set-of-separated-geodesics).
