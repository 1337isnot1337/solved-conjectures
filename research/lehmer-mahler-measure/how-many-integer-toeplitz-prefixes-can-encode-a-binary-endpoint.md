# How many integer Toeplitz prefixes can encode a binary endpoint?

Let $`\mathcal F_N(M)`$ consist of real integer vectors $`u_0,\ldots,u_{N-1}`$ of the form $`u_j=\int e^{ij\theta}\,d\mu(\theta)`$ for a complex circle measure of total variation at most $`M`$. In $`\mathcal P_N(M)`$ the measure is positive. Equivalently $`u_0\le M`$ and $`(u_{|i-j|})_{0\le i,j<N}`$ is positive semidefinite. For this equivalence the equal Gram matrices of the first and last $`N-1`$ Gram vectors give an isometry from the first list to the second. Extend it to a unitary on the full span and take its spectral measure at the first vector. The zero matrix is included.

At mass $`o(\sqrt N)`$ even $`\mathcal F_N(M)`$ has subexponential cardinality. At mass $`C\sqrt N`$ exponentially many positive prefixes have a common even zeroth moment and remaining entries in $`\{-1,0,1\}`$. Through half the degree, the same prefixes occur on every reciprocal unit as initial moments of integral symmetric recurrences. Exact encoding of finite-field binary endpoints imposes a further constraint: rational positive Toeplitz forms detect precisely the cyclotomic part common to the observed signed collisions.

## A finite entropy bound

For $`N\ge1`$, $`M\ge0`$, $`0<\delta\le1/2`$ and $`k=\max(1,\lceil72M^2/\delta\rceil)`$,

```math
 \ln|\mathcal F_N(M)|\le\ln\binom{16N+k}{k}+N\delta[\ln(2/\delta)+2].       \tag{1}
```

Normalize Haar measure to one. Write $`F_b(\phi)=b^{-1}|\sum_{j=0}^{b-1}e^{ij\phi}|^2`$ and $`V=2F_{2N}-F_N`$. Its Fourier coefficients equal one for $`|j|<N`$ and zero for $`|j|\ge2N`$. At the $`4N`$ grid points $`\theta_l=2\pi l/(4N)`$, discrete orthogonality gives

```math
 e^{ij\theta}=\frac1{4N}\sum_l V(\theta-\theta_l)e^{ij\theta_l}
                    \qquad (|j|\lt N).
```

The absolute grid coefficients sum to at most three because each translated nonnegative Fejér kernel has grid mean one. Integration gives $`u_j=\sum_l a_l e^{ij\theta_l}`$, $`\sum_l|a_l|\le3M`$. Taking real parts places $`u`$ in $`3\sqrt2 M`$ times the convex hull of zero and the $`16N`$ signed cosine and sine vectors of this grid, indexed by $`0\le j<N`$. The real and imaginary absolute parts of each $`a_l`$ sum to at most $`\sqrt2|a_l|`$. [Discrete de la Vallée Poussin sampling](https://arxiv.org/abs/2201.00415).

In normalized Euclidean norm $`\|v\|^2=N^{-1}\sum_j|v_j|^2`$ each dictionary vector has norm at most one. Sample $`k`$ independent vectors from a convex representation and multiply their mean by $`3\sqrt2M`$. The expected squared error is at most $`18M^2/k`$. Some sample $`y`$ attains this bound and only the multiset matters, giving at most $`\binom{16N+k}{k}`$ choices. Coordinatewise nearest-integer rounding satisfies $`\|u-\mathrm{round}(y)\|\le2\|u-y\|`$ because $`u`$ is integral. The integer residual has unnormalized squared norm at most $`N\delta`$. Its possible values number at most $`e^{tN\delta}(\sum_{b\in\mathbb Z}e^{-tb^2})^N`$. At $`t=\ln(2/\delta)`$ the one-dimensional sum is at most $`1+2\delta`$ by the geometric series. This proves (1), including $`M=0`$, when only the zero vector occurs. If $`M^2=o(N)`$, choose $`\delta\to0`$ with $`M^2/(N\delta)\to0`$. Then $`k=o(N)`$ and $`\ln\binom{16N+k}{k}\le k\ln[e(16N+k)/k]=o(N)`$. The sampling step is the classical empirical method of Maurey. [Barron, Lemma 1](https://pages.cs.wisc.edu/~brecht/cs838docs/93.Barron.Universal.pdf).

For positive integer moments there is a sharper bound. At a positive-definite prefix the Schur complement gives a real predictor $`s_j`$ for the next moment, prediction variance $`\rho_j>0`$, and the update $`\rho_{j+1}=\rho_j-(u_j-s_j)^2/\rho_j`$, starting at $`\rho_1=u_0`$. These are the ordinary moment coordinates; the factor two in the divided-difference coordinates of the prediction proof is absent. Consequently $`\sum_j(u_j-s_j)^2\le u_0^2`$ up to and including the first singular step. Thereafter the circle measure and any further moments are uniquely determined by the earlier prefix. This follows by evaluating a nonzero polynomial from the first Gram nullspace and inverting the Vandermonde matrix on its circle zeros. [Schur complement and prediction error](the-maximum-length-and-number-of-integral-interlacing-prefixes.md#exact-prediction-budget).

Record the integer $`b_j=u_j-\mathrm{round}(s_j)`$ up to first singularity, with a fixed tie rule, and record zeros afterwards. Given $`u_0`$, reconstruction is deterministic: at each step the preceding moments give the predictor or already determine the singular tail. Since $`|b_j|\le2|u_j-s_j|`$, for every $`t>0`$ this gives

```math
 |\mathcal P_N(M)|\le(1+\lfloor M\rfloor)e^{4tM^2}
         \left(\sum_{b\in\mathbb Z}e^{-tb^2}\right)^{N-1}.              \tag{1a}
```

For $`1\le M^2\le N/2`$ take $`t=\ln(N/M^2)`$. The resulting logarithmic upper bound is $`O(\ln(2+M)+M^2[1+\ln(N/M^2)])`$. Thus every fixed mass allows only polynomially many positive integer prefixes. When $`M<1`$ the zeroth moment is zero and only the zero prefix is possible.

## Positive prefixes at the threshold

Take $`N\ge2`$, independent uniform signs $`e_1,\ldots,e_{N-1}`$ and $`g_e(\theta)=2\sum_{j=1}^{N-1}e_j\cos(j\theta)`$. On the grid of $`16N`$ equidistant angles, round each $`g_e(\theta)/(T\sqrt N)`$ to the nearest integer. The entropy of one rounded value $`B`$ tends to zero as the absolute constant $`T`$ grows, uniformly in the angle and $`N`$. Indeed for integers $`r\ge1`$ the exponential-moment bound for signs gives $`\Pr(|B|\ge r)\le2\exp[-T^2(r-1/2)^2/8]`$, so $`\mathbb E|B|\ll e^{-T^2/32}`$ for $`T\ge4`$. Comparing the law of $`B`$ with the probability proportional to $`e^{-b|j|}`$ gives $`H(B)\le b\mathbb E|B|+\ln\sum_j e^{-b|j|}`$. Take $`b=T^2/64`$ and choose a fixed $`T`$ so large that $`H(B)<(\ln2)/64`$.

Subadditivity bounds the entropy of the grid record by $`N(\ln2)/4`$. Some record has at least $`2^{N-1-N/4}`$ sign words because the conditional distribution is uniform on each fiber. Fix one word $`e^0`$ there. For the words in that fiber the differences $`v_j=(e_j-e^0_j)/2`$ give distinct ternary vectors, and $`g_v=(g_e-g_{e^0})/2`$ has absolute value at most $`T\sqrt N/2`$ on the grid. Bernstein's trigonometric inequality gives $`\|g_v'\|_\infty\le (N-1)\|g_v\|_\infty`$. The distance to a grid point is at most $`\pi/(16N)`$, hence $`\|g_v\|_\infty<T\sqrt N`$. The positive densities $`2\lceil T\sqrt N\rceil+g_v`$ have the same even integer mass and Fourier moments $`v_1,\ldots,v_{N-1}`$. This proof uses the entropy argument for partial colorings. [Spencer's discrepancy method and many-coloring estimates](https://arxiv.org/abs/2408.13756).

For each fixed $`b>0`$, mass at most $`b\sqrt N`$ permits $`\exp(c_bN)`$ positive prefixes at all sufficiently large $`N`$. Use the construction at length $`N'=\lfloor\min(1,(b/(4T))^2)N\rfloor`$ and append zero Fourier coefficients of the same trigonometric densities. Consequently $`\ln|\mathcal P_N(M_N)|/N\to0`$ if and only if $`M_N/\sqrt N\to0`$ for any nonnegative mass budgets.

## An extension bound for integer Fourier coefficients on an interval

Write $`\widehat\mu(j)=\int e^{-ij\theta}\,d\mu(\theta)`$ for a complex measure on the circle, with normalized Haar measure. An arithmetic coset in $`\mathbb Z`$ is either a class modulo a positive integer or a singleton. Signed sums count repetitions with their multiplicities.

**For each $`M\ge1`$ there are $`\delta(M)>0`$ and an integer $`F(M)<\infty`$ such that the following holds for every integer $`N\ge0`$.** If $`\|\mu\|\le M`$ and $`\mathrm{dist}(\widehat\mu(j),\mathbb Z)\le\delta(M)`$ for all $`|j|\le N`$, the nearest integers on the whole closed interval $`[-N,N]`$ agree with a sum of at most $`F(M)`$ signed arithmetic-coset indicators. We take $`\delta(M)\le1/4`$, so those integers are unique. The approximating Fourier coefficients can be complex. The cosets in the conclusion are defined on all of $`\mathbb Z`$. Only the observed interval needs to satisfy the approximation hypothesis.

On a finite abelian group with approximation on the whole group, Sanders's quantitative idempotent theorem bounds the coset complexity of the integer part using an explicit tolerance in terms of its Fourier algebra norm. The interval theorem below uses compactness for its central interval and a finite cutoff for the two ends. [Sanders, Theorem 10.1](https://arxiv.org/pdf/1610.07092).

### Rounding in the central interval

There exist integers $`C\ge2`$, $`s\ge1`$ and $`0<\delta_0\le1/4`$, depending only on $`M`$, such that at most $`s`$ signed cosets suffice on $`[-b,b]`$ with $`b=\lfloor N/C\rfloor`$ whenever the errors are at most $`\delta_0`$ throughout $`[-N,N]`$. To see this, assume the contrary, choose counterexamples with $`C=s=l`$, $`\delta_0=1/l`$, and let $`l\ge4`$ tend to infinity. Denote the interval radius by $`N_l`$, its central radius by $`b_l`$, and the rounded integer data by $`g_l`$, extended by zero beyond the interval. At most $`(2b_l+1)\lceil M+1\rceil`$ signed singletons would suffice on $`[-b_l,b_l]`$, so $`b_l\to\infty`$. For every fixed integer $`R`$, $`[-Rb_l,Rb_l]\subset[-N_l,N_l]`$ for all $`l\ge R`$.

Take a nonprincipal ultrafilter, call a set of indices large if it belongs to the ultrafilter, and let $`\Gamma`$ be the discrete abelian group of integer sequences satisfying $`|j_l|\le Rb_l`$ on a large set for some ordinary $`R`$, modulo agreement on a large set. For every $`j=[j_l]`$ the ultralimit $`f(j)=\lim_{\mathcal U}\widehat\mu_l(j_l)`$ is the unique integer to which $`g_l(j_l)`$ is equal on a large set. This uses both the uniform bound and $`1/l\to0`$. The function $`f`$ belongs to $`B(\Gamma)`$. For each of the four positive measure families in the Jordan decompositions of the real and imaginary parts, the ultralimit of Fourier coefficients is positive definite, by the Gram inequality on finite tuples. Bochner's theorem applies on $`\Gamma`$; taking the linear combination gives the claim.

By polynomial interpolation, each level indicator of the finite-image $`f`$ is in $`B(\Gamma)`$. Cohen's idempotent theorem places its level sets in the coset ring. Schreiber's Lemma 1.2 represents such a set using cosets each of which is itself a finite Boolean combination of translates of that set. Inclusion–exclusion then expresses $`f`$ as a fixed finite signed sum of cosets, each definable by a Boolean formula on translates of its level sets. Intersections entering the expansion are again cosets or empty, with the same definability. [Cohen's idempotent theorem](https://doi.org/10.2307/2372731). [Schreiber, §1.2](https://msp.org/pjm/1970/32-3/pjm-v32-n3-p24-s.pdf).

For a constituent $`x+H`$, translate its formula to a formula for $`H`$. Represent all parameters by sequences of size $`O_{\mathcal U}(b_l)`$ and evaluate that formula on the rounded data $`g_l`$ in each coordinate. The resulting sets $`H_l`$ contain zero and are closed under subtraction whenever both operands and their difference stay in $`[-Rb_l,Rb_l]`$, on a large set for each fixed $`R`$. A sequence of failures in this box would violate the subgroup law in $`H`$. If $`H=\{0\}`$, the same argument gives equality with $`\{0\}`$ throughout each fixed box on a large set. Otherwise a positive member of $`H`$ is represented inside $`C_H b_l`$ on a large set. Choose the first positive element $`q_l`$ of $`H_l`$ up to $`C_H b_l`$ there. For $`R\ge C_H`$, subtraction gives both signs, all integer multiples of $`q_l`$ in the box, and the remainder modulo $`q_l`$ of every positive member of $`H_l`$ there. The remainder must be zero. Thus $`H_l`$ agrees throughout the box with $`q_l\mathbb Z`$ on a large set. Choose the fixed box large enough to absorb $`x_l`$ in transferring this assertion to $`x+H`$ on $`[-b_l,b_l]`$. One more counterexample selection shows the signed sum agrees everywhere in this last interval with $`g_l`$ on a large set. This contradicts the number $`l`$ in the chosen counterexamples.

Each global coset indicator obtained on this central interval is the transform of a modulated Haar probability: use the $`q`$th roots of unity for the class modulo $`q`$, or the whole circle for a singleton. Thus their signed sum is $`\widehat\sigma`$ with $`\|\sigma\|\le s`$. Write $`\lambda=\mu-\sigma`$. Its coefficients have modulus at most $`\delta`$ on $`[-b,b]`$, where $`\delta\le\delta_0`$ denotes the uniform approximation error, and are within $`\delta`$ of integers on $`[-N,N]`$.

### A binary-sum filter for the ordered Fourier inequality

Let $`Q`$ be an ordinary analytic trigonometric polynomial on the circle, with $`\|Q\|_1\le B`$. Suppose $`1\le n_1<\cdots<n_L`$ have $`|\widehat Q(n_i)|\ge a>0`$ and that $`|\widehat Q(n)|\le\epsilon`$ for every other $`0\le n\le n_L`$. There is no hypothesis above $`n_L`$. If $`Y`$ denotes the number of distinct binary subset sums of $`n_1,\ldots,n_L`$ in $`\mathbb Z`$, then
```math
 \frac a2 \sum_{i=1}^L\frac1i\ \le\ C_0\,(B+\epsilon Y),                       \tag{1b}
```
where $`C_0`$ is the absolute constant in the ordered McGehee–Pigno–Smith inequality.

Let $`\rho`$ be the probability distribution of the fair binary sum of the marked indices, and put $`w(t)=\sum_x\sqrt{\rho(x)\rho(x+t)}`$. These are the Fourier coefficients of the positive probability $`|\sum_x\sqrt{\rho(x)}e^{ix\theta}|^2\,d\theta/(2\pi)`$. If $`\rho_i`$ omits bit $`i`$, then $`\rho(x)`$ and $`\rho(x+n_i)`$ are both at least $`\rho_i(x)/2`$. Consequently $`w(n_i)\ge1/2`$ for every $`i`$. Also $`w\ge0`$ and $`\sum_t w(t)=(\sum_x\sqrt{\rho(x)})^2\le Y`$ by Cauchy–Schwarz.

Convolve $`Q`$ with this probability and delete the Fourier terms at the unmarked sites between $`0`$ and $`n_L`$. Convolution has $`L^1`$ cost at most $`B`$, and the deleted terms have total absolute coefficient sum at most $`\epsilon Y`$. The remaining analytic polynomial has the marked frequencies as its first $`L`$ nonzero frequencies, with coefficient moduli at least $`a/2`$. Apply the ordered McGehee–Pigno–Smith inequality to the increasing list of *all* its nonzero frequencies. The first $`L`$ terms alone give (1b). [McGehee, Pigno and Smith, Theorem 1](https://annals.math.princeton.edu/1981/113-3/p09).

### The complete rounded interval

For $`N=0`$ the central representation suffices. For $`N\ge1`$ form the discrete convolution and associated trigonometric kernel
```math
 v=(b+1)^{-1}1_{[b+1,N+b]}*1_{[-b,0]},\qquad V(\theta)=\sum_n v(n)e^{in\theta}.
```
We have $`0\le v\le1`$, support $`[1,N+b]`$, and $`v=1`$ on $`[b+1,N]`$, including $`b=0`$. Cauchy–Schwarz and Parseval on the two interval sums give $`\|V\|_1\le\sqrt{N/(b+1)}\le\sqrt C`$. Consequently $`Q=V*\lambda`$ on the circle is an analytic polynomial of norm at most $`B=\sqrt C(M+s)`$. Coefficients below or at $`b`$ have modulus at most $`\delta`$. On $`[b+1,N]`$ they are exactly the residual coefficients of $`\lambda`$.

Choose an integer $`L`$ with $`\sum_{i=1}^L 1/i>4C_0(B+1)`$ and put $`\delta(M)=\min(\delta_0,1/4,2^{-L})`$. If the rounded residual has at least $`L`$ nonzero positive sites, take its first $`L`$ as the marks in (1b). Each marked coefficient has modulus at least $`1-\delta(M)\ge1/2`$, every unmarked predecessor has modulus at most $`\delta(M)`$, and $`Y\le2^L`$. This contradicts the choice of $`L`$. Reflecting the measure yields the same bound on the negative side. Each of the at most $`2(L-1)`$ residual sites costs at most $`\lceil M+s+1\rceil`$ signed singletons for its integer correction. Thus one may take
```math
                  F(M)=s+2(L-1)\lceil M+s+1\rceil .
```
The error threshold and complexity are uniform in $`N`$. The argument never pays the norm of a coefficientwise rounding error over a length-$`N`$ interval.

### Reading the binary support in a finite cyclic group

If $`n_L<p`$, (1b) also holds with $`Y=|\{\sum b_i n_i\pmod p:b_i\in\{0,1\}\}|`$ for the same ordinary analytic polynomial $`Q`$. Form $`\rho,w`$ on the cyclic group instead. Finite Fourier inversion realizes $`w`$ as the transform of a positive probability on the $`p`$th roots of unity, with $`w(n_i)\ge1/2`$ and sum over one period at most $`Y`$. The sites $`0,\ldots,n_L`$ are incongruent, hence their total deletion cost is still at most $`\epsilon Y`$. The resulting convolution and deletion again produce an ordinary analytic polynomial on the circle, to which the ordered inequality applies.

For a cyclic Fourier observation, let $`f`$ be the transform of a measure of norm at most $`M`$ on the $`p`$th roots and fix $`0\le b<N<p`$. If some positive representatives $`n_i\in[b+1,N]`$ give $`|f(n_i)|\ge a`$, and $`|f(n)|\le\epsilon`$ at every unmarked $`1\le n\le n_L`$, use the preceding interval kernel and put $`Q=V*\mu`$. Then (1b) holds with $`B=M\sqrt{N/(b+1)}`$ and the original modular binary support. The marks may be representatives of distinct powers of the original multiplier. The conclusion here requires the stated low-norm observation and its unmarked-frequency estimates.

### Toeplitz matrices and the interlacing moments

An integral positive semidefinite Toeplitz matrix has the required extension by a positive measure of mass its diagonal. Realize it by Gram vectors and extend the isometry shifting their initial segment to their terminal segment to a unitary on the joint span. Its spectral measure at the first vector represents the specified moments.

For an integral interlacing prefix at level $`k`$, the second differences on $`[-m,m]`$ satisfy $`r_j=2a\cosh(jh)+\widehat\nu(j)`$, $`\nu\ge0`$, $`\|\nu\|=2(k-a)`$. The finite curvature estimate gives $`a e^{mh}\le e^{C_k}`$ for all sufficiently small $`h`$, uniformly over the given prefix. With $`P_{e^{-h}}`$ the Poisson probability on the circle, the real measure $`d\psi=e^{mh}\cos(m\theta)\,dP_{e^{-h}}(\theta)`$ satisfies
```math
 \widehat\psi(j)=\tfrac12e^{mh}(e^{-h|j-m|}+e^{-h|j+m|})=\cosh(jh)
 \qquad(|j|\le m),\qquad \|\psi\|\le e^{mh}.
```
Thus the complete finite sequence $`r_j`$ agrees exactly with at most $`F(2k+2e^{C_k})`$ signed arithmetic cosets, by applying the theorem to $`\nu+2a\psi`$. This includes both terminal second differences. The constant is uniform in $`h,m`$ at fixed $`k`$. [Finite curvature estimate](the-maximum-length-and-number-of-integral-interlacing-prefixes.md#the-finite-fourier-obstruction-at-every-leading-coefficient).

### Related results

Svensson and Yamaguchi prove integer Fourier–Stieltjes extension theorems for convex domains and their inverse images. Yamaguchi's Corollary 3.2 gives existence of an integer-valued extension. On each fixed finite integer interval existence alone also follows by singleton interpolation. The bound proved above depends only on the norm of the given interpolant. Green and Sanders give explicit bounds for functions already integer-valued on the entire dual group. [Svensson](https://www.mscand.dk/article/view/11798). [Yamaguchi, Corollary 3.2](https://www.mscand.dk/article/download/12045/10061/31000#page=7). [Green and Sanders](https://annals.math.princeton.edu/2008/168-3/p09).

Klemes's Lemmas 2 and 5 use ordered McGehee–Pigno–Smith tests to compare support counts in intervals for Hardy-space multipliers. The endpoint step above uses this localization principle after finding a central interval of exact agreement. Goh and Hatami study bounded Schur multiplier norm for unrestricted Boolean matrices, with a conjecture about signed sums of block matrices. The hypotheses used here are bounded Fourier–Stieltjes interpolation norm and integral data throughout an interval. [Klemes, Part I, Lemmas 2 and 5](https://thesis.caltech.edu/11349/1/Klemes_I_1985.pdf). [Goh and Hatami](https://doi.org/10.1093/imrn/rnaf356).

### A finite test for periodicity of an active recurrence

Let $`S`$ denote forward shift, and let $`v:\mathbb Z\to\mathbb C`$ satisfy $`P(S)v=0`$ for a polynomial of degree $`d\ge1`$ with $`P(0)\ne0`$. Suppose that, on $`L`$ consecutive sites, $`v`$ agrees with a sum of at most $`s\ge1`$ signed arithmetic-coset indicators. With $`A=8(s+1)^2`$, the following length suffices:
```math
                    L\ge A^{s+1}d .
```
Then $`v`$ agrees on all of $`\mathbb Z`$ with the sum of a subcollection of the periodic terms. Each retained period is at most $`A^s d`$.

To see this, put $`t_j=A^j d`$ for $`0\le j\le s+1`$. One of the $`s+1`$ disjoint bands $`(t_j,t_{j+1}]`$ contains none of the finite periods. Write $`t=t_j`$. Retain the periodic terms of period at most $`t`$, and denote their sum by $`g`$. Each remaining term is a singleton or has period greater than $`At`$, so their supports hit at most $`sL/(At)+s`$ sites of the window. Split it into consecutive disjoint blocks of $`D=d+s t`$ sites, dropping any final incomplete block. Put $`X=L/D`$. Since $`D\le(s+1)t`$ and $`L\ge At`$, we have $`X\ge8(s+1)`$ and
```math
            sL/(At)+s\le X/8+s\le X/4<\lfloor X\rfloor .
```
At least one complete block therefore contains no hit. On it $`v-g`$ vanishes for $`D`$ consecutive sites. The polynomial $`P(T)\prod_q(T^q-1)`$, with one factor for each retained term, annihilates $`v-g`$, has nonzero constant term and degree at most $`D`$. Its recurrence propagates these zeros in both directions. This proves the global identity, including the case where the retained sum is empty.

In particular, take $`s=\max(1,\lceil F(M)\rceil)`$. Suppose $`v`$ takes integer values on a window of at least $`A^{s+1}d+1`$ consecutive sites, and its values there are the Fourier coefficients of a complex measure of norm at most $`M`$. Discard at most one site to obtain an odd-length interval and translate it to be centered at zero. Translation modulates the measure and preserves its norm. The interval theorem and the preceding argument apply. Thus the **active minimal recurrence**, the monic polynomial of least degree annihilating $`v`$, divides $`\mathop{\mathrm{lcm}}_q(T^q-1)`$ over the retained periods. It has only simple roots of unity. The zero sequence has annihilator $`1`$, and periodic components are allowed. An unused root of an initially supplied $`P`$ imposes no restriction. In particular, a genuinely active non-torsion root or a repeated active root excludes such a window. The length is explicit in the coset count $`s`$; its dependence on the interpolation norm $`M`$ remains ineffective.

For an irreducible nontorsion unit, a shorter integral window of bounded interpolation norm already gives a bounded-term multiple of the minimal polynomial and an individual lower bound on its Mahler measure. [Native interpolation and binary occupancy](what-bounded-fourier-interpolation-of-a-native-recurrence-forces.md#a-bounded-multiple-from-one-window).

## A source-independent prefix for reciprocal units

Let $`\alpha`$ have monic reciprocal irreducible polynomial of degree $`2s\ge2`$ and $`\alpha\ne\pm1`$. Then $`t=\alpha+\alpha^{-1}`$ has degree $`s`$ and $`\mathbb Q(\alpha)/\mathbb Q(t)`$ is quadratic with nonidentity automorphism sending $`\alpha`$ to $`\alpha^{-1}`$. For any $`s`$ integers $`c_0,\ldots,c_{s-1}`$ with $`c_0`$ even, there is a unique $`\eta\in\mathbb Q(t)`$ such that

```math
 f(j)=\mathrm{Tr}_{\mathbb Q(\alpha)/\mathbb Q}(\eta\alpha^j),\qquad
 f(-j)=f(j),\qquad f(j)=c_j\quad (0\le j\lt s).                      \tag{2}
```

Indeed $`1,C_1(t),\ldots,C_{s-1}(t)`$ is an integral basis of the order $`\mathbb Z[t]`$, where $`C_j(z+z^{-1})=z^j+z^{-j}`$. Prescribe the integer functional with values $`c_0/2,c_1,\ldots,c_{s-1}`$ on this basis. It is represented by an element of the trace dual of $`\mathbb Z[t]`$ by nondegeneracy of the trace pairing. Relative trace gives (2) and $`f(j)\in\mathbb Z`$ for every $`j\in\mathbb Z`$, since $`C_j(t)`$ belongs to the order for every $`j\ge1`$. A shorter prefix may be completed arbitrarily to length $`s`$. Thus all positive integer Toeplitz prefixes with even zeroth moment up to that length are shared by reciprocal cyclotomic and noncyclotomic sources, allowing arbitrary expanding rank. Positivity here is a property of the finite prefix. It need not persist along the native recurrence, and its representing residue need not give positive weights on the compact conjugates.

## Imposing the observed binary collisions

For $`x\in\mathbb F_p^\times`$ write $`S_N(x)=\{\sum_{j<N}b_jx^j:b_j\in\{0,1\}\}`$, using positions $`0\le j<N`$. A nonzero signed collision is a polynomial $`W(T)=\sum_{j<N}(b_j-b'_j)T^j`$ with $`W(x)=0`$. Assume at least one exists, as at $`N=\lceil\log_2p\rceil`$ for odd primes. Let $`G`$ be their monic rational gcd and let $`C`$ be the product of its distinct cyclotomic irreducible factors, with $`C=1`$ for an empty product. A real positive semidefinite Toeplitz matrix $`A`$ with rational moments has Gram vectors $`v_0,\ldots,v_{N-1}`$. Call it compatible if $`\sum b_jv_j`$ depends only on the observed endpoint in $`S_N(x)`$.

**The greatest rank of a compatible rational matrix equals $`\deg C`$, and integral moments attain it.** More precisely, the finest partition of the binary endpoints obtainable by these encodings is given by reduction of their words modulo $`C`$. This is the finite collision consequence of stationary Gram isometry and Kronecker's theorem. Let $`\mu`$ be a positive circle measure representing the given matrix. Compatibility means $`0=\|\sum w_jv_j\|^2=\int|W|^2\,d\mu`$ for every signed collision. Its support lies in the common circle zeros, hence among the roots of $`G`$. Extend its weights by zero to all roots of $`\mathrm{rad}(G)`$, whose degree $`D`$ is less than $`N`$. If $`D=0`$ the measure is zero. Otherwise the extended weights $`a_z`$ solve $`\sum_z a_zz^j=u_j`$ for $`0\le j<D`$. The Vandermonde matrix is invertible. Rationality of these moments makes the weights algebraic and permutes them equivariantly under every Galois automorphism, including their zeros. Each supported orbit therefore lies entirely on the unit circle. The monic rational gcd divides a signed collision with leading coefficient normalized to one, so it lies in $`\mathbb Z[T]`$ by Gauss's lemma. Kronecker's theorem now makes all supported roots roots of unity. Thus every such encoding factors through reduction modulo $`C`$. Conversely unit weights at all roots of $`C`$ are invariant under complex conjugation and give integral moments by Newton's identities. Vandermonde gives rank $`\deg C`$, and the kernel on binary differences is precisely divisibility by $`C`$.

If there is no signed collision then all $`2^N`$ words were already distinct. Otherwise these encodings distinguish exactly the information carried by the cyclotomic common divisor when all allowed moments are available. At any mass, they vanish if this divisor is one. Nonstationary Gram encodings are not subject to this argument. Neither the prefix counting bound nor this classification establishes the uniform exponential subset growth needed for Lehmer's conjecture.
