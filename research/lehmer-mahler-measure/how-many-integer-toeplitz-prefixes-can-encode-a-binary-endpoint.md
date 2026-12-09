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
