# A common limiting color distribution for the prime-exponent obstruction

This is a research reduction for [Erdős #436](https://www.erdosproblems.com/436). It leaves the quintic case open. The point is to extract simultaneous constraints on a **single connected group**, without assuming any prescribed action of multiplication on its colorings.

Write $`K`$ for a compact metrizable connected abelian group, with Haar probability $`\mu`$. For measurable functions into $`[0,1]`$ use
```math
T(A,B,C)=\int_{K^2} A(x) B(x+t) C(x+2t)\,d\mu(x)\,d\mu(t).
```
A balanced coloring is a tuple of such functions indexed by $`1\le i\le k`$, summing to one almost everywhere, with each integral $`\alpha=1/k`$. It can be probabilistic.

**Necessary condition.** Let $`k`$ be an odd prime. Suppose a completely multiplicative $`f:\mathbb N\to\mu_k`$ has no three consecutive ones. Then on some $`K`$ as above there exists a pair of random balanced colorings $`V_+,V_-`$ and another pair $`W_+,W_-`$ with the following properties.

1. The pairs have the same law, which is invariant under interchange of the two signs. Denote the common mean coloring by $`b`$.
2. Almost surely, for each sign $`s`$ and color $`i`$,
```math
 T(b_i,V_{s,i},W_{s,i})=T(V_{-s,i},b_i,V_{s,i})=0. \tag{1}
```
In fact the two pairs can be taken as successive states of a stationary sequence. The constraints hold simultaneously for all its transitions.

Consequently, for each $`i`$,
```math
 b_i\le 1/2\quad\text{a.e.},\qquad
 \frac{2}{k}\le\mu(\{b_i>0\})\le 1-\frac{2}{k}. \tag{2}
```
We give a stronger bound involving doubling below. Nonexistence of the random colorings for $`k=5`$ would suffice for the quintic assertion. Indeed, from arbitrarily large first runs modulo primes one could choose order-five characters at those primes, assign their values to the other primes, and pass to a pointwise subsequential limit. Primes for which fifth powering is bijective give first run one once the prime exceeds three.

## From absence of runs to a restriction on steps

We build on the [Plasma AI note](https://github.com/plasma-ai/erdos/blob/da4fcd29c885f37e5932ad6d298a83342fae2269/wiki/research/leads/odd_multiplicative_triples/proof_sketch.md) and E. Sufiyanov's [Lemma U, Theorem K and Problem S](https://github.com/Ellweb3/erdos-436-quintic/blob/dad92f30bafc6f264b9840fa0a725131bc15b631/docs/non_ld.md). Sufiyanov treats a prime-adic coordinate there and describes extensions to several primes. His separate [Theorem A on Kronecker averages](https://github.com/Ellweb3/erdos-436-quintic/blob/dad92f30bafc6f264b9840fa0a725131bc15b631/docs/kneser.md) already averages over profinite unit steps. Here we retain the full residue variable and condition the initial position on divisibility as well. We use the step restriction for every integer divisor, then average near zero twice, with different modes of convergence.

Take any subsequential joint limit of
```math
 ((f(n+j))_{j\in\mathbb Z},\,n\in Z),\qquad Z=\widehat{\mathbb Z},
```
where $`n`$ has logarithmic weights on $`[1,X]`$ and $`X\to\infty`$. Define the nonpositive inputs arbitrarily. Write $`X_j,N`$ for the limiting coordinates, and $`S`$ for the shift sending $`X_j`$ to $`X_{j+1}`$ and $`N`$ to $`N+1`$. The law is stationary and $`N`$ is Haar.

Each nontrivial power $`f^s`$, $`1\le s<k`$, has infinite pretentious distance to every Dirichlet character by the [limiting obstruction](dec-density.md). Two consequences are needed.

- The color process is invariant in law under global multiplication by a member of $`\mu_k`$. Every product moment with exponent sum nonzero modulo $`k`$ vanishes by the [finite-distance criterion](dec-entropy.md). These moments and the invariant ones determine all finite-dimensional distributions by finite Fourier inversion.
- For every nonzero integer $`h`$ and $`1\le s<k`$,
  $`\mathbb E X_0^s\overline{X_h^s}=0`$ by [Tao's logarithmic two-point theorem, Theorem 1.3](https://arxiv.org/pdf/1509.05422). For the twist condition see Lemma U of the Plasma note. Briefly, bounded distance along a subsequence to $`\chi(n)n^{it}`$ for fixed $`\chi`$, $`|t|\le AX`$ with fixed $`A`$, would imply bounded distance of $`n^{iLt}`$ to one for a common multiple $`L`$ of $`k`$ and the order of $`\chi`$. The finitely many primes in the modulus cost a bounded error. The Euler product gives this last squared distance as $`\log\log X-\log|\zeta(1+1/\log X+iLt)|+O(1)`$ by Mertens' estimates and partial summation. For $`|Lt|\ge1`$ the Vinogradov–Korobov bound gives $`|\zeta|\ll_{A,L}(\log X)^{3/4}`$. For $`|Lt|\le1`$ use the simple pole at one. Thus $`|t|\log X`$ is bounded and the original distance to $`\chi`$ itself would be bounded along that subsequence, a contradiction.

Let $`M(a)`$ denote the event $`X_0=X_a=X_{2a}`$ for positive integer $`a`$ and put $`C(a)=\Pr(M(a))`$. Global invariance and the absence of three consecutive ones give $`C(1)=0`$. For all positive integers $`a,d`$, substitution $`n=dm`$ and complete multiplicativity give
```math
 d\Pr(N\in dZ,\ M(da))=C(a). \tag{3}
```
In fact on multiples of $`d`$ the common factor $`f(d)`$ preserves equality, and replacing $`X/d`$ by $`X`$ in logarithmic averages costs $`o(1)`$.

The function $`C`$ on positive integers extends continuously to $`Z`$ and vanishes on $`Z^\times`$. To check this, expand the equality indicator as a finite sum of product moments with exponent sum zero modulo $`k`$. In the proof of the [finite-distance criterion](dec-entropy.md) each such term has $`G(p)=1`$ for every prime, so (3) of that proof holds automatically. Its argument through (5) and periodic approximation applies whether or not the moment at step one vanishes. In particular the extension is continuous and, by (4) there,
```math
 \sum_p |C(p)-C(1)|^2/p<\infty.
```
One can take a further subsequence for the auxiliary rounding there without changing any of the moments under consideration. If the extension were positive at a unit, continuity would give a positive lower bound on a reduced residue class, contradicting divergence of the reciprocal primes in that class. We make no assertion equating the value of the extension at zero with a zero-step moment.

## Averaging over steps

Work on the ergodic components of $`S`$. Almost every component has Haar marginal for $`N`$ since the translation by one on $`Z`$ is uniquely ergodic. On almost every component the conditional probability of any specified color of $`X_0`$ given $`N`$ is $`1/k`$. Indeed for each $`q\ge1`$ the mean squared norm of
```math
 H^{-1}\sum_{j=1}^H X_{qj}^s
```
is $`1/H`$ in the full system by the two-point consequence above. On each component the mean ergodic theorem gives convergence in squared norm to the projection on the $`S^q`$-invariants. Integration over components makes this projection zero almost everywhere for the countably many $`s,q`$ under consideration. In particular $`X_0^s`$ is orthogonal there to every function of $`N\bmod q`$. Pass to the limit in $`q`$ along factorials and use Fourier inversion.

On each such component use the Kronecker factor, the factor spanned in $`L^2`$ by the eigenfunctions. By the rotation representation for ergodic systems of discrete spectrum it is a rotation of a compact metrizable abelian group by a dense generator. The group can be taken as $`K\times Z`$, with the second coordinate $`N`$ and $`K`$ connected. Indeed the discrete dual is the countable group of eigenvalues, whose torsion subgroup is exactly $`\mathbb Q/\mathbb Z`$ in additive notation since every root of unity already occurs through $`N`$. Eigenfunctions for a fixed eigenvalue are unique up to a scalar. This divisible subgroup splits off as a direct summand by injectivity of divisible groups. Its complement is torsion-free, giving a connected dual $`K`$. A translation adjusts the origin of the $`Z`$ coordinate. Write $`g_i(x,z)`$ for the conditional probability of color $`i`$ on this factor, and $`g_{i,z}(x)=g_i(x,z)`$. The tuple $`g_{\cdot,z}`$ is balanced for almost every $`z`$.

We claim that for almost every component, simultaneously for every positive integer $`d`$ and every color $`i`$,
```math
 T(g_{i,z},g_{i,z+h},g_{i,z+2h})=0
 \quad\text{for a.e. }(z,h)\in dZ\times dZ^\times. \tag{4}
```
Here $`z`$ is additive Haar on $`dZ`$ and $`h=du`$ with $`u`$ independent and Haar on the compact **multiplicative** group $`Z^\times`$. This last law is singular relative to additive Haar.

For a fixed positive integer $`Q`$, average (3) over $`a\le H`$ coprime to $`Q`$ and let $`H\to\infty`$. In the component integral on the left, split $`a`$ into reduced classes $`r+Qj`$. The resulting three-term averages may be calculated on the Kronecker factor, including the factor $`\mathbf 1_{dZ}(N)`$ at the first position. Here are details for the power of the shift involved.

- The $`S^{dQ}`$-invariants in an ergodic component of $`S`$ are precisely functions of $`N\bmod dQ`$. This follows by decomposing the invariant space under $`S`$ into eigenspaces for the $`dQ`$-th roots of unity. On each residue piece the power is ergodic, and its eigenfunctions there are restrictions of functions from the original Kronecker factor. Extend such an eigenfunction by zero to the component and use the finite-dimensional span of its first $`dQ`$ translates.
- For an ergodic transformation $`R`$ the Kronecker factor suffices for the scalar averages of $`\int A\,R^j B\,R^{2j} C`$. If $`B`$ or $`C`$ is orthogonal to all eigenfunctions, the Cesàro mean of $`R^j B\,R^{2j} C`$ tends to zero in $`L^2`$. Indeed the limiting inner product at separation $`l`$ is the product of the correlations of $`B`$ at $`l`$ and $`C`$ at $`2l`$ by the mean ergodic theorem. One factor has mean square tending to zero over $`l`$ by Wiener's lemma for the continuous spectral measure, which stays continuous under squaring the spectral variable. Apply van der Corput. Reflection around the last position treats $`A`$. Apply this with $`R=S^{dQ}`$ on each piece, absorbing the fixed translations by $`dr,2dr`$ into the respective functions. Original Kronecker-orthogonality persists on restriction since the piece indicators are themselves on that factor.

On the rotation the limiting step lies uniformly in $`K\times (dr+dQZ)`$. Indeed multiples of the generator are equidistributed, and multiplication by $`dQ`$ maps $`K`$ onto itself. The integrals of the translated products are continuous in the step by $`L^1`$ translation continuity, so the assertion applies also to measurable $`g_i`$. Averaging over $`r`$ gives the sum over $`i`$ of the expectations in (4), initially with $`u`$ distributed as additive Haar conditioned to be a unit at primes dividing $`Q`$. The factor $`d`$ in (3) normalizes the conditioning on $`z`$.

Take $`Q`$ through factorials. These laws of $`u`$ converge weakly to multiplicative Haar on $`Z^\times`$ by their finite projections. Again we have continuity after integrating over $`z`$ and the $`K`$ coordinates, for each fixed $`d`$. On the right of (3) the two successive limits are the integral of the continuous extension of $`C`$ against Haar on $`Z^\times`$, hence zero. Both limits pass through the component integral by bounded convergence, using the original measurable component averages and their successive pointwise limits. The resulting terms are nonnegative. This proves (4) without any measurable choice of product representations across components. By replacing $`z`$ by $`z-h`$ we also have
```math
 T(g_{i,z-h},g_{i,z},g_{i,z+h})=0 \tag{5}
```
under the same law.

## First average near zero

Fix one component with the stated properties. For $`j\ge 2`$ put
```math
 M_j=\prod_{p\le j}p^j,\qquad
 \nu_j=\frac1j\sum_{r=0}^{j-1}\mathop{\mathrm{Haar}}(2^r M_j Z).
```
Each $`\nu_j`$ is absolutely continuous with respect to Haar on $`Z`$. It is invariant under negation and its pushforward by doubling differs from it by at most $`1/j`$ in total variation distance.

Independently of $`z\sim\nu_j`$ sample $`h`$ with independent coordinates, additive Haar on $`\mathbb Z_p`$ at $`p\le j`$ and Haar on $`\mathbb Z_p^\times`$ at $`p>j`$. Almost surely $`h`$ has a finite divisor
$`d=\prod_{p\le j}p^{v_p(h)}`$
and given $`d`$ it is uniform on $`d Z^\times`$. Except with probability at most $`\sum_{p\le j}p^{-j-1}=o(1)`$, $`d`$ divides $`M_j`$. In that case the law of $`z`$ is absolutely continuous relative to Haar on $`dZ`$. Hence (4) and (5) hold with probability $`1-o(1)`$.

Couple $`h`$ to additive Haar $`w`$ on $`Z`$ independent of $`z`$, using the same coordinates at $`p\le j`$ and fresh independent uniform coordinates elsewhere. Then
```math
 z+h,\ z-h,\ z+2h\qquad\text{and}\qquad w,\ -w,\ 2w
```
agree in corresponding positions modulo $`M_j`$. Each of the first two positions has additive Haar law, and the last has Haar law on $`2Z`$, on either side. For the small primes this uses uniformity of $`h`$ and the divisibility of $`z`$ by two. At the remaining primes it uses uniformity of $`z`$.

Consequently one can replace the three indicated subscripts of $`g_i`$ by their counterparts at expected $`L^1(K)`$ cost $`o(1)`$. Approximate $`g_i`$ in $`L^1(K\times Z)`$ by a function depending on the second coordinate through a fixed finite modulus. Eventually this modulus divides $`M_j`$, and each marginal density relative to Haar is at most two. This argument leaves $`g_{i,z}`$ untouched, which matters because its sampling density has no uniform bound. The change in $`T`$ from replacing any one factor costs at most its $`L^1`$ distance.

Write $`b_i^{(j)}=\int g_{i,z}\,d\nu_j(z)`$. By weak compactness pass to a subsequence with weak $`L^2(K)`$ limits $`b_i`$, still a balanced coloring. Independence of $`w`$ from $`z`$ and linearity in the unchanged factor now give
```math
 T(b_i,g_{i,w},g_{i,2w})=T(g_{i,-w},b_i,g_{i,w})=0
 \quad\text{for Haar-a.e. } w\in Z. \tag{6}
```
Indeed after replacement, each expectation is $`o(1)`$ and one can integrate first over $`z`$. The expectation over $`w`$ is then a bounded linear functional of $`b_i^{(j)}`$. Pass to the weak limit and use nonnegativity.

## Second average near zero

Sample $`w\sim\nu_j`$ along the same subsequence and consider the joint law of the sequence of pairs
```math
 \big(g_{\cdot,2^n w},g_{\cdot,-2^n w}\big)_{n\ge0}.
```
The space of balanced colorings with the weak $`L^2`$ topology is compact metrizable, by weak closure, boundedness and separability. Pass to a further subsequence for convergence in distribution in the product space. The limit is stationary by the total variation estimate, invariant under simultaneous sign interchange, and each coloring has mean $`b`$ by testing against fixed $`L^2`$ functions.

Equation (6) holds at each $`\pm 2^n w`$ almost surely before passage to the limit, by absolute continuity for fixed $`n,j`$. To pass it to the limit, observe that
```math
 T(A,B,C)=\sum_{\gamma\in\widehat K}
     \widehat A(\gamma)\widehat B(-2\gamma)\widehat C(\gamma).
```
This follows by orthogonality and approximation, with absolute convergence by Cauchy–Schwarz. If any one factor is **fixed**, the form is jointly weakly continuous in the other two on the indicated bounded sets. Approximate the fixed factor by a trigonometric polynomial in $`L^2`$ at uniform cost at most the approximation error since the other two take values in $`[0,1]`$. The resulting sum is finite even for a fixed middle factor, since $`\widehat K`$ is torsion-free. Thus both zero constraints persist, proving (1). No joint weak continuity in three varying factors is used.

## Support restrictions

For measurable sets $`U,V\subset K`$ let $`U\oplus V=\{1_U*1_V>0\}`$, using additive convolution. Write $`D(U)`$ for the essential image under doubling, that is the positivity set of the density of the pushforward of $`1_U\,d\mu`$ under $`x\mapsto 2x`$. This density lies between zero and one because doubling is surjective and preserves Haar, so $`\mu D(U)\ge\mu U`$. Use all inclusions of measurable sets up to null sets.

Two elementary facts will be useful.

- $`D(U)\subset U\oplus U`$. Indeed for symmetric shrinking neighborhoods of zero forming a neighborhood basis, the normalized averages of $`1_U`$ converge to it in $`L^1`$ by translation continuity. Take a subsequence giving pointwise convergence almost everywhere. At almost every $`x\in U`$ both $`x+t`$ and $`x-t`$ then belong to $`U`$ for a positive measure of $`t`$, so $`2x\in U\oplus U`$.
- For positive-measure $`U,V`$,
  $`\mu(U\oplus V)\ge\min(1,\mu U+\mu V)`$.
  Use [Kneser's inequality for connected compact abelian groups](https://arxiv.org/pdf/1711.04337) on compact subsets of the respective full-measure sets of points obtained by the same common subsequence. Their ordinary sumset lies in $`U\oplus V`$ by the same intersection argument, and the compact subsets can approximate the measures from below.

Fix a color $`i`$. Let $`B,E,F,G`$ be the positivity sets of $`b_i,V_{+,i},V_{-,i},W_{+,i}`$ respectively. Each of $`E,F,G`$ is contained in $`B`$ almost surely, by taking the mean integral on $`K\setminus B`$. Each has measure at least $`\alpha`$. From (1), integrating at the midpoint and changing variables for the endpoints,
```math
 D(E)\cap (B\oplus G)=\varnothing,\qquad
 D(B)\cap (E\oplus F)=\varnothing. \tag{7}
```
Indeed a convolution of two nonnegative functions is positive precisely where the convolution of their positivity indicators is positive, and the same equivalence holds for pushforward densities. Since $`D(G)\subset G\oplus G\subset B\oplus G`$, the sets $`D(E),D(G)`$ are disjoint. Thus $`E,G`$ are disjoint, giving $`V_{+,i}+W_{+,i}\le 1`$ almost everywhere, whence $`2b_i\le 1`$. Also $`E,F`$ are disjoint since $`D(E\cap F)`$ is contained in both sets of the second intersection. Finally,
```math
 2\alpha\le \mu E+\mu G\le \mu B\le\mu D(B),
 \qquad
 \mu D(E)+\mu D(G)\le\mu D(B)\le 1-\mu E-\mu F\le 1-2\alpha.
```
This proves (2). In particular $`k=5`$ forces both $`\mu B`$ and $`\mu D(B)`$ into $`[2/5,3/5]`$. These inequalities themselves are compatible. Sufiyanov's Proposition 5.4 obtains a related $`1/4`$ obstruction for a pair of colorings in a particular periodic model. The purpose here is to have (1) and (7) without a finite or single-prime model assumption.

This draft has no independent review or formal verification.
