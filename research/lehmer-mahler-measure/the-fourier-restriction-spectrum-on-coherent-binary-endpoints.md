# The Fourier restriction spectrum on coherent binary endpoints

Fix a nontorsion algebraic unit $`\alpha`$ with Mahler measure $`M`$ strictly between one and two. Let $`d`$ be its degree and $`u`$ the number of conjugates on the unit circle, counting both members of a complex pair. At any prime reduction $`x`$ of the unit, take $`n=\lceil\log_2 p\rceil`$ and the set $`S_n`$ of actual distinct sums of subsets of $`1,x,\ldots,x^{n-1}`$. Define
```math
 T_\eta=\{h\in\mathbb F_p:\ \sum_{i\lt n}\|hx^i/p\|_{\mathbb R/\mathbb Z}\le\eta\},
 \qquad A=1_{T_\eta}\mathcal F_p1_{S_n},
 \qquad (\mathcal F_p)_{h,s}=p^{-1/2}e^{2\pi ihs/p}.
```
These frequencies accumulate at most $`\eta`$ turns of absolute phase along all the powers. They also keep the phase of every signed binary difference within $`\eta`$ turns of zero. In fact the latter condition characterizes the same set for $`0<\eta<1/3`$. Choose each sign to align the centered phases and add one term at a time. The first partial sum exceeding $`\eta`$ would lie in $`(\eta,2\eta]`$, contradicting the phase condition.

Write $`V=M^n n^u`$. For sufficiently small fixed $`\eta>0`$ depending only on the unit, every large reducing prime satisfies $`|T_\eta|\asymp p/V`$. Suppose also that the native binary endpoints have cardinality at least $`c_0 V`$ for a fixed $`c_0>0`$. This holds for the golden ratio and every fixed Salem number below the plastic number, including Lehmer's degree-ten example. Let $`N(t)`$ count eigenvalues of $`A^*A`$ at least $`e^{-t}`$, with multiplicity. There are positive constants $`c,C,t_0`$ depending on the fixed parameters such that
```math
 c\left(\frac{t}{\ln(2+t)}\right)^d
 \le N(t)\le C\left(\frac{t}{\ln(2+t)}\right)^d,
 \qquad t_0\le t\le c\ln p.                                           \tag{1}
```
Thus allowing a fixed number of exceptional directions still leaves positive restriction norm as the prime grows. Even after removing any $`o((\ln p/\ln\ln p)^d)`$ directions, the remaining norm is at least $`p^{-o(1)}`$. A sufficiently large constant times this rank suffices for a fixed power saving. Each conclusion also applies along high-order reductions. These are eigenvalues of a positive Fourier concentration operator. The resonances of the affine walk with zero deleted belong to a different operator. Dyatlov and Jin use Fourier restriction on trapped sets to bound the resonances of open baker maps. [Dyatlov and Jin](https://arxiv.org/abs/1608.02238) · [High-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## The physical and frequency coordinates

Use one real Euclidean space for the embeddings, with one plane per complex pair. Write $`O=\mathbb Z[\alpha]`$, let $`I=\ker(O\to\mathbb F_p)`$, and divide each embedding coordinate by $`s_\sigma=\sum_{i\lt n}|\sigma\alpha|^i`$. Their product with multiplicities is $`V'\asymp V`$. Denote the scaled powers by $`v_i`$, and set $`Z=\sum_{i\lt n}[-v_i,v_i]`$. This convex body contains a fixed ball about zero and is contained in a fixed ball. For the lower inclusion, each complete block of $`d`$ unscaled powers contains the image of a fixed neighborhood of zero under multiplication by $`\alpha^{jd}`$, since the first $`d`$ powers span. Summing the resulting products of intervals and disks and scaling gives the lower bound, including a constant for an incomplete final block. The physical endpoints lie in $`Z`$. Distinct native endpoints stay distinct at the marked prime. A nonzero difference vanishing there would have algebraic norm divisible by $`p`$ and bounded by $`V'<p`$ for large $`p`$. The same norm argument gives Euclidean separation at least $`(V')^{-1/d}`$ for any two distinct scaled points of $`O`$. It follows that $`|S_n|\ll V`$. The assumed lower bound for the small Salem numbers is the native binary support estimate. For the golden ratio $`\varphi`$, words with no adjacent ones already give $`\gg\varphi^n`$ distinct values. At the highest differing power, the smaller powers available to the other word sum to less than that power by a finite geometric series. [Scaled power zonotope](when-all-freiman-homomorphisms-of-a-power-sum-set-become-affine.md#the-shape-of-the-power-sums-and-the-ideal-lattice) · [Binary support at a small Salem number](how-many-binary-subset-sums-does-a-small-salem-number-have.md)

Let $`L`$ be the scaled lattice of $`I`$ and $`L^*`$ its Euclidean dual. Write $`\Delta=\det L^*\asymp V/p`$ and $`b=\Delta^{1/d}`$. The shortest nonzero vector of $`L`$ has length at least $`(p/V')^{1/d}`$ by its algebraic norm. Consequently $`L^*`$ has covering radius $`O(b)`$. Indeed $`bL`$ has determinant one and shortest length bounded below. Minkowski's second theorem gives $`d`$ independent vectors of bounded length in $`bL`$. Inverting their matrix gives a bounded basis of the dual of their span over the integers, since its determinant before inversion is at least one. The latter dual contains $`(bL)^*`$ with bounded index. Multiplying its basis by that index bounds the covering radius of $`(bL)^*`$, as required.

Take $`\eta<1/4`$ with $`\eta\|P\|_\infty<1`$, where $`P`$ is the minimal polynomial. For $`h\in T_\eta`$ the centered phases $`t_i`$ satisfy the recurrence of $`P`$ over the reals. Each recurrence sum is integral and bounded in absolute value by $`\|P\|_\infty\sum|t_i|<1`$. The first $`d`$ phases specify a unique linear functional $`z`$ on scaled embeddings, and the recurrence gives $`\langle z,v_i\rangle=t_i`$ throughout. Its character modulo one agrees on the power basis with the character induced by $`h`$, so $`z\in L^*`$. Conversely a point $`z\in L^*\cap\eta Z^\circ`$ induces a character on $`O/I`$ and has $`\sum_i|\langle z,v_i\rangle|\le\eta`$ by the definition of the polar body. The representatives are unique since the first $`d`$ pairings lie in $`[-\eta,\eta]`$. This identifies $`T_\eta`$ with that lattice section. It identifies each matrix entry with $`p^{-1/2}e^{2\pi i\langle z,y\rangle}`$ for the corresponding physical point $`y`$. The polar contains and is contained in fixed balls. Its lattice count is $`\asymp b^{-d}`$ by the covering radius and Voronoi cells of volume $`\Delta`$. This proves the frequency count.

## Approximating by finite rank

On the section $`|\langle z,y\rangle|\le\eta`$. Truncating the exponential at degree $`m-1`$ gives rank at most $`\binom{m-1+d}{d}`$, by expanding in monomials in $`y`$. Its Hilbert–Schmidt error is at most
```math
 \sqrt{|S_n|\,|T_\eta|/p}\ e^{2\pi\eta}(2\pi\eta)^m/m!
       \ll (2\pi\eta)^m/m! .                                            \tag{2}
```
The bound holds also without the assumed lower bound for the binary support. It gives the upper bound in (1) by taking $`m`$ a sufficiently large multiple of $`t/\ln(2+t)`$.

## Independent frequency inputs

Choose a fixed small $`a>0`$ such that $`[0,2a]^d`$ belongs to the interior of $`\eta Z^\circ`$ for every large $`n`$. In this cube use the $`m^d`$ boxes of side $`a/(2m)`$ with lower corners $`aj/m`$, $`j\in\{0,\ldots,m-1\}^d`$. On the lattice points of each box take the constant vector of norm one. These disjoint inputs for $`A^*`$ are orthonormal. Use half-open boxes to fix the boundary convention.

For a unit vector of coefficients $`(c_j)`$ in their span let $`G(y)`$ be its physical output. Put $`P_c(y)=\sum_j c_j e^{-2\pi i a\langle j,y\rangle/m}`$. Uniformly on the bounded physical region,
```math
 \sqrt V\,G(y)=D_{p,m}(y)m^{-d/2}P_c(y)+O(m^{C_d}b),
 \qquad c_1\le |D_{p,m}(y)|\le C_1.                                    \tag{3}
```
Here $`mb=o(1)`$. To verify (3), replace $`\Delta`$ times the sum on each box by the integral. The Voronoi cells extend by $`O(b)`$ across a boundary, so the boundary error is $`O(bm^{1-d})`$ and the Lipschitz error inside is $`O(bm^{-d})`$. This applies both to the count and to the exponential, whose Lipschitz constant is bounded. Each box therefore has $`\Delta^{-1}(a/(2m))^d(1+O(mb))`$ sites. After normalization the integral on a translated box is its modulation times the same product of sinc factors. These factors are bounded away from zero on the physical region on choosing $`a`$ small enough. The scale $`V/(p\Delta)`$ is bounded above and below. Summing the errors using $`\sum_j|c_j|\le m^{d/2}`$ gives (3).

We give the interpolation bound used with (3). On every subset $`E`$ of the bounded physical cube of measure at least a fixed $`v>0`$,
```math
                  \max_j|c_j|\le \exp[C m\ln(2m)]\sup_E |P_c| .         \tag{4}
```
In one variable pick $`m`$ points in $`E`$ separated by at least $`v/(3m)`$, by successive interval deletion. The corresponding points on the unit circle are separated by $`c/m^2`$ if $`a`$ is small relative to the physical cube. The coefficients of the numerator of each Lagrange polynomial are bounded by $`2^m`$ and its denominator is at least $`(c/m^2)^{m-1}`$. For several variables, a set of fibers of uniformly positive length has a projection of uniformly positive measure by Fubini. Apply the one-variable bound on these fibers and apply induction to each coefficient polynomial on the projection. This proves (4).

At least half of the physical sites have $`|G(y)|\le(2/|S_n|)^{1/2}\|G\|_2`$. Thicken each of those points by a disjoint ball of radius $`c_2V^{-1/d}`$. Their union has volume bounded below because $`|S_n|\ge c_0 V`$. The Lipschitz constant of $`P_c`$ on these balls is $`O(m^{d/2})`$ by the coefficient one-norm and the bounded frequencies. Equations (3) and (4), and $`\max|c_j|\ge m^{-d/2}`$, now give
```math
 \|G\|_2\ge \exp[-C m\ln(2m)]-m^{C_d}(b+V^{-1/d}).
```
Both mesh sizes are $`O(p^{-\kappa})`$ for some fixed $`\kappa>0`$, since $`1<M<2`$. For $`1\le m\le c_3\ln p/\ln\ln p`$ the error is absorbed upon decreasing $`c_3`$ and adjusting constants. By the variational principle the $`m^d`$-th singular value is at least $`\exp[-C' m\ln(2m)]`$. Choosing $`m`$ a small multiple of $`t/\ln(2+t)`$ proves the lower bound in (1).

In particular, for some fixed $`B>1`$ there are $`\asymp(t/\ln(2+t))^d`$ eigenvalues between $`e^{-Bt}`$ and $`e^{-t}`$ whenever $`t_0\le t\le(c/B)\ln p`$, using the difference $`N(Bt)-N(t)`$. Their total contribution to the trace decays at least exponentially in $`t`$ up to a polynomial factor. At every fixed eligible source the estimate identifies a family of channels surviving removal of any fixed rank. It leaves open a uniform bound on the fair collision probability as the algebraic source varies.

## Unbounded dimension at one fixed aperture

Fix $`\eta_0=1/8`$ and any real $`K>0`$. There exists a fixed Salem number $`\alpha`$ between $`1.3`$ and the plastic number such that on its arbitrarily large high-order reductions the error of every rank-$`\lfloor(\ln p)^K\rfloor`$ approximation to $`1_{T_{\eta_0}}\mathcal F_p1_{S_n}`$ is at least $`p^{-o(1)}`$ in operator norm.

Indeed Salem's construction with $`f(T)=T^3-T-1`$ gives Salem roots of $`T^j f(T)-T^3 f(1/T)`$ tending to the plastic number from below. Their degrees are unbounded, since the coefficients of their minimal polynomials are bounded in each fixed degree by the elementary symmetric functions of conjugates of bounded modulus. Choose one with degree $`d>K`$ and use (1) at any admissible smaller aperture $`\eta\le\eta_0`$. Enlarging the frequency set increases the positive Gram operator in the quadratic-form order. Since $`(\ln p)^K=o((\ln p/\ln\ln p)^d)`$, the rank lower bound transfers. The same fixed aperture therefore requires arbitrarily large exponents of the logarithm across a family whose measures stay above $`1.3`$. [Smyth, Seventy years of Salem numbers, §3.1](https://webhomes.maths.ed.ac.uk/~chris/papers/Salem_survey290115.pdf#page=6)
