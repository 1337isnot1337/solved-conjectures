# When one shift of the reciprocal power list separates every binary sum

Let $`\alpha`$ be a nontorsion reciprocal algebraic unit, $`H=\ln M(\alpha)`$, $`t=\alpha+\alpha^{-1}`$, $`R=\mathbb Z[t]`$ and $`F=\mathbb Q(t)`$. Write $`2r=\deg\alpha`$ and let $`2s`$ count the conjugates on the unit circle. Define $`b_0=0`$, $`b_1=1`$ and $`b_{j+1}=tb_j-b_{j-1}`$. For $`n\ge1`$, let $`S_n`$ be the set of ordinary binary sums on $`1,\alpha,\ldots,\alpha^{n-1}`$. On the same bits record a single shifted sum
```math
                     Z_{n,g}=\left\{\sum_{j=0}^{n-1}e_j b_{g+j}:e_j\in\{0,1\}\right\},
                  \qquad g\ge0.                                         \tag{1}
```
All bits enter this observation. It can also be evaluated directly in a prime cycle using only $`t=x+x^{-1}`$.

For each fixed $`\alpha`$, the number of distinct original endpoints in any one fiber of (1) is at most $`C_\alpha(1+n^s e^{-gH})`$. For $`gH>s\ln n+C_\alpha`$ the binary equality partitions agree exactly. When $`\alpha`$ is a Salem number below the plastic number, the least nonnegative separating shift is
```math
                   \frac{s\ln n}{H}+O_\alpha(1).                        \tag{2}
```
At every smaller shift the support loss is quantified as well. Uniformly over $`n\ge1`$ and $`g\ge0`$,
```math
          \frac{|S_n|}{|Z_{n,g}|}\asymp_\alpha 1+n^s e^{-gH}
                         \quad\text{for these Salem numbers}.           \tag{3}
```
Thus some fiber attains the upper bound up to a source-dependent factor. At the original width $`n=\lceil\log_2 p\rceil`$, both (2) and (3) hold on reduction in $`\mathbb F_p`$ at every sufficiently large prime with a marked root of this Salem polynomial, with (3) restricted to $`0\le g\le A\ln(2n)`$ for any fixed $`A`$. The estimate is a direct count of scalar subset sums.

## Fibers of the shifted recurrence

In the power order $`O=\mathbb Z[\alpha]=R\oplus R\alpha`$ the coefficient of $`\alpha`$ in $`\alpha^j`$ is $`b_j=(\alpha^j-\alpha^{-j})/(\alpha-\alpha^{-1})`$. Indeed $`\alpha^{-1}\in O`$, and $`\alpha^2=t\alpha-1`$. The basis has rank two because the involution $`\iota(\alpha)=\alpha^{-1}`$ fixes $`F`$ and is nontrivial. Thus two words with difference polynomial $`W`$ give the same observation precisely when $`U=\alpha^g W(\alpha)`$ lies in $`R`$.

At every embedding of $`F`$ choose the extension for which $`z`$, the image of $`\alpha`$, has modulus at most one. If $`|z|<1`$ then $`|\sigma U|\le |z|^g/(1-|z|)`$. If $`|z|=1`$ then $`|\sigma U|\le n`$. Taking complex coordinates twice gives
```math
 |N_{F/\mathbb Q}U|\le V,\qquad
 V=C_\alpha n^s e^{-gH},\qquad C_\alpha=\prod_{|z|\lt1}(1-|z|)^{-1}.    \tag{4}
```
Each contractive conjugate occurs once in this product. The logarithms of the reciprocal expanding moduli sum to $`H`$. If $`V<1`$ the algebraic integer $`U`$ must be zero.

To count a fiber for general $`V`$, fix one endpoint in it and subtract it from each other endpoint. The resulting $`U`$ lie in the product of intervals and complex disks just bounded. Scale each coordinate by its radius. Two different scaled points have sup distance at least $`V^{-1/r}`$ by the integral norm of their difference. Packing disjoint sup balls bounds the number by $`(1+2V^{1/r})^r`$. This proves the fiber bound; it applies to all binary laws. For example the fair collision costs for the original and the observed list differ by at most the logarithm of the largest fiber, by Cauchy–Schwarz on each fiber.

The $`\alpha`$ coefficient of $`\alpha^g W(\alpha)`$ for any signed word has norm in $`F`$ of absolute value at most
```math
                           C'_\alpha e^{(n+g)H} n^s .                    \tag{5}
```
Indeed in its difference quotient, at a noncompact inverse pair with expanding modulus $`a>1`$ the numerator is $`O_\alpha(a^{n+g})`$ by geometric summation, and at a compact pair it is at most $`2n`$. Each fixed denominator is nonzero. The same boxes contain the coefficients of binary words. Their volume and lattice packing give $`|Z_{n,g}|\ll_\alpha e^{(n+g)H}n^s`$, since all of the unscaled upper radii may be taken at least one. For a Salem number below the plastic number, $`|S_n|\asymp_\alpha e^{nH}n^{2s}`$. This and (4) prove both sides of (3). If the map is injective its support upper bound forces $`gH\ge s\ln n-O_\alpha(1)`$, proving (2). [Native binary support and compact coordinates](how-many-binary-subset-sums-does-a-small-salem-number-have.md)

At the stated prime-field width the ordinary signed norm is at most $`C_\alpha e^{nH}n^{2s}<p`$ for large $`p`$, since $`H<\ln 2`$. Bound (5) is likewise below $`p`$ throughout the stated shift range. A native difference vanishing under reduction at a degree-one prime has norm divisible by $`p`$. Thus both partitions transfer, including the full range of candidate shifts needed to identify the least one.

## A single trace-order quotient of specified size

For the same small Salem sources, let $`J`$ be any proper ideal in $`R`$ of finite index $`M`$. There is a constant $`c_\alpha`$ such that with
```math
 w=\max(1,\min(n,H^{-1}\ln(2M))),\qquad
             g=\left\lceil \frac{s}{H}\ln w+c_\alpha\right\rceil ,
```
the one scalar reduction satisfies, uniformly in the ideal and width,
```math
                  |Z_{n,g}\bmod J|\asymp_\alpha \min(M,|S_n|).         \tag{6}
```
It gives the entire original equality partition whenever $`M>C''_\alpha |S_n|`$. In particular a single root of the trace polynomial in a prime field suffices under that size condition.

Choose $`c_\alpha`$ large enough for (4) to give injectivity at every prefix of width at most $`w`$. Take the largest $`1\le j\le n`$ for which $`C'_\alpha e^{(j+g)H}j^s<M`$, increasing $`C'_\alpha`$ to exceed one. Equality modulo $`J`$ of observations at that prefix implies native equality of observations. A nonzero element of $`J`$ has norm divisible by $`M`$, by the index of its principal ideal in the order. One has $`j\le w`$ by construction. If $`j=n`$, freezing no bits gives the full native support in (6). If $`j<n`$, then $`M\asymp_\alpha e^{(j+g)H}j^s`$ by maximality. For $`M`$ tending to infinity, this gives $`j\asymp_\alpha \ln(2M)`$ because $`g=O_\alpha(\ln\ln(3M))`$ and $`j=O_\alpha(\ln(2M))`$. It follows that $`w\asymp_\alpha j`$ and $`e^{gH}\asymp_\alpha j^s`$. Thus the first $`j`$ bits already give $`\asymp_\alpha e^{jH}j^{2s}\asymp_\alpha M`$ distinct residues. The case where no $`j`$ qualifies has bounded $`M`$. The upper bound in (6) follows from counting residues and original endpoints. If $`M>C''_\alpha |S_n|`$ with a sufficiently large constant, then $`w=n`$ and (5) at the full width is strictly below $`M`$, proving the partition assertion.

## Reading a whole word through several stride suborders

For an arbitrary reciprocal unit the additive coset of $`\alpha^g W(\alpha)`$ modulo $`R[\alpha^k]`$ is exactly its $`\alpha`$ coefficient modulo $`b_k R`$, since $`R[\alpha^k]=R+b_k R\alpha`$ by the same quadratic recurrence with trace $`\alpha^k+\alpha^{-k}\in R`$. Consequently the observations at all strides $`1\le k\le L`$ are one reduction modulo the ideal
```math
 J_L=\bigcap_{1\le k\le L} b_kR
     =\left(\prod_{2\le j\le L}\alpha^{-\varphi(j)}\Phi_j(\alpha^2)\right)R .
                                                                         \tag{7}
```
Each factor is invariant under inversion and belongs to $`R`$. The product over $`j\mid k,\ j>1`$ is $`b_k`$ by factoring $`(\alpha^{2k}-1)/(\alpha^2-1)`$. At a maximal ideal of $`R`$ of characteristic $`\ell`$, pass to a prime above it in $`O`$. A factor can vanish only at $`j=m\ell^v`$, where $`m`$ is the residual order of $`\alpha^2`$, since the roots of a reduced cyclotomic polynomial have exactly its prime-to-$`\ell`$ order. Such indices form a divisibility chain. The largest among them through $`L`$ includes every nonunit factor of (7) in its divisor product. In the localized order the product therefore generates the intersection. This proves (7), including index primes. The word in the $`k`$-th observation can be folded onto $`2k`$ sites, since $`\alpha^{2k}-1=(\alpha-\alpha^{-1})\alpha^k b_k`$. The smaller suborder $`\mathbb Z[\alpha^k]\subseteq R[\alpha^k]`$ retains at least as much information in its additive coset.

Put $`D_L(T)=\prod_{j\le L}\Phi_j(T)`$. Twice the logarithm of the index of (7) is $`\ln |N_{\mathbb Q(\alpha)/\mathbb Q}(D_L(\alpha^2)/(\alpha^2-1))|`$. Applying the bounded-period ideal estimate to $`\alpha^2`$, with field multiplicity if its degree drops, gives
```math
          \ln [R:J_L]=H\sum_{j\le L}\varphi(j)+O\big(r(1+H)L\big).
```
Indeed the full-field log measure of $`\alpha^2`$ is $`2H`$, the degree multiplicity is at most two, and the denominator has norm between one and $`2^{2r}e^{2H}`$. [Degree-uniform estimate for the full period ideal](how-much-of-a-binary-word-survives-all-bounded-period-reductions.md)

In particular for every fixed reciprocal unit, take $`g`$ with $`gH=s\ln n+O_\alpha(1)`$ large enough to satisfy (4). For every fixed $`\eta>0`$, all strides through $`L=(\pi/\sqrt3+\eta)\sqrt n`$ (rounded up) recover the full original equality partition for sufficiently large $`n`$. Their log index exceeds $`(n+g)H+s\ln n+\ln C'_\alpha`$ by the summatory totient estimate, so (5) applies. For small Salem sources (6) gives the fraction of log support retained at $`L\sim c\sqrt n`$ as $`\min(1,3c^2/\pi^2)+o(1)`$ using the shift prescribed there. In contrast, counting only independent successive lane quotients in a tree pays sublinear log support at a fixed source. Here the same bits enter several overlapping stride observations, with all their joint equality information kept. [Successive lane bounds](what-finite-quotients-add-to-the-original-binary-word-after-splitting-its-positions.md)

For varying reciprocal units take $`H\to0`$, $`r(1+H)=o(H\sqrt n)`$ and $`g=\lceil(r\ln n+1)/H\rceil=o(n)`$. The fiber bound has a degree-uniform injectivity test here. Use $`n`$ in place of the geometric sum at every contracting place in (4) to get $`|N U|\le n^r e^{-gH}<1`$. At every place the explicit sum $`b_j=z^{j-1}+z^{j-3}+\cdots+z^{1-j}`$ bounds the signed coefficient norm at a prefix of width $`l\le n`$ by $`[n(n+g)]^r e^{(g+l)H}`$. Its excess logarithmic cost over $`lH`$ is $`o(nH)`$. The native binary prefix and the shifted observation thus keep their entire respective equality partitions in any original prime-field reduction at $`n=\lceil\log_2 p\rceil`$. A prefix in the stride quotient agrees exactly whenever its signed coefficient norm bound is below $`[R:J_L]`$. For $`L/\sqrt n\to c>0`$, these prefixes, the original-word entropy bound, and the quotient index bound give the following sharp fraction of original collision entropy retained by the shifted observations:
```math
            \min\!\left(1,\frac{3c^2}{\pi^2}\right)+o(1).
```
Indeed the native collision cost on every $`l\asymp n`$ is $`(1+o(1))lH`$ by the native Gaussian lower bound and the embedding support bound, since $`r\ln n=o(nH)`$. Convolution with later independent bits cannot decrease the quotient's collision cost. Take the longest prefix covered by the norm test. Its length divided by $`n`$ tends to the displayed fraction, using the index estimate (and taking the full prefix whenever the norm test still holds there). The full equality partition transfers to this quotient when $`c>\pi/\sqrt3`$. This conclusion uses a single recurrence over the trace order at every stride. [Original-width bounds at moving sources](how-much-of-a-binary-word-survives-all-bounded-period-reductions.md)

The finite-prime statement is a lower bound and an injectivity test for the original binary endpoints at specified reductions. The constant $`H`$ still governs the exponential growth. Its uniform positive lower bound over nontorsion reciprocal units remains open.
