# The bulk circle and forest coefficients of the punctured affine graph

Let $`D`$ be the transition matrix on $`\mathbb F_p`$ for $`z\mapsto xz+B-B'`$ with independent fair bits. Delete state zero to form $`K`$. Write $`q=\mathop{\mathrm{ord}}_p(x)`$. At every sufficiently large prime and uniformly for $`q>\sqrt p`$, the eigenvalue measure of $`K`$ divided by $`p-1`$ converges to uniform arclength on $`|\lambda|=1/4`$. More precisely, for any fixed $`0<r_-<1/4<r_+`$ and every $`\varepsilon>0`$,
```math
 \#\{\lambda\in\mathop{\mathrm{spec}} K:
               |\lambda|\le r_-\ \text{or}\ |\lambda|\ge r_+\}
                  \ll_{r_-,r_+,\varepsilon} p^\varepsilon .               \tag{1}
```
All counts include algebraic multiplicity. The proof uses how multiplication acts on the Fourier characters. A walk retaining the multiplier cycle structure, the same additive noise, the puncture and reflection can have order $`p`$ eigenvalues in a small fixed sector at one when the permutation no longer acts by multiplication. For the actual affine walk (1) puts a subpolynomial bound on this sector without any subset-sum filter. It still allows the logarithmic number relevant to Lehmer's conjecture. [The comparison walk](what-classical-sector-bounds-see-in-the-punctured-affine-graph.md) · [The logarithmic sector threshold](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#a-test-using-one-angular-sector)

## Fourier products in a power-length interval

Fix $`0<\eta<\min(\varepsilon,1/2)`$ and put $`T=\lceil p^\eta\rceil`$. A nonzero Fourier character of frequency $`l`$ is sent by $`D`$ to the character of frequency $`xl`$ times $`\cos^2(\pi l/p)`$. Write $`F_j(l)=\prod_{i=0}^{j-1}\cos^2(\pi lx^i/p)`$. Uniformly in $`l\ne0`$ we have
```math
                  T^{-1}\ln F_T(l)=-\ln4+o_\eta(1).                    \tag{2}
```
Indeed a segment of $`T`$ consecutive powers is proper. Its normalized exponential sums at every nonzero frequency are $`O_\eta(p^{-c_\eta})`$ by the incomplete geometric progression estimate. The Erdős–Turán discrepancy inequality then gives interval discrepancy $`O_\eta(p^{-c'_\eta})`$ on the unit circle. Apply integration by parts to $`\max(\ln\cos^2(\pi u),-3\ln p)`$. Its variation is $`O(\ln p)`$, it equals the actual logarithm on the grid of an odd prime for large $`p`$, and its integral tends to $`-\ln4`$ by the circle integral of the log cosine. This proves (2) despite the logarithmic singularity. [Incomplete exponential sums in prime fields, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf) · [Short multiplicative progressions, equation (1)](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

Write $`D_0`$ for the restriction to mean-zero functions. In Fourier coordinates the operator and its inverse are weighted permutations, so
```math
 \|D_0^T\|\le(4^{-1}e^{o(1)})^T,\qquad
 \|D_0^{-T}\|\le(4e^{o(1)})^T .
```
Here and below $`T`$ in a superscript denotes an integer power. The first bound controls positive powers in blocks of length $`T`$. For the inverse, all inverse weights are at least one, and extending a window increases its product. Thus $`\|D^{-j}\|\le(4e^{o(1)})^T`$ for every $`1\le j\le T`$, including the stationary subspace.

## Counting the inner and outer exceptions

The return cofactor satisfies
```math
 J(z)=p^{-1}+(1-z)\sum_{j\ge0}\big((D^j)_{00}-1/p\big)z^j,
 \qquad \det(I-zK)=J(z)\det(I-zD_0).
```
Choose $`1/r_+<R<4`$. For large $`p`$ the last determinant has no zeros in $`|z|\le R`$. The centered coefficients are bounded in modulus by $`\|D_0^j\|`$. The first block of $`T`$ powers has norm at most one per term and the remaining weighted blocks have ratio at most $`(Re^{o(1)}/4)^T`$. Hence $`\ln\max_{|z|\le R}|J(z)|=O_R(T)`$. Jensen's formula and $`J(0)=1`$ give $`O_{r_+}(T)`$ zeros through radius $`1/r_+`$.

For the inner disk, choose $`r_-<R'<1/4`$. The entire determinant of $`\lambda I-D`$ is nonzero in $`|\lambda|\le R'`$ for large $`p`$, and
```math
 G(\lambda)=[(\lambda I-D)^{-1}]_{00}
       =\frac{\det(\lambda I-K)}{\det(\lambda I-D)} .
```
Expand the resolvent as $`-\sum_{j\ge0}\lambda^j D^{-(j+1)}`$. The first block costs $`\exp(O(T))`$ in norm, and the block ratio is at most $`(4R'e^{o(1)})^T`$. At zero $`|G(0)|=p`$. In fact $`K`$ is a row permutation of the Dirichlet path matrix with diagonal $`1/2`$ and adjacent entries $`1/4`$. The determinant recurrence for four times this path gives $`|\det K|=p4^{-(p-1)}`$. On the full graph $`|\det D|=4^{-(p-1)}`$, because $`\prod_{l=1}^{p-1}(1+e^{2\pi il/p})=1`$. Jensen gives $`O_{r_-}(T)`$ zeros through radius $`r_-`$, proving (1). [Cofactor and path identities](when-two-binary-affine-walks-first-meet-again.md#the-entries-of-the-punctured-transition-matrix)

For fixed $`j\ge1`$ and $`q>j`$, every word of length $`j`$ acts as $`z\mapsto x^jz+a`$ and has exactly one fixed vertex. Hence $`\mathop{\mathrm{Tr}}D^j=1`$ and $`0\le\mathop{\mathrm{Tr}}K^j\le1`$. By (1) any subsequential empirical limit is supported on $`|\lambda|=1/4`$. All its positive complex moments vanish by the trace bound. Conjugation gives the negative Fourier coefficients on that circle as well. Their vanishing characterizes uniform arclength.

## A logarithmic bound when a short power is doubling

For any odd prime, suppose $`x^k\in\{2,-2,2^{-1},-2^{-1}\}`$ with $`k\ge1`$. On a stride of length $`s`$ and multiplier $`\pm2`$,
```math
 4^s F_s^{(\pm2)}(l)=
       \frac{\sin^2(\pi 2^s l/p)}{\sin^2(\pi l/p)} .
```
This is the sine duplication formula. For the inverse multiplier the same finite segment can be read in reverse. Each sine modulus at a nonzero frequency lies between $`1/p`$ and one. Splitting an arbitrary prefix into its $`k`$ stride classes therefore bounds $`4^j F_j(l)`$ between $`p^{-2k}`$ and $`p^{2k}`$ at every $`j`$. The full nonconstant spectral radii equal $`1/4`$ by taking roots of arbitrarily long products. For fixed $`R<4`$ the centered cofactor has maximum $`O_R(p^{2k})`$, and the inverse resolvent on $`|\lambda|\le R'<1/4`$ has the same bound with a constant depending on $`R'`$. The two Jensen estimates give $`O_{r_-,r_+}(k\ln p)`$ annular exceptions.

This logarithmic order actually occurs. At $`x=2`$, on every odd prime, the empirical punctured eigenvalue measure restricted to $`|\lambda|>1/4`$ and divided by $`\log_2p`$ converges vaguely there to uniform arclength of total mass one on $`|\lambda|=1/2`$. Indeed for $`m=\lfloor\log_2p\rfloor`$ the centered returns satisfy $`v_j\le\min(2^{-j},p4^{-j})`$ and $`v_{m-1}\ge2^{-m}`$ by counting the binary interval $`[0,2^j)`$ modulo $`p`$. On compact subsets of $`|z|<4`$ this gives $`m^{-1}\ln|J(z)|\le\ln^+(|z|/2)+o(1)`$ by summing before and after $`m`$. At zero $`J(0)=1`$ and at $`z=3`$ the positive $`(m-1)`$-st term gives $`\ln|J(3)|\ge m\ln(3/2)-O(1)`$. Subharmonic compactness and the strong maximum principle force the limiting potential to equal its harmonic upper bound in $`|z|<2`$ and in $`2<|z|<4`$, respectively. Its distributional Laplacian divided by $`2\pi`$ is uniform arclength on $`|z|=2`$. Reciprocation proves the assertion. These eigenvalues lie a fixed distance from the vertex of the Lehmer sector. [Exact centered returns and the first eigenvalues for doubling](how-many-nonreal-eigenvalues-a-slow-punctured-affine-walk-forces.md#the-first-non-perron-eigenvalues-for-doubling)

## The probability of a specified root at every forest size

Let $`D`$ be the fair affine difference walk $`z\mapsto xz+B-B'`$ on $`\mathbb F_p`$, let $`K`$ be its principal submatrix after deleting zero, and assume $`q=\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. Put $`n=p-1`$, $`u_j=(D^j)_{00}`$ and let $`g`$ be the least width at which two distinct ordinary binary words in the powers of $`x`$ agree. Sample a spanning directed forest with $`k+1`$ roots with probability proportional to the product of its arc weights, all arcs pointing toward roots. Write $`R_k`$ for the probability that zero is a root. For $`1\le k\le n`$, let $`T_k+1`$ be the first of $`k`$ uniformly sampled distinct slots in $`\{1,\ldots,n\}`$. Uniformly in $`p,x,k`$, with absolute constants,
```math
 R_k=\mathbb E u_{T_k}+O(e^{-cq})
    =\left(\frac1p+\left(1-\frac1p\right)\mathbb E 2^{-T_k}\right)
       \left(1+O\!\left((1+g)^4 2^{-g}\right)\right).
```
The endpoint values are $`R_0=1/p`$ and $`R_n=1`$, exactly.

To prove this, write $`F(t)=\det(tI+I-D)`$ and $`B(t)=\det(tI+I-K)`$. The directed matrix-forest theorem gives $`R_k=[t^k]B/[t^{k+1}]F`$. The tree case uses the uniform stationary distribution. Put $`z=(1+t)^{-1}`$. Fourier cycles and the diagonal cofactor identity give $`F=t(1+t)^n L(z)`$ and $`B=(1+t)^n L(z)J(z)`$, where $`J(z)=(1-z)\sum_{j\ge0}u_jz^j`$. Here $`L`$ is a product of $`n/q`$ factors $`1-a_C z^q`$, one for each nonzero frequency orbit, and $`0\le a_C\le e^{-c_0q}`$. Thus the coefficient one-norm of $`L-1`$ is $`O(e^{-cq})`$. The sequence $`u_j`$ decreases to $`1/p`$ by its nonnegative Fourier product, giving $`\|J\|_1\le2`$. [Chebotarev and Agaev, directed forest coefficients](https://arxiv.org/abs/math/0508178) · [The full-orbit Fourier bound](what-the-leading-eigenvalue-remembers-after-deleting-one-affine-state.md#a-uniform-tail-for-the-return-probabilities)

After division by $`\binom nk`$, the coefficient functional on $`LJ`$ and $`L`$ assigns weight $`w_j=\binom{n-j}{k}/\binom nk`$ to $`z^j`$ for $`0\le j\le n-k`$, and zero otherwise. It has norm at most one, so replacing the two polynomials by the coefficient sequences of $`J`$ and $`1`$ costs $`O(e^{-cq})`$ in the ratio. For $`k\ge1`$, $`w_j=\Pr(T_k\ge j)`$. Summation by parts gives $`\sum_j w_j[z^j]J=\mathbb E u_{T_k}`$.

Here are the return estimates needed for the relative error. Write $`v_j=u_j-1/p`$ and $`Q=\lfloor\ln p\rfloor`$. Up to $`j<g`$ one has $`u_j=2^{-j}`$, whence $`2^{g-1}\le p`$ and $`v_g\le2^{1-g}`$. At every $`j\le Q`$ the logarithmic-width dissociation estimate gives $`u_j\le e^{-c\sqrt j}`$ by conditioning off a dissociated sublist of size $`\gg\sqrt j`$. Relative pointwise mixing supplies $`T\ll(1+Q)^2`$ for which every nonprincipal squared Fourier product of width $`T`$ is at most $`1/2`$. Consecutive blocks therefore give $`\sum_{i\ge0}v_{j+i}\le2T v_j`$. [Dissociation at every prefix](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width) · [Uniform pointwise mixing](how-much-information-the-next-binary-power-adds.md#pointwise-mixing-and-the-effect-of-a-linear-order-cutoff)

Take $`J_0=\lceil A(1+g)^2\rceil`$ with a sufficiently large absolute $`A`$. If $`Q<J_0`$, the mixing bound from $`g`$ costs $`O((1+g)^4 2^{-g})`$. Otherwise use $`v_j\le2^{1-g}`$ from $`g`$ to $`J_0`$, the summable bound $`e^{-c\sqrt j}`$ from $`J_0`$ to $`Q`$, and $`2T e^{-c\sqrt Q}`$ thereafter. In either case the sum over all $`j\ge0`$ of $`|u_j-1/p-(1-1/p)2^{-j}|`$ is $`O((1+g)^4 2^{-g})`$, since the prefix costs at most $`g/p`$. Finally every atom of $`T_k`$ is at most $`k/n`$, its atom at zero equals $`k/n`$, and the comparison model is therefore at least $`k/n`$. The exponentially small coefficient error also fits the relative bound since $`q>\sqrt p`$ and $`2^{g-1}\le p`$.
