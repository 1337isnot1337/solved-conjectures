# One forward scattering matrix recovers the binary collision count

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$ of order $`q`$, and let $`u_j`$ be the probability that two independent fair binary subset sums on $`1,x,\dots,x^{j-1}`$ agree. Write $`D`$ for the transition on columns of the difference walk $`v\mapsto xv+B-B'`$, with independent fair bits. Delete state zero to obtain $`K`$. Let $`M e_v=e_{xv}`$, let $`\Pi`$ be orthogonal projection onto constants on the full field, and extend $`(I-K)^{-1}`$ by a zero row and column at zero to form $`G`$. This is the forward-frequency Green matrix of the open walk. At fixed $`p`$ it is also the radial Abel limit of the corresponding killed resolvent. Set
```math
 T_j=\mathop{\mathrm{Tr}}\big[(M^{-j}-\Pi)G\big], \qquad 0\le j\lt q .
```
The same matrix gives every $`T_j`$. There is an exact identity with positive summands,
```math
 \frac{1+T_j}{p}=u_j+\sum_{\ell\ge1}\left(u_{j+\ell q}-\frac1p\right).       \tag{1}
```
If $`q>\sqrt p`$, the sum on the right is between zero and $`(u_j-1/p)/(e^{q/20}-1)`$. In particular, for all sufficiently large such primes and every $`0\le j\le q/40`$, rounding $`4^j(1+T_j)/p`$ to the nearest integer gives the **exact** number of ordered colliding word pairs. This includes $`n=\lceil\log_2p\rceil`$. The accuracy needed to round at that original width is polynomial in $`p`$.

## Removing the hole and identifying the surviving times

Use the unit characters $`f_h(v)=p^{-1/2}e^{2\pi i h v/p}`$. In this basis $`M f_h=f_{h/x}`$ and $`D f_h=\cos^2(\pi(h/x)/p) f_{h/x}`$. Each nonzero character orbit is a cycle of length $`q`$ with strictly contractive weights. The constant mode is stationary. Thus $`Z=\sum_{k\ge0}(D^k-\Pi)`$ converges at each fixed prime and $`(I-D)Z=I-\Pi`$. The chain is irreducible since the available moves over $`q`$ steps include translation by one. Killing at zero gives spectral radius less than one.

Write $`e=e_0`$ and $`\mathbf1`$ for the column of ones. The grounded inverse identity is
```math
             G=(I-\mathbf1 e^*)Z(I-e\mathbf1^*).
```
Indeed the right side has zero row and column at zero. Applying $`I-D`$ on the left gives $`(I-\Pi)(I-e\mathbf1^*)=I-e\mathbf1^*`$, whose submatrix on the nonzero states is the identity. Since $`M^{-j}-\Pi`$ kills constants on both sides, the trace defining $`T_j`$ can use $`Z`$ in place of $`G`$.

After $`k`$ steps a fixed difference word sends $`v`$ to $`x^k v+b`$. If $`k\not\equiv j\bmod q`$, exactly one start has endpoint $`x^jv`$. At the other times all $`p`$ starts work if $`b=0`$, and none work otherwise. The probability of $`b=0`$ is $`u_k`$. Subtracting the trace on constants gives exactly zero at the first set of times and $`p u_k-1`$ at the second. Summing the series for $`Z`$ proves (1).

## An elementary bound on returns one orbit later

Let $`H=\langle x\rangle`$. For a coset $`O=hH`$, $`h\ne0`$, put
```math
 \Gamma_O=\prod_{s\in O}\cos^2(\pi s/p).
```
If $`2\in H`$, multiplication by two permutes $`O`$. Telescoping $`|\sin(2t)|=2|\sin t\cos t|`$ gives $`\Gamma_O=4^{-q}`$. Otherwise $`H`$ and $`2H`$ are disjoint. Write $`A_k=q^{-1}\sum_{s\in O}e^{2\pi i k s/p}`$ and $`a=1-\mathrm{Re}\,A_1`$. These averages are constant on frequency cosets of $`H`$. Parseval gives
```math
                  |A_1|^2+|A_2|^2\le p/q^2<1 .
```
The pointwise inequality $`1-\cos(2t)\le4(1-\cos t)`$ gives $`\mathrm{Re}\,A_2\ge1-4a`$. If $`a\le1/10`$, the two squared moduli would sum to at least $`0.9^2+0.6^2>1`$. Hence the arithmetic mean of the squared cosines on $`O`$ is $`1-a/2<1-1/20`$. The geometric mean inequality gives $`\Gamma_O\le e^{-q/20}`$ in both cases.

Fourier inversion expresses $`p u_j-1`$ as the sum over nonzero frequencies of products of $`j`$ consecutive weights. Adding $`\ell q`$ sites multiplies each product by $`\Gamma_O^\ell`$. This proves positivity and the bound in (1). Since $`(\ln 4)/40<1/20`$, the error after multiplication by $`4^j`$ tends uniformly to zero for $`j\le q/40`$. For example, at $`p=11,\ x=2,\ j=4`$, the sixteen forward words have five endpoint multiplicities of two and six of one. Equation (1) gives $`(1+T_4)/11=1/11+(26/256-1/11)/(1-4^{-10})`$, which recovers the count $`26`$.

## Access through the external scattering channels

One can use the usual unitary completion of the contraction $`D`$, with the deleted vertex and the loss channels external. In the order internal states first, write its block rows as $`(K,C)`$ and $`(B_0,A)`$. Then the all-port scattering matrix is $`S(z)=A+z B_0(I-zK)^{-1}C`$. Thus $`T_j`$ is a known linear measurement of $`S(1)-A`$. Indeed the smallest singular values of both $`B_0`$ (as an injection) and $`C`$ (as a surjection) are $`\gg p^{-3/2}`$. To see this, extend an internal unit vector by zero at zero. Its squared distance from the constants is at least $`1/p`$, by Cauchy–Schwarz on its other $`p-1`$ coordinates. Both $`D`$ and $`D^*`$ have norm at most $`\cos^2(\pi/p)`$ on the orthogonal complement of the constants. Compression and unitarity therefore give $`B_0^*B_0=I-K^*K\succeq c p^{-3}I`$ and $`CC^*=I-KK^*\succeq c p^{-3}I`$. Applying their Moore–Penrose inverses recovers the internal Green matrix from the external response. Operator-norm error at most $`p^{-6}`$ in $`S(1)`$ gives error $`O(p^{-3})`$ in $`T_j/p`$, using $`\|M^{-j}-\Pi\|\le1`$. This still permits rounding through $`n`$ since $`4^n\le4p^2`$. Measuring just the scalar phase of the determinant uses several frequencies. [All-port convention and the phase-only measurement](the-total-physical-scattering-phase-determines-the-binary-collision-count.md)

## The estimate still needed at the first binary width

At high order, (1) identifies the finite-group collision bound with the uniform estimate $`T_n\ll p^{1-\delta}`$ for some fixed $`\delta>0`$. The complete-cycle estimate above gives a uniform spectral-radius bound $`e^{-1/20}`$ on every nonconstant Fourier cycle of the **closed** walk. At $`n`$ the trace also sees the first $`n`$ consecutive weights on those cycles. Bounding their mean with a fixed exponential rate is the outstanding step. In particular the recovery formula measures precisely the term at issue even when the later circuits are negligible. The fractal uncertainty theorem of Dyatlov and Jin bounds resonances for open quantum baker maps using their trapped sets. An estimate of the needed strength for these affine transports would require an arithmetic argument at the shorter width. [Finite-group collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md) · [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://arxiv.org/abs/1608.02238)
