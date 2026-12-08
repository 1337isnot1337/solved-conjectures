# When two geometric walks have the same dyadic relation code

At a positive proportion of primes in every sufficiently large dyad there are marks $`x,y=x^2`$ of the same order above $`\sqrt p`$ with the following property. At $`n=\lceil\log_2p\rceil`$, take every pair of binary words with equal endpoint at $`x`$, subtract their digit vectors, and take their span in $`(\mathbb Z/4)^n`$. Doing the same at $`y`$ gives **exactly the same submodule**. Nevertheless their negative log collision probabilities $`E_n`$ satisfy
```math
       \limsup E_n(x)/n\le 2\ln\tau\lt 1/3,\qquad
       \liminf E_n(y)/n>1/2,                                           \tag{1}
```
where $`\tau=1.17628\ldots`$ is Lehmer's Salem number. In particular the dual codes and all their weight distributions agree. Taking a span discards information. Recording the individual true differences modulo four retains the exact signed difference vectors, since their entries are $`-1,0,1`$.

## An explicit pair and a certificate for its true returns

For a monic degree-$`d`$ polynomial $`P`$ write $`K_{P,r,N}`$ for the kernel of the remainder map
```math
    (\mathbb Z/2^r)^N\longrightarrow(\mathbb Z/2^r)[T]/(P),\qquad
    c\longmapsto\sum_{i=0}^{N-1}c_iT^i .                                \tag{2}
```
If $`P`$ is the minimal polynomial of $`z`$, this computes congruences in the order $`\mathbb Z[z]/2^r\mathbb Z[z]`$. Congruent monic polynomials have identical remainder maps in the power basis at every width, including all translates of every polynomial test. Conversely at width $`d+1`$ the kernel identifies the reduction of $`P`$ as its unique monic element of degree $`d`$.

The minimal polynomial of $`\tau`$ is $`P_0=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. Put $`\beta=\tau^2`$, $`\gamma=\tau^4`$. All positive powers of $`\tau`$ have degree ten. Indeed, if two conjugates coincide after powering, conjugate the first to $`\tau`$. The second then has the same modulus as $`\tau`$, which is the unique expanding conjugate. Define $`P_1,P_2`$ to be the minimal polynomials of $`\beta,\gamma`$. Squaring the roots twice gives
```math
 P_1=T^{10}-T^9-T^7+T^6-T^5+T^4-T^3-T+1,\qquad
 P_2=P_1-4(T^6+T^4).                                                     \tag{3}
```
In particular the two remainder codes coincide modulo four at all widths and separate modulo eight at width eleven. [The degree-ten source and its binary growth](isospectral-binary-affine-walks-with-different-logarithmic-growth.md)

For $`N\ge37`$ even the spans of the true native differences equal the whole corresponding kernel modulo four. Every ternary multiple of $`P_i`$ is the difference of two binary words with equal endpoint. For $`P_1`$ use its shifts, since $`P_1`$ itself is ternary. For $`P_2`$, use the following cofactors $`A,C`$ in increasing coefficient order:
```math
\begin{aligned}
 A&=(-1,0,1,1,-1,-1,0,1),
 \\ C&=(1,0,-1,-1,1,1,1,-2,-1,0,3,0,-1,-2,1,1,1,-1,-1,0,1).
\end{aligned}
```
Direct convolution gives $`\|P_2A\|_\infty=\|P_2C\|_\infty=1`$ for the coefficient norms. Encode a binary polynomial $`\sum a_jT^j`$ by the integer $`\sum a_j2^j`$. Modulo two, $`A`$ has encoding $`189`$, the remainder of $`C`$ by $`A`$ has encoding $`47`$, and the next remainder has encoding $`1`$. Thus the Sylvester matrix of the degree-seven and degree-twenty cofactors is invertible modulo two and modulo four. The shifts $`T^jA`$ for $`0\le j<20`$ and $`T^jC`$ for $`0\le j<7`$ span all cofactor polynomials of degree below $`27`$ modulo four. Multiplying by $`P_2`$ proves the assertion at width $`37`$. Shifting that entire window supplies all cofactor monomials through degree $`N-11`$. Monic division shows that these account for the full kernel (2).

For a fixed monic unit $`z`$ of degree $`d`$ let $`H_z=\ln M(z)`$. At every sufficiently large prime admitting a reduction of $`z`$ with $`H_z<\ln2`$, all true binary word equalities at width $`n=\lceil\log_2p\rceil`$ are precisely the native ones. Indeed, for each signed difference $`G`$ of degree below $`n`$ its nonzero norm satisfies $`|N(G(z))|\le n^d e^{(n-1)H_z}<p`$. The number of native endpoints is at most $`(C_z n)^d e^{nH_z}`$. In the archimedean embedding space their coordinates have size at most $`n\max(1,|\sigma z|)^{n-1}`$. Cells of sufficiently small fixed side contain at most one endpoint by the integer norm of a difference. Cauchy–Schwarz now gives $`E_n(z)\le nH_z+O_z(\ln n)`$.

For the other direction put $`\Theta(v)=\sum_{j\in\mathbb Z}e^{-vj^2}`$. The reflected Gaussian collision estimate at stride one gives
```math
             E_n(z)/n\ \ge\ \ln\!\left[\Theta(1)/\Theta(e^{2H_z})\right].
                                                                         \tag{4}
```
For $`\beta,\gamma`$ the heights are $`2\ln\tau,4\ln\tau`$, both below $`\ln2`$. Substitution in $`P_0`$ gives $`47/40<\tau<59/50`$ and hence $`e^{2H_\gamma}=\tau^8>18/5`$. The right side in (4) exceeds $`\ln[(1+2/e+2/e^4)/(1+2/(e^{18/5}-1))]>1/2`$. This proves (1). [Finite reflected Gaussian estimate, equation (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

To obtain both marks at one prime, apply Chebotarev to the complex-conjugation class in the normal closure of $`\mathbb Q(\tau,i)`$. It fixes the chosen real root of $`P_0`$ and acts nontrivially on $`i`$. Thus a positive fraction of every sufficiently large prime dyad admits a root $`a`$ and has $`p\equiv3\bmod4`$. Put $`x=a^2`$ and $`y=a^4`$. The order of $`x`$ is odd, so $`y`$ has the same order. For any fixed nontorsion unit $`z`$, the primes $`X<p\le2X`$ where some reduction has order at most $`Z=\sqrt X/(\ln X)^2`$ divide the nonzero product of the norms of $`z^j-1`$ for $`1\le j\le Z`$, of logarithmic size $`O_z(Z^2)`$. Ford's shifted-prime divisor estimate excludes a further $`o(X/\ln X)`$ primes with an order in $`(Z,\sqrt{2X}]`$. Applying this to $`\beta`$ yields the asserted common order above $`\sqrt p`$. [Dyadic order sieve and Ford's estimate](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#a-positive-proportion-at-orders-above-the-square-root)

## What arbitrary dyadic precision could miss

If Lehmer's conjecture fails, fix any sequence of positive integer precisions $`r_i\to\infty`$. There are pairs $`\beta_i,\gamma_i`$ of nontorsion units of the same degree such that $`H_{\beta_i}\to0`$, $`1/4\le H_{\gamma_i}<1/2`$, and their full maps (2) agree modulo $`2^{r_i}`$ at **every width**. For each fixed $`i`$ the ordinary collision comparisons above hold at every sufficiently large common reduction coming from the source below. A positive proportion of each sufficiently large prime dyad supplies both marks at orders above $`\sqrt p`$, one a power of the other. The dyad threshold and the proportion may depend on $`i`$. On a diagonal sequence the first collision exponent per site tends to zero and the second stays at least $`\ln[\Theta(1)/\Theta(e^{1/2})]>0`$. Here the conclusion concerns the congruence maps. The extra equality for spans of true relations in the explicit pair used its separate cofactor certificate.

To see this, first choose units of arbitrarily small positive $`H`$ for which all positive powers generate the same field. Starting with an arbitrary near-one algebraic integer from Lehmer's negation, its minimal polynomial can be taken monic with unit constant coefficient since its measure is below two. If $`K=\mathbb Q(\alpha)`$ and $`E=\mathbb Q(\alpha^s)`$ is proper, put $`e=[K:E]`$. Each of the $`e`$ conjugates over $`E`$ differs from $`\alpha`$ by an $`s`$-th root of unity. Therefore $`N_{K/E}(\alpha)=\zeta\alpha^e`$ is a nontorsion unit of degree at most $`[K:\mathbb Q]/e`$. Its absolute logarithmic Weil height is $`e h(\alpha)`$, so its logarithmic Mahler measure is at most $`H_\alpha`$. Replacing by this norm strictly decreases the degree until every positive power generates the same field.

For a monic polynomial $`P(T)=A_0(T^2)+T A_1(T^2)`$ of degree $`d`$, the monic polynomial whose roots are the squared roots of $`P`$, with multiplicity, is
```math
 S(P)(T)=(-1)^d\bigl(A_0(T)^2-T A_1(T)^2\bigr).
```
It satisfies $`S(P)\equiv P\bmod2`$. Coefficientwise $`P\equiv Q\bmod 2^r`$ implies $`S(P)\equiv S(Q)\bmod 2^{r+1}`$ for monic inputs of the same degree and $`r\ge1`$, by expanding the squares. Consequently all iterates $`S^j(P)`$ with $`j\ge r-1`$ agree modulo $`2^r`$. Take a power-stable unit $`\alpha_i`$ with $`0<H_i<2^{-2r_i}`$. Its iterated polynomials remain irreducible of the same degree and their heights are exactly $`2^jH_i`$. Use indices $`r_i-1`$ and the first $`J_i`$ with $`2^{J_i}H_i\ge1/4`$, respectively. For all sufficiently large $`i`$ the second index is larger than the first. For each fixed $`i`$, take primes splitting completely in the fixed normal closure of $`\mathbb Q(\alpha_i)`$ and apply the order sieve above to the two units. The norm bound and (4) give the diagonal assertion.

## When the code recovers the polynomial

For distinct monic irreducibles $`P,Q`$ of the same degree $`d`$ congruent modulo $`2^r`$, put $`\Delta(P)=d\ln d-\ln|\mathrm{disc}(P)|`$. Then
```math
 r\ln2\ \le\ \ln 2+\frac{\Delta(P)+\Delta(Q)}{2d}
                  +(2-1/d)(H_P+H_Q).                                    \tag{5}
```
Indeed $`Q=P+2^rR`$ makes $`2^{rd}`$ divide the nonzero resultant. Apply Hadamard's determinant bound to the Vandermonde matrix of the $`2d`$ roots of $`PQ`$. The row at a root $`z`$ has Euclidean norm at most $`\sqrt{2d}\max(1,|z|)^{2d-1}`$. Dividing the determinant bound by $`\sqrt{|\mathrm{disc}(P)\mathrm{disc}(Q)|}`$ bounds the absolute resultant, proving (5). In particular $`2^r>2d e^{4B}`$ suffices to recover any monic irreducible of known degree $`d`$ and $`H_P\le B`$ from (2) at width $`d+1`$, since both discriminants have absolute value at least one. This is effective by enumerating coefficients bounded by $`\binom dj e^B`$. For full-degree squaring $`\mathbb Z[\alpha^2]\subseteq\mathbb Z[\alpha]`$ gives $`|\mathrm{disc}(S(P))|\ge|\mathrm{disc}(P)|`$ by the index formula. Thus a distinct squared polynomial agreeing to precision $`r`$ forces $`\Delta(P)/d\ge(r-1)\ln2-6H_P`$.
