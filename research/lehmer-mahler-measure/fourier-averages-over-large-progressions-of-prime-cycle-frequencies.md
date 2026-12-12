# Fourier averages over large progressions of prime-cycle frequencies

Let $`p`$ be prime, $`x\in\mathbb F_p^\times`$, $`1\le n\le\mathop{\mathrm{ord}}_p(x)`$, and write $`e_p(z)=\exp(2\pi i z/p)`$. Let $`P=y+\sum_{j=1}^r[0,L_j-1]a_j`$ be a proper progression of frequencies, so $`V=|P|=\prod_j L_j`$. Put

```math
 D=\log(2p/V),\qquad u=\left(\frac{D}{n}\right)^{1/4}
                             +\left(\frac{D}{\log p}\right)^{1/2}.
```

For every choice of complex coefficients and every prime,

```math
 \frac1V\sum_{\xi\in P}\left|\sum_{i=0}^{n-1}c_i e_p(\xi x^i)\right|^2
                 \ll_r n u \sum_{i=0}^{n-1}|c_i|^2.                    \qquad (1)
```

In particular, for $`n\asymp\log p`$ and $`V=p^{1-o(1)}`$ the mean square of $`S(\xi)=n^{-1}\sum_{i<n}e_p(\xi x^i)`$ on every such fixed-rank progression tends uniformly to zero. The progression may be translated or dilated arbitrarily.

## Bounding the second moment

Write $`\mu_P`$ for the uniform probability measure on $`P`$. A uniform integer on $`[0,L-1]`$ is pointwise dominated by twice the law of $`\lfloor(L-1)/2\rfloor+U-U'`$, where $`U,U'`$ are independent uniform integers on that same interval. At each required digit its probability is at least $`1/(2L)`$ by the triangular difference count. Taking independent coordinates and applying the progression map gives $`\mu_P\le2^r\nu`$, where

```math
 |\widehat\nu(z)|=\prod_{j=1}^r
    \left|\frac1{L_j}\sum_{\ell=0}^{L_j-1} e_p(\ell a_jz)\right|^2.
```

Let $`\delta_j=1/(10r L_j)`$ and let $`B`$ consist of the residues $`z`$ with $`\|a_j z/p\|\le\delta_j`$ for all $`j`$, where $`\|\cdot\|`$ is distance to the nearest integer. After the translation phase is removed, every summand in $`\widehat\mu_P(z)`$ has argument of magnitude at most $`2\pi/10`$ on $`B`$. Thus $`|\widehat\mu_P|\ge1/2`$ there, and Parseval gives $`|B|\le4p/V`$. Moreover $`B+B`$ lies in the box with radii $`2\delta_j`$. Partition each centered coordinate interval in that box into at most five pieces of length $`\delta_j`$. The preimage of each nonempty product cell is contained in one translate of $`B`$ by subtracting a representative. Hence $`|B+B|\le5^r|B|`$.

Green–Ruzsa encloses $`B`$ in a coset progression of rank $`O_r(1)`$ and size $`O_r(p/V)`$. When $`V`$ exceeds a constant depending only on $`r`$, its subgroup must be trivial, so its coordinate volume is $`O_r(p/V)`$. The every-prime fixed-rank occupation theorem bounds the number of $`i<n`$ with $`x^i`$ in any translate of this progression by $`O_r(nu)`$. For smaller $`V`$ the trivial bound proves (1), enlarging the constant at the finitely many small primes if necessary. [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2) · [Every-prime occupation bound, equation (1)](how-often-powers-visit-a-fixed-rank-progression-at-every-prime.md)

Partition the centered phase coordinates of all residues into intervals $`[h_j\delta_j,(h_j+1)\delta_j)`$, $`h_j\in\mathbb Z`$, clipped at the endpoints of $`[-1/2,1/2)`$. On a product cell the geometric sum formula bounds $`|\widehat\nu(z)|`$ by $`C_r\prod_j(1+|h_j|)^{-2}`$. For fixed $`v\in\mathbb F_p`$ the points $`z=x^i-v`$ in each cell number $`O_r(nu)`$, since the cell again lies in a translate of $`B`$. The product weights sum to a constant depending only on $`r`$, so

```math
        \sup_{v\in\mathbb F_p}\sum_{i=0}^{n-1}|\widehat\nu(x^i-v)|
                   \ll_r n u.                                          \qquad (2)
```

Expanding the second moment with the majorant $`2^r\nu`$ gives a matrix with entries $`\widehat\nu(x^i-x^j)`$. By (2), the absolute values in every row and column sum to $`O_r(nu)`$. Using $`2|c_i c_j|\le |c_i|^2+|c_j|^2`$ proves (1).

## Frequency sets with many additive quadruples

Fix $`0<z\le1`$, $`c_0>0`$ and $`K\ge1`$. There are $`\eta,\rho>0`$, depending only on these constants, with the following property for every sufficiently large prime. If $`c_0\log p\le n\le\mathop{\mathrm{ord}}_p(x)`$ and $`T\subseteq\mathbb F_p`$ satisfies

```math
 |T|\ge p^{1-\eta},\qquad E(T)=\#\{(a,b,c,d)\in T^4:a+b=c+d\}\ge |T|^3/K ,
```

then at least $`\rho |T|`$ of its frequencies have $`|S(\xi)|<z`$. In particular, for $`z<1`$ the mean on $`T`$ of the signed power graph's Laplacian eigenvalue $`\lambda_\xi=1-\mathop{\mathrm{Re}}S(\xi)`$ is at least $`\rho(1-z)`$.

Indeed, Balog–Szemerédi–Gowers supplies $`T'\subseteq T`$ of size at least $`\rho_0(K)|T|`$ and bounded doubling. Green–Ruzsa encloses it in a coset progression of bounded rank and size at most $`C_K|T|`$. If its subgroup is the whole field, use $`P=\mathbb F_p`$ viewed as the proper rank-one progression of length $`p`$. Otherwise it is already a proper progression $`P`$. In either case $`\rho_0|T|\le |P|\le C_K|T|`$. By (1), the proportion in $`P`$ with $`|S|\ge z`$ is $`O_K(u/z^2)`$. Since $`D\le\eta\log p+O_K(1)`$, choosing $`\eta`$ sufficiently small makes this less than $`\rho_0/(2C_K)`$. At least $`\rho_0|T|/2`$ points of $`T'`$ therefore satisfy the desired strict inequality. [Balog–Szemerédi–Gowers, Theorem 1.6](https://arxiv.org/pdf/math/0701585#page=2)

## Doubling of low-frequency sets at every intermediate radius

Write

```math
 T_v=\left\{\xi\in\mathbb F_p:
        \left(\frac1n\sum_{i=0}^{n-1}\|\xi x^i/p\|^2\right)^{1/2}\le v\right\}.
```

Then $`T_v+T_v\subseteq T_{2v}`$ by the triangle inequality. If $`v\le1/(2\pi)`$, every $`\xi\in T_v`$ has $`\mathop{\mathrm{Re}}S(\xi)\ge1-2\pi^2 v^2\ge1/2`$. At widths $`n\ge c_0\log p`$, whenever $`|T_v|=p^{1-o(1)}`$ in this range, $`|T_v+T_v|/|T_v|\to\infty`$. Otherwise Cauchy–Schwarz would give $`E(T_v)\ge |T_v|^4/|T_v+T_v|`$ and the preceding result with $`z=1/2`$ would force some $`|S(\xi)|<1/2`$. This deduction is uniform in $`v`$ for any given lower bound $`|T_v|\ge p^{1-o(1)}`$.

In particular, suppose along a sequence with $`n\ge c_0\log p`$ and $`n\le\mathop{\mathrm{ord}}_p(x)`$ there are small cuts $`A`$ of size $`k=p^{o(1)}`$ and escape probability $`\phi=\Phi(A)\to0`$ for the equally weighted signed jumps $`\pm x^i`$. Give $`\xi`$ probability $`|\widehat{1_A}(\xi)|^2/(pk)`$, where the transform is unnormalized. By Parseval this is a probability law with point masses at most $`k/p`$. Its mean of $`\lambda_\xi`$ equals $`\phi`$ by the autocorrelation formula for $`1_A`$. Since $`1-\cos(2\pi t)\ge8\|t\|^2`$, Markov gives $`|T_{\sqrt\phi}|\ge 7p/(8k)`$. In particular

```math
     \inf_{\sqrt\phi\le v\le1/(2\pi)}
              \frac{|T_{2v}|}{|T_v|}\longrightarrow\infty,\qquad
     \log(1/\phi)=o(\log k).                                           \qquad (3)
```

For the last conclusion double the radii from $`\sqrt\phi`$ up to the fixed upper endpoint. There are $`\log(1/\phi)/(2\log2)+O(1)`$ such steps, and their product of size ratios is at most $`8k/7`$. Thus small cuts would require unbounded doubling throughout this entire range of frequencies on the same prime and multiplier.

## Exponential tails and the return probability inside a progression

Fix $`0<c_0\le C_0`$, a rank $`r`$, a threshold $`0<z<1`$ and $`\varepsilon>0`$. Suppose $`c_0\log p\le n\le C_0\log p`$ and $`n\le\mathop{\mathrm{ord}}_p(x)`$. Let $`b`$ be the maximum number of sites among the first $`n`$ powers whose binary sums are distinct. There are $`\eta,\gamma>0`$ such that outside $`O(X^\varepsilon)`$ primes per dyad the following statements hold simultaneously. All constants in the exceptional count may depend on the fixed parameters. Take any proper rank-$`r`$ frequency progression $`P`$ of size $`V\ge p^{1-\eta}`$ and any complex weights $`|w_i|\le1`$. For an absolute $`c>0`$,

```math
 \frac1V\#\left\{h\in P:
   \left|\sum_{i\lt n} w_i e_p(hx^i)\right|\ge zn\right\}
 \le 8\exp(-c z^2 b).                                                   \qquad (4)
```

There is also a comparison at the actual return probability, uniformly along sequences of the remaining marks with $`b=o(n)`$. Let $`f(h)`$ be either the $`k`$th power of the lazy-walk eigenvalue $`(1+\mathop{\mathrm{Re}}S(h))/2`$, for any integer $`0\le k\le n\exp(\gamma n/b)`$, or the squared absolute characteristic function of the fair binary sum. Write $`J=\mathbb E_{h\in\mathbb F_p} f(h)`$. This is respectively the probability of return in $`k`$ steps or of a collision of two independent binary sums. Then

```math
 \mathbb E_{h\in P} f(h)\le e^{o(b)}J,
 \qquad \mathbb E_{h\in P} f(h)\ge 2^{-r}J
      \quad\text{if }P=\sum_{j=1}^r[-m_j,m_j]a_j.                      \qquad (5)
```

In particular (5) applies at $`k=n`$. The lower bound uses the displayed integer-centered parameterization. The upper bound also holds for all its translates. The every-prime estimate $`b\gg n(\log\log n/\log n)^3`$ shows that (4) supplies stretched exponential decay even on progressions occupying a polynomially small fraction of the field. [Every-prime rank bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

### Which short sums can the progression detect?

Write $`a>0`$ for a small constant. The geometric sum formula puts all $`y`$ with $`|\widehat\mu_P(y)|>p^{-a}`$ in $`B'=\{y:\|a_jy/p\|\le p^a/L_j\ \text{for all }j\}`$. Using the inner cells in the proof of (2) gives $`|B'|\ll_r p^{ra}p/V`$. Partitioning the doubled box at the enlarged coordinate widths gives $`|B'+B'|\le5^r|B'|`$, also when a coordinate covers a whole circle. Green–Ruzsa encloses $`B'`$ in a progression of rank at most $`t=t(r)`$ and volume $`\ll_r p^{ra+\eta}`$. Here $`ra+\eta<1/2`$ excludes the whole-field subgroup. Since $`0\in B'`$, its enclosing progression's centered difference contains $`B'`$ with at most $`2^t`$ times the original volume.

For a small fixed $`\lambda>0`$ consider marks with $`b<\lambda n`$. The first $`b+1`$ sites give a signed binary difference vanishing at $`x`$. Trim initial powers and normalize the leading sign. A monic irreducible factor with root $`\alpha`$ reduces to $`x`$; it is a unit and every conjugate has modulus at most two. Across the dyad, pooling all such factors before reduction costs at most $`X^{O_{C_0}(\lambda)+o(1)}`$ labels. There are only logarithmically many widths. For fixed $`0<\rho<1/4`$ discard prime divisors of all nonzero norms of signed integer words at these labels of width at most $`n`$ and coefficient absolute sum at most $`\rho n`$. There are at most $`\exp(O(\rho\log(2/\rho)n))`$ words per label by counting signs and multiplicities. Each log norm is $`O(n^2)`$ by the conjugate bound. At a surviving mark all binary equalities on a prefix of length $`\lfloor\rho n\rfloor`$ lift. Its maximum native dissociated size is at most $`b`$. Partitioning into consecutive blocks of this length gives $`b\le B\le (2/\rho+1)b`$ for the native rank $`B`$ on the full window. The lower bound follows by reducing native equalities.

Keep only pooled labels with $`B\le(2/\rho+1)\lambda n`$. Set $`R_\alpha=\lfloor n\exp(\gamma n/B)\rfloor`$. The number of distinct native values of integer words of width at most $`n`$ and coefficient absolute sum at most $`R_\alpha`$ is bounded by

```math
 \sum_{j=0}^B 2^j\binom nj\binom{R_\alpha}j
 \le \exp\big(O(B\log(2+n/B)+\gamma n)\big).                            \qquad (6)
```

A minimum-cost, lexicographically first signed representation has dissociated support. A relation on that support would replace an occupied subword by a cheaper or earlier one. Counting the sites, signs and positive multiplicities gives (6), with the exponential estimate following from $`\binom uv\le(eu/v)^v`$. [Signed word-ball proof](small-cuts-with-small-intrinsic-diameter-in-a-prime-cycle.md#signed-word-balls-and-the-number-of-small-eigenvalues)

Choose one representative per native value. Discard the prime divisors of the nonzero norms of every sum of $`t+1`$ such representatives with integer coefficients of magnitude at most $`C_r(2X)^{ra+\eta}`$. Include the one-word tests by setting other coefficients to zero. The log norm of each test is $`O_r(n^2)`$, since $`\log R_\alpha=O(n)`$. By (6) the total dyadic prime cost, including the prefix tests, is bounded by

```math
 X^{\,O_{r,C_0}(\rho\log(2/\rho)+(\lambda/\rho)\log(2+\rho/\lambda)
                            +\gamma+ra+\eta)+o(1)}.
```

Every relative choice here can be made with a strict margin. First take $`a,\rho`$ small in terms of $`\varepsilon,r,C_0`$, then $`\gamma`$ small compared with $`a/C_0`$ and the sieve budget. Take $`\lambda`$ sufficiently small compared with $`\rho,a,z`$ and the degree cutoff used below. Finally take $`\eta`$ sufficiently small for the sieve and the large-rank case of (4).

At a remaining mark the one-word tests preserve every binary equality, hence $`B=b`$. For all words in (6) reducing into $`B'`$, their native values belong to one rational subspace $`W\subset\mathbb Q(\alpha)`$ of dimension at most $`t`$. Indeed for any $`t+1`$ of them, choose columns of integer coordinates in the centered difference progression. A minimally dependent set of columns has a nonzero relation given by minors of size at most $`C_r(2X)^{ra+\eta}`$ by the box volume. A zero column is handled with coefficient one. Reduction annihilates this relation and the norm sieve lifts it. Representatives having equal native values also have equal reductions. [Determinant and rank details](how-much-of-a-small-cut-can-lie-in-arithmetic-progressions.md#a-simultaneous-sieve-for-short-integer-combinations)

Put $`d=[\mathbb Q(\alpha):\mathbb Q]`$ and $`H=\log M(\alpha)`$. We have $`H\ll b/n`$ for sufficiently small $`\lambda`$. This is immediate for torsion and otherwise follows from the native lower bound $`B\gg n\min(1,H)`$. For any chosen fixed $`d_0`$ we can ensure $`d>d_0`$ by taking $`\lambda`$ small. The conjugate bound makes the list of monic factors of degree at most $`d_0`$ finite. Torsion factors on it have bounded reduced orders, and every other factor has positive measure exponent and hence positive native rank density. In particular $`d\to\infty`$ along the sequences in (5). [Native rank and measure](periodic-dissociated-powers-and-the-mahler-gap.md)

In the embeddings of the field use the norm $`\max_\sigma |\sigma v|/\max(1,|\sigma\alpha|^{n-1})`$. Every native endpoint in (6) has norm at most $`R_\alpha`$. Distinct endpoints have distance at least $`e^{-(n-1)H/d}`$ by the nonzero integer norm of their difference. The real span of the embedded $`W`$ has dimension at most $`t`$. Packing disjoint balls of half this separation in that span bounds the number of modular endpoints in $`B'`$ by

```math
 N_W=\big(1+2 R_\alpha e^{(n-1)H/d}\big)^t .                           \qquad (7)
```

The every-prime rank bound gives $`\log n+n/b=o(b)`$. Thus $`\log N_W=o(b)`$ if $`b=o(n)`$. Throughout $`b<\lambda n`$, by choosing $`d_0`$ sufficiently large in terms of $`r,z`$, the log of (7) is at most $`z^2b/256`$ for all sufficiently large primes.

### Sampling the spectrum

If $`f\ge0`$ has Fourier support in the modular word ball of radius $`R_\alpha`$, every coefficient has magnitude at most its constant coefficient $`J=\mathbb E f`$. Split the expansion according to $`B'`$. By (7),

```math
 \mathbb E_P f\le N_W J+p^{-a}\sum_y|\widehat f(y)|,                   \qquad (8)
```

where $`\widehat f`$ uses uniform averaging in its Fourier coefficients. The two functions in (5) have nonnegative Fourier coefficients summing to one, with support inside the given radius. Each coefficient is at most $`J`$, so (6) gives $`J\ge\exp(-O(b\log(2+n/b)+\gamma n))`$. Along $`b=o(n)`$ the small choice of $`\gamma`$ ensures $`p^{-a}=o(J)`$. This proves the upper bound in (5). On an integer-centered progression take the image of independent differences of two uniform digits in $`[0,m_j]`$ in each coordinate. This law is at most $`2^r\mu_P`$ pointwise and its Fourier transform is nonnegative. Averaging either test against it gives at least its constant term, proving the lower bound.

For (4), split the event into four sectors and rotate the weights in a nonempty sector $`T\subset P`$ so that the real part of the sum is at least $`zn/2`$. Put $`v_i=\mathbb E_T\mathop{\mathrm{Re}}(w_i e_p(hx^i))`$. Translating the indices of a largest dissociated list by each possible index difference and restricting to $`[0,n)`$ counts every site exactly $`b`$ times among $`2n-1`$ translates. Some resulting dissociated list $`I`$ therefore has $`\sum_{i\in I}v_i\ge zb/4`$. With $`s=z/8`$, consider $`f(h)=\prod_{i\in I}(1+s\mathop{\mathrm{Re}}(w_i e_p(hx^i)))`$. Dissociation gives $`J=1`$ and the total absolute coefficient sum is at most $`(1+s)^b`$. The inequality $`\log(1+u)\ge u-u^2`$ for $`|u|\le1/2`$ gives $`\mathbb E_T\log f\ge z^2 b/64`$.

For $`b\ge\lambda n`$, use $`J=1`$ and Jensen to get $`|T|/V\le p^\eta e^{-z^2 b/64}`$, absorbing the first factor with $`\eta<c_0\lambda z^2/128`$. For $`b<\lambda n`$, use (8) and take $`\lambda C_0\log(1+s)<a/2`$. The local average is at most $`2\exp(z^2 b/256)`$ by (7). Jensen on $`T`$ and summation over the four sectors now give (4).
