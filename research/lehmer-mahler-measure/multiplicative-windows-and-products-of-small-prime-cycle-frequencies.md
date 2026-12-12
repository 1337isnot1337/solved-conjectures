# Multiplicative windows and products of small prime-cycle frequencies

Let $`p`$ be prime and $`e_p(y)=\exp(2\pi i y/p)`$. For any fixed $`\delta>0`$ and rank $`r`$, averaging an additive walk's Fourier transform on a multiplicative progression of size at least $`p^\delta`$ gives its global average with error $`O(p^{-c(\delta,r)})`$. This holds at every prime and at every time. A power graph with small binary rank has small frequencies that represent every nonzero residue both as a ratio and as a product, with explicit Laplacian eigenvalue bounds in each case.

## Heat averages on multiplicative windows

A proper multiplicative coset progression is a set $`P=uH\prod_{j=1}^r\{g_j^i:0\le i\lt L_j\}`$ in $`\mathbb F_p^\times`$, where $`H`$ is a subgroup and the $`\prod_j L_j`$ resulting cosets are distinct. If $`|P|\ge p^\delta`$ with $`0<\delta<1`$, then

```math
 \max_{z\ne0}\left|\frac1{|P|}\sum_{h\in P}e_p(zh)\right|
       \ll_{\delta,r}p^{-c},\qquad c=c(\delta,r)>0.                    \qquad (1)
```

Take $`\kappa=\delta/(4\max(1,r))`$ and form $`A`$ from the same subgroup and generators, with initial factor $`1`$ and side lengths $`L'_j=\max(1,\lfloor L_jp^{-\kappa}\rfloor)`$. Properness gives $`|A|\ge 2^{-r}p^{-r\kappa}|P|>p^{\delta/2}`$ for sufficiently large $`p`$. Multiplication by one element of $`A`$ changes the uniform law on $`P`$ by at most $`r p^{-\kappa}`$ in total variation by coupling the uniform coordinates on their shifted intervals and keeping the subgroup coordinate uniform. A side of length one in $`A`$ produces no shift. Averaging over $`m=\lceil4/\delta\rceil`$ independent such multipliers changes the law by at most $`mr p^{-\kappa}`$. The $`m+1`$ independent source sets $`zP,A,\ldots,A`$ all have size greater than $`p^{\delta/2}`$ and the product of their sizes exceeds $`p^{1+\delta/2}`$. Bourgain's multilinear exponential-sum theorem bounds the absolute mean of $`e_p`$ of their product by $`p^{-c'}`$ for some $`c'>0`$ depending only on $`\delta`$. This proves (1), including the subgroup case. [Bourgain, *Multilinear exponential sums in prime fields under optimal entropy condition on the sources*](https://doi.org/10.1007/s00039-008-0691-6) · [Statement of the prime-field estimate, Theorem A](https://www.ias.edu/sites/default/files/math/avi/Bourgain_expon2.pdf#page=1)

For any probability law $`\mu`$ on $`\mathbb F_p`$ write $`\widehat\mu(h)=\sum_y\mu(y)e_p(hy)`$. The global average is $`\mu(0)`$, and expansion gives

```math
 \left|\frac1{|P|}\sum_{h\in P}\widehat\mu(h)-\mu(0)\right|
        \ll_{\delta,r}(1-\mu(0))p^{-c}.                                \qquad (2)
```

In particular (2) samples the return probability of a walk after any number of steps. It samples the collision probability of any random sum by taking the difference of two independent copies. For $`P=\{hx^j:0\le j\lt L\}`$ it holds for every $`h\ne0`$ and every $`p^\delta\le L\le\mathop{\mathrm{ord}}_p(x)`$.

The distinction between polynomial and logarithmic windows occurs on the power graph itself. Its labeled jumps are $`\pm x^i`$ for $`0\le i\lt n`$. The nonlazy normalized Laplacian and the half-lazy walk have respective eigenvalues

```math
 \lambda_h=1-\frac1n\sum_{i=0}^{n-1}\cos(2\pi h x^i/p),\qquad
 \Lambda_h=1-\lambda_h/2 .
```

At $`x=2`$ and $`n=\lceil\log_2 p\rceil`$, the first $`n-1`$ positions have distinct binary sums. The global mean of $`\Lambda_h^n`$ is at most $`((1+e^{-1})/2)^{n-1}`$. Yet $`n\lambda_1\le (2\pi^2/p^2)\sum_{i<n}4^i\le8\pi^2/3`$, so $`\Lambda_1^n`$ stays above an absolute positive constant as $`p`$ grows. The mean of this nonnegative heat on $`\{2^j:0\le j\lt L\}`$ is therefore $`\gg1/L`$ for every $`L\le\mathop{\mathrm{ord}}_p(2)`$. This rules out a polynomial absolute error at every admissible subpolynomial length $`L=p^{o(1)}`$. In particular $`L=n`$ is admissible at every odd prime since $`p\mid 2^k-1`$ implies $`2^k\ge p+1`$. [Global heat bound at exactly the word length](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md#one-return-probability-at-exactly-the-word-length)

## Which residues can two small modes represent?

For any list of $`n\asymp Q=\ln p`$ jumps in $`\mathbb F_p`$ define $`\lambda_h,\Lambda_h`$ by the same formulas with the given jumps in place of $`x^i`$. Let $`b`$ be the largest number of positions whose binary sums are all distinct. Assume $`1\le b=o(n)`$ along a sequence of primes. For fixed $`0<\sigma<1`$ put

```math
 t=\lfloor n\exp(2\sigma Q/b)\rfloor,\qquad w(h)=\Lambda_h^{2t},\qquad
 J=p^{-1}\sum_h w(h),\qquad T=\{h\ne0:\lambda_h\le2Q/t\}.
```

The signed word-ball bound gives $`J\ge p^{-\sigma-o(1)}`$: two independent time-$`t`$ endpoints both put at least half their mass in a common ball of size at most $`p^{\sigma+o(1)}`$, and their collision probability is $`J`$. Thus at $`\sigma<c(\delta,r)`$ the mean of $`w`$ on **every** progression in (1) is $`(1+o(1))J`$. The same holds uniformly at all earlier integer heat times by monotonicity of the global mean. [Signed word balls and the small-eigenvalue estimate (8)](small-cuts-with-small-intrinsic-diameter-in-a-prime-cycle.md#signed-word-balls-and-the-number-of-small-eigenvalues)

For every fixed $`k`$ and every choice of nonzero $`g_1,\ldots,g_k`$, one has

```math
 \#\{h:g_1h,\ldots,g_kh\in T\}\ge p^{1-k\sigma-o(1)}
                       \quad (k\sigma<1).                               \qquad (3)
```

Indeed $`w(h)=\sum_y a_y e_p(hy)`$ with $`a_y\ge0`$, $`\sum a_y=1`$ and $`a_0=J`$, since $`w`$ is the transform of the time-$`2t`$ endpoint. In $`p^{-1}\sum_h\prod_jw(g_jh)`$ the zero tuple contributes $`J^k`$ and every other surviving tuple contributes nonnegatively. After removing $`h=0`$, each term with an argument outside $`T`$ is at most $`e^{-2Q}`$, by $`\Lambda_h^{2t}\le e^{-t\lambda_h}`$. This gives (3). In particular every residue $`g\ne0`$ has at least $`p^{1-2\sigma-o(1)}`$ ordered representations as a **ratio** of members of $`T`$ when $`\sigma<1/2`$. For the sharpness of the ratio threshold on general lists, take $`n`$ copies of $`1`$. The set $`T`$ has size $`\asymp p^{1-\sigma}`$, so some ratio is missing when $`\sigma>1/2`$.

For **products**, at every $`g\ne0`$ the same coefficients give

```math
 \left|\sum_{h\ne0}w(h)w(g/h)-(p-1)J^2\right|\le 2\sqrt p .
                                                                          \qquad (4)
```

The pair of zero indices supplies the displayed main term. With exactly one nonzero index the inner character sum equals $`-1`$. With both indices nonzero it is a Kloosterman sum of absolute value at most $`2\sqrt p`$ by Weil's bound. The weights of all pairs sum to one. Removing terms outside $`T`$ as in (3) shows that, for $`\sigma<1/4`$, **every** $`g\ne0`$ has at least $`p^{1-2\sigma-o(1)}`$ representations as a product of two members of $`T`$. Both (3) and (4) allow the target to depend on the prime and the graph. [Weil, *On some exponential sums*](https://doi.org/10.1073/pnas.34.5.204)

One finite test follows at a fixed cutoff $`0<v<1`$. If some nonzero residue is missing from the product set of $`T_v=\{h\ne0:\lambda_h\le v\}`$, take $`t=\lceil 3Q/v\rceil`$ in (4). Every term on its left before subtracting the main term is at most $`p^{-3}`$, so $`J\ll p^{-1/4}`$. A missing ratio similarly gives $`J\ll p^{-1/2}`$ by positivity. With $`R=\lceil2\sqrt{nt}\rceil`$, the same two-endpoint argument then forces the signed word ball of radius $`R`$ to have $`\gg p^{1/4}`$ or $`\gg p^{1/2}`$ elements, respectively. Since its size is at most $`\sum_{j\le b}2^j\binom nj\binom Rj`$, either test implies $`b\gg_v n`$ when $`n\asymp\ln p`$, with the comparison constants in this width understood. These conditions certify exponential binary growth using the spectrum of the given prime cycle.
