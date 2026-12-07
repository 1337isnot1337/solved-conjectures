# The spectral gap and the height of all additive relations

Let $`a_1,\ldots,a_n`$ generate the additive group $`C_p`$ of prime order. Choose one of the $`2n`$ labeled jumps $`\pm a_i`$ with equal probabilities. The normalized Laplacian gap is

```math
 \lambda=\min_{0\ne h\in C_p}\frac1n\sum_{i=1}^n
       (1-\cos(2\pi h a_i/p)).
```

Write $`L=\{v\in\mathbb Z^n:\sum_i v_i a_i=0\text{ in }C_p\}`$. Let $`G`$ be the smallest integer such that the elements of $`L`$ of maximum coordinate magnitude at most $`G`$ generate $`L`$ as an abelian group. With $`\ell=\lceil 2\log_2(2p)\rceil`$, every list satisfies

```math
       \frac{8}{n^2G^2}\le\lambda\le\frac{32\pi^2\ell^2}{G^2}.       \tag{1}
```

In particular at logarithmic width the power of $`p`$ in the inverse gap is twice the power in $`G`$, up to an additive $`O(\ln\ln p/\ln p)`$ in the exponent. The comparison permits repetitions and holds for arbitrary generators.

## Integral returns and the lower bound

For a nonzero character $`h`$, let $`t_i`$ be the representative of $`ha_i/p`$ modulo one closest to zero. Its vector $`t`$ is nonzero. For every return $`v\in L`$ the inner product $`\langle t,v\rangle`$ is an integer. The returns of height at most $`G`$ span $`\mathbb R^n`$, since $`p\mathbb Z^n\subseteq L`$. One such return therefore has $`1\le |\langle t,v\rangle|\le \sqrt n G\|t\|_2`$. Summing $`1-\cos(2\pi t_i)\ge8t_i^2`$ proves the first bound.

## Wide digits and the upper bound

Fix an integer $`Q\ge2`$. Suppose that for every nonzero $`h`$ some $`i`$ satisfies $`\|ha_i/p\|_{\mathbb R/\mathbb Z}\ge1/Q`$. Give each site an independent uniform digit from $`0`$ to $`Q-1`$. At that coordinate the absolute normalized Fourier factor of the digit is at most $`1/(2Q\|ha_i/p\|_{\mathbb R/\mathbb Z})\le1/2`$, by summing a geometric series. Hence the sum of $`\ell`$ independent copies of the full word has every nontrivial Fourier coefficient at most $`2^{-\ell}`$ in magnitude. Fourier inversion and $`(p-1)2^{-\ell}\lt1`$ give strictly positive probability at every residue.

Choose one coefficient vector $`r(s)\in[0,\ell(Q-1)]^n\cap\mathbb Z^n`$ representing each residue $`s`$, with $`r(0)=0`$. Then $`r(s)+e_i-r(s+a_i)`$ belongs to $`L`$ and has height at most $`\ell(Q-1)+1`$. These vectors generate $`L`$. Indeed, follow any signed coordinate path from zero to a vector of $`L`$, using the negative of the corresponding generator for each reversed edge. The representative terms telescope as the projected path closes in $`C_p`$.

For $`G\ge4\ell`$ take $`Q=\lfloor G/(2\ell)\rfloor`$. The preceding generation bound is strictly less than $`G`$, so some $`h\ne0`$ has all its coordinates at distance less than $`1/Q`$ from zero. Its eigenvalue is at most $`2\pi^2/Q^2\le32\pi^2\ell^2/G^2`$. For $`G\lt4\ell`$ the same upper bound follows from $`\lambda\le2`$.

## Consequence for the power generators

Take $`a_i=x^{i-1}`$, $`n=\lceil C\ln p\rceil`$ and $`C\ge1/\ln2`$. For either $`j=1`$ or $`j=2`$, (1) and the classification of the generation height give

```math
 \limsup_{p\to\infty}\ \max_{\mathop{\mathrm{ord}}_p(x)\ge n^j}
     \frac{\ln(1/\lambda)}{\ln p}
   = 2\sup_P \frac{\max(0,1-C\ln M(P))}{\deg P}.
```

Here $`P`$ ranges over monic, irreducible, noncyclotomic integer polynomials of positive degree with constant coefficient $`\pm1`$, and $`M(P)`$ is the Mahler measure. At $`n=\lceil\log_2p\rceil`$ the worst exponent is $`2(1-\log_2\theta)/3=0.39620984\ldots`$, where $`\theta`$ is the real root of $`T^3-T-1`$. At $`n=\lceil3\log_2p\rceil`$ it is $`(1-3\log_2\tau)/5=0.05946\ldots`$, where $`\tau`$ is Lehmer's degree-ten Salem number. These are exponents of the worst individual Fourier mode. The count of modes at a given energy controls the return probability relevant to the size of the binary sumset. [Generation-height classification](the-exact-worst-exponents-for-reversing-binary-power-sums.md) · [Window ranges and proof of both maxima](prime-densities-for-two-obstructions-to-additive-rigidity.md) · [Return probability and binary growth](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

## How many almost invariant characters a small binary set forces

For the same walk write $`N(\eta)`$ for the number of characters with normalized Laplacian eigenvalue at most $`\eta`$, including the trivial character. Let $`Y`$ be the number of distinct binary sums. For every integer $`s\ge1`$,

```math
             N(\pi^2 4^{-s})\ \ge\ \frac{p}{2Y^s}.                 \tag{2}
```

Put $`Q=2^s`$. On the digits $`j=0,\ldots,Q-1`$ use the probability law proportional to $`\sin^2(\pi(j+1)/(Q+1))`$. Extend it by zero to $`\mathbb Z`$. The overlap of its square root with translation by one is $`\cos(\pi/(Q+1))`$, by the first sine eigenfunction on the interval. Give the sites independent digits of this law and let $`\nu`$ be their sum distribution in $`C_p`$. Its support has size at most $`Y^s`$, by expanding every digit in binary. For each shift by $`a_i`$, the overlap of $`f=\sqrt\nu`$ with its translate is at least the one-digit overlap. Indeed, translating one digit and pushing both product measures forward groups their masses by the endpoint, and Cauchy–Schwarz on each fiber can only increase the overlap. Averaging over the labeled jumps shows that this unit vector has Laplacian energy at most $`1-\cos(\pi/(Q+1))`$ in counting measure.

At least half its squared Fourier mass therefore lies at eigenvalues at most $`2(1-\cos(\pi/(Q+1)))\le\pi^2 4^{-s}`$. Each normalized character receives at most $`\|f\|_1^2/p\le Y^s/p`$. This proves (2). The same sine construction also bounds the gap for unions of dilated lists. [Dilation and the square-root test function](how-many-dilations-make-the-power-cayley-graph-expand.md)

In particular, an estimate $`N(\eta)\le p^{1-\kappa}`$ at a **single fixed** $`\eta>0`$ gives $`Y\ge(p^\kappa/2)^{1/s}`$ with $`s=\max(1,\lceil\log_4(\pi^2/\eta)\rceil)`$. Conversely, at $`n\asymp\ln p`$, any fixed positive exponent in $`Y\ge p^\delta`$ gives such $`\eta,\kappa>0`$ by the character count from the binary representatives. Thus the spectral target on this Cayley graph is a power saving in the **number** of almost invariant characters. [Upper count, equation (2)](how-many-dilations-make-the-power-cayley-graph-expand.md#counting-characters-with-small-angles-from-the-actual-support)

There is an additional restriction specific to the power list with $`n=\lceil C\ln p\rceil`$ and $`\mathop{\mathrm{ord}}_p(x)\ge n`$. Along any hypothetical sequence with $`Y=p^{o(1)}`$, the generation-height bound gives $`G=p^{o(1)}`$, so (1) gives $`\lambda\ge p^{-o(1)}`$. On the other hand take $`s=\lfloor\sqrt{\ln p/\ln Y}\rfloor`$ in (2). Then $`s\to\infty`$ and at least $`p^{1-o(1)}`$ characters have eigenvalue at most $`\pi^2 4^{-s}\to0`$. Thus a hypothetical obstruction would have many slow modes while even its slowest nonconstant mode has inverse gap of subpolynomial size. [Generation height from binary growth](how-binary-growth-controls-the-generators-of-all-modular-relations.md)
