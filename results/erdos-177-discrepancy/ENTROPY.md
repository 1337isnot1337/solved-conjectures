# The entropy threshold for progression discrepancy

## Statement

Let $`g:\mathbb N\to(0,\infty)`$ be nondecreasing. For $`C>0`$ let $`X_C`$ be the set of all two-sided sign sequences such that

```math
\left|\sum_{j=0}^{m-1} x_{a+jd}\right|\le Cg(d)
\qquad(a\in\mathbb Z,\ m,d\ge1).
```

Write $`p_C(N)`$ for the number of length-$`N`$ words occurring in these sequences. Use natural logarithms. Positive entropy means that $`\lim_{N\to\infty} N^{-1}\log p_C(N)>0`$. An empty family never has positive entropy. For a nonempty family the limit exists by subadditivity.

**Theorem.** There is a finite $`C`$ with positive entropy if and only if

```math
\sum_{d\ge1}\frac{1}{g(d)^2}<\infty.
```

In the divergent case every stationary law on $`X_C`$ has singular coordinate spectral measure. The upper bound on word growth holds even for all words satisfying the inequalities internally, without an extension assumption. In the convergent case monotonicity is unnecessary.

The issue for [Erdős 177](https://www.erdosproblems.com/177) is that one word of every length suffices for existence by compactness. Zero entropy does not preclude this.

## Spectral test

Let $`(X_n)_{n\in\mathbb Z}`$ have any stationary law supported on $`X_C`$. Write $`e(t)=\exp(2\pi i t)`$ and let $`\mu`$ be the probability measure on the circle whose Fourier coefficients are $`\mathbb E X_0X_n`$. One construction takes a weak limit of

```math
\frac1N\mathbb E\left|\sum_{n=1}^N X_ne(nt)\right|^2\,dt .
```

Indeed, its coefficient at each fixed $`k`$ is $`(1-|k|/N)_+\mathbb E X_0X_k`$. For all $`m,d\ge1`$,

```math
\int\left|\sum_{j=0}^{m-1}e(jdt)\right|^2\,d\mu(t)
=\mathbb E\left|\sum_{j=0}^{m-1}X_{jd}\right|^2
\le C^2g(d)^2 .
```

There is no mass on $`dt\in\mathbb Z`$, where the integrand equals $`m^2`$. Off those points the Cesàro average over $`m`$ of the integrand is $`2/|1-e(dt)|^2`$. Fatou's lemma therefore gives, with $`\|s\|`$ denoting distance to the nearest integer,

```math
\int \frac{d\mu(t)}{\|dt\|^2} \le K g(d)^2,\qquad K=2\pi^2 C^2. \tag{1}
```

## Why any absolutely continuous part costs a summable series

Suppose $`\sum g(d)^{-2}=\infty`$. Choose $`0<\eta<g(1)^2/4`$ and put $`u_d=\eta/g(d)^2`$. Let $`E_d`$ consist of the arcs of radius $`u_d/d`$ centered at the reduced fractions of denominator $`d`$ on the circle, including zero for $`d=1`$. For normalized Lebesgue measure $`\lambda`$ we have

```math
\lambda(E_d)=2u_d\frac{\varphi(d)}d,\qquad
\mu(E_d)\le K g(d)^2u_d^2=K\eta u_d . \tag{2}
```

Write $`S_Q=\sum_{d\le Q}u_d`$ and $`F_Q=S_Q^{-1}\sum_{d\le Q}1_{E_d}`$. We claim

```math
F_Q\rightharpoonup \frac{2}{\zeta(2)}
\quad\text{weakly in }L^2(\lambda). \tag{3}
```

First the constant coefficient has this limit. Indeed, summing $`\varphi(d)/d=\sum_{j\mid d}\mu_{\rm M}(j)/j`$ with the Möbius function $`\mu_{\rm M}`$ gives partial sums $`Q/\zeta(2)+O(\log(2Q))`$. Partial summation with decreasing $`u_d`$ and divergent $`S_Q`$ preserves the mean. Explicitly, the weighted mean is a convex combination of prefix means with weights $`d(u_d-u_{d+1})/S_Q`$ for $`d<Q`$ and $`Qu_Q/S_Q`$ at $`Q`$. Each fixed prefix loses weight.

For fixed $`k\ne0`$ the sum of $`e(ka/d)`$ over reduced residues has absolute value at most $`\sum_{j\mid |k|}j`$ by Möbius inversion. The corresponding Fourier coefficient of $`1_{E_d}`$ is thus $`O_k(u_d/d)`$. The normalized sum tends to zero.

Finally, for different denominators $`d,b`$ the positive circular distance between centers is an integer multiple of $`1/L`$ for $`L=\mathop{\mathrm{lcm}}(d,b)`$. At most $`2L(u_d/d+u_b/b)`$ nonzero differences modulo one are close enough for intersection. Each difference arises from at most $`db/L`$ pairs, as seen by allowing all residues in the difference homomorphism. The overlap of each pair has length at most twice the smaller radius. Consequently

```math
\lambda(E_d\cap E_b)\le 8u_d u_b .
```

Reduced centers are essential here since they rule out zero difference. The diagonal contributes at most $`2S_Q`$ before normalization. The uniform second moment bound for large $`Q`$ and density of trigonometric polynomials now give (3).

If $`\mu`$ has a nonzero absolutely continuous part, there is a bounded nonnegative function $`w`$ of positive integral with $`w\,d\lambda\le d\mu`$. Test (3) against $`w`$ and apply (2). This gives

```math
\frac{2}{\zeta(2)}\int w\,d\lambda\le K\eta.
```

The left side is independent of $`\eta`$. Taking $`\eta`$ arbitrarily small proves singularity.

## From singularity to counting words

Here are the details allowing finite words and avoiding an assumption about which invariant measures the system carries.

Suppose there are at least $`\exp(hN)`$ internally admissible words for some $`h>0`$ and unbounded $`N`$. Choose a uniform such word, extend it by ones on both sides, and choose the origin uniformly among its $`N`$ positions. Along a subsequence the laws converge on all finite windows. The limit is stationary by the boundary estimate $`2/N`$ for a shift by one. Each fixed progression lies inside the word with probability tending to one, so the limiting law is supported on $`X_C`$.

For each fixed $`k`$, split the unshifted random word into disjoint length-$`k`$ blocks, allowing a total of fewer than $`2k`$ uncovered positions at the ends. Do this for each starting offset modulo $`k`$. Subadditivity of Shannon entropy yields

```math
k hN \le \sum_{i=1}^{N-k+1}H(X_i,\ldots,X_{i+k-1})+2k^2\log 2
```

with the variables on the right taken in the unshifted random word. By concavity, the entropy of the block seen from the random origin is at least the sum on the right divided by $`N`$, excluding the error term. Passing to the limit gives block entropy at least $`kh`$ for every $`k`$.

The chain rule and decreasing conditional entropies imply that $`X_0`$ is not determined by the infinite past. Indeed the conditional probabilities given the last $`k`$ signs converge to those given the entire past by martingale convergence, so the limiting conditional entropy is at least $`h`$. Write

```math
Z_n=\frac{X_n-\mathbb E(X_n\mid X_j,\ j\lt n)}{\sigma}
```

where $`\sigma>0`$ normalizes the variance to one. The $`Z_n`$ are orthonormal. Set $`a_n=\mathbb E X_n Z_0`$. Then $`a_n=0`$ for $`n<0`$, $`a_0=\sigma`$, and $`\sum a_n^2\le1`$ by Bessel applied to $`X_0`$. For any finitely supported complex coefficients $`c_n`$, a second application of Bessel gives

```math
\int\left|\sum c_ne(nt)\right|^2d\mu(t)
\ \ge\ \sum_j\left|\sum_n c_n a_{n-j}\right|^2
\ =\ \int\left|\sum c_ne(nt)\right|^2
             \left|\sum_j a_je(-jt)\right|^2\,dt .
```

Uniform approximation of the square root of any continuous nonnegative function by trigonometric polynomials gives domination of measures. The density on the right has integral at least $`\sigma^2`$. This contradicts singularity.

## Many signings in the convergent case

Assume $`V^2=\sum_{d\ge1}g(d)^{-2}<\infty`$. We use [Korsky, Sections 2–3](https://hexagonmath.org/pdf/2612.00414v1#page=2). The extra step is to exclude exponentially many prescribed sign words from the construction at negligible cost.

Here is the precise input from that preprint. Its proof of Theorem 1.1 gives a real matrix $`T=I-P`$ of size $`N`$, with $`P`$ strictly lower triangular and $`\|T\|_{2\to2}\le2`$, and a list of rows $`B`$. If $`y=Tx`$ is a sign word and $`|b\cdot x|\le1`$ for $`b\in B`$, then $`y`$ satisfies the internal bounds $`D(d)\le C_0 V g(d)`$ with an absolute $`C_0`$. The column quantity

```math
\max_j\left(\sum_i P_{ij}^2+
             \sum_{b\in B} b_j^2\|b\|_2^4\right)
```

can be made arbitrarily small by a fixed choice of the parameter $`\alpha`$ in that proof, increasing $`C_0`$. In fact the two bounds there are $`e^{2\alpha}-1`$ and $`O(e^{6\alpha}\alpha)`$. Only the first $`N`$ output coordinates are needed for the matrix norm. The block averages used to define $`B`$ include the zero-extended input's tail as in that proof.

Fix any list of at most $`\exp(cN)`$ sign words $`v`$, for a small positive absolute $`c`$. Use the convex set from Korsky's proof of Lemma 2.1, adding these rows:

```math
b_v=\frac{2}{N}T^{\mathsf T}v.
```

The corresponding constraints impose $`|\langle v,y\rangle|\le N/2`$, hence Hamming distance at least $`N/4`$ from each listed word. Simply using the stated polynomial bound of Lemma 2.1 would be insufficient for this many rows.

Instead, keep the exponential estimate in the proof on p. 5, before the last polynomial relaxation. For clarity, the density used there is a centered Gaussian of fixed covariance $`R^2 I`$ multiplied by one even log-concave cutoff $`h(a\cdot x)`$ for each row $`a`$, then normalized. The rows include the rows of $`4P`$ and a large coordinate box as well as $`B`$ and our extra rows. The cutoff equals one up to absolute argument $`1/2`$, then follows a squared cosine to zero at one. For every coordinate $`j`$ the estimate on the density $`p`$ is

```math
4\|\partial_j\sqrt p\|_2^2
\le R^{-2}+2\pi^2\sum_a a_j^2
                  \exp\left(-\frac{1}{8R^2\|a\|_2^2}\right),
```

omitting zero rows. The estimate is uniform in the other cutoffs because removal of one cutoff leaves a Gaussian times an even log-concave function. The one-dimensional marginal after the Gaussian in that direction is factored out remains even and log-concave by Prékopa's theorem. Thus the original rows retain their bounds when new rows are included.

Choose $`R`$ large, then the original column quantity small and the coordinate box large, so the original terms together with $`R^{-2}`$ give less than $`1/1000`$. Since $`\|b_v\|_2\le4/\sqrt N`$, the new contribution is at most

```math
\frac{32\pi^2}{N}\exp\left(cN-\frac{N}{128R^2}\right).
```

Take $`c<1/(128R^2)`$. For all sufficiently large $`N`$ the whole right side is then at most $`1/500`$. The total variation distance under translation by six in any coordinate is at most $`6\|\partial_j\sqrt p\|_2\le3/\sqrt{500}<1/6`$ by Cauchy–Schwarz and the fundamental theorem of calculus along lines.

This is precisely the translation condition used in Korsky's Lemma 3.1 after rounding to a symmetric mesh of step $`1/m`$. Rounding commutes almost everywhere with each translation by six and preserves the mean zero by symmetry. As there, use the shifts $`(Px)_j`$ clipped to $`[-1/4,1/4]`$, determined by earlier signs. Take a sign word recurring along a subsequence as $`m\to\infty`$. It determines the same recursive $`x`$ each time, now lying in the closed convex constraint set because the rounding errors are at most $`\sqrt N/m`$. The rows of $`4P`$ make clipping inactive. Thus $`Tx`$ is a sign word satisfying all the required inequalities, including the new ones.

Repeatedly listing the words already obtained gives exponentially many internally admissible words with this separation. Applying the random-origin construction above gives a stationary law with all block entropies at least $`ck`$ at length $`k`$. Its support is in $`X_{C_0 V}`$, so $`p_{C_0 V}(k)\ge\exp(ck)`$. This argument transfers the entropy bound to infinite sequences. It does not require that every finite word in the packing extend.
