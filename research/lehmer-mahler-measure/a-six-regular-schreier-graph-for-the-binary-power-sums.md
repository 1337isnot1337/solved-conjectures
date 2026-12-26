# A six-regular Schreier graph for the binary power sums

Let $`g_1,\ldots,g_D`$ be a list of jumps in the additive group $`C_p`$. The list may repeat entries. Its symmetric Cayley walk has normalized Laplacian gap

```math
 \delta=\min_{h\ne0}\frac1D\sum_{i=1}^D(1-\cos(2\pi h g_i/p)).
```

There is a bounded-degree graph in which the same estimate is necessary and sufficient for expansion. Take two permutations of the $`D`$ labels whose symmetric four-regular Schreier graph has normalized Laplacian gap $`\gamma>0`$. Such permutations with an absolute lower bound on $`\gamma`$ exist for every sufficiently large $`D`$. On $`C_p\times\{1,\ldots,D\}`$ use the two permutations acting on the label and the third permutation $`(z,i)\mapsto(z+g_i,i)`$. Each of the three permutations and its inverse gets weight $`1/6`$. If $`\delta_6`$ is the gap of this six-regular multigraph then

```math
                  \frac{\delta}{6+9/\gamma}\le \delta_6\le\frac{\delta}{3}.
```

The permutations on the labels may be chosen once for each $`D`$ and used with every jump list. This is a degree reduction of the type used in expander graph products. [Friedman's permutation model](https://arxiv.org/abs/cs/0405020) · [Reingold, Vadhan and Wigderson on graph products](https://arxiv.org/abs/math/0406038)

Fourier transformation in $`z`$ gives, at frequency $`h`$, the positive operator $`(2/3)L+(1/3)V`$. Here $`L`$ is the normalized label Laplacian and $`V`$ multiplies by $`v_i=1-\cos(2\pi h g_i/p)`$. Write $`d_h`$ for the label mean of $`v_i`$ and use uniform label measure. For a unit vector $`f`$ of energy $`E`$ with mean $`a`$ and variance $`s`$,

```math
 s\le\frac{3E}{2\gamma},\qquad
 d_h|a|^2\le2\mathbb E[v_i|f(i)|^2]+2\mathbb E[v_i|f(i)-a|^2]
       \le6E+4s.
```

Since $`|a|^2+s=1`$ and $`d_h\le2`$, this gives $`d_h\le(6+9/\gamma)E`$. Testing the constant label vector gives energy $`d_h/3`$. Taking the minimum over nonzero frequencies and including the gap $`2\gamma/3`$ on the nonconstant part at frequency zero proves the comparison.

For an arbitrary multiplier $`x`$, take the $`D=kn`$ labels $`c_jx^i`$, where $`j`$ ranges over the scales and $`0\le i<n`$. At $`n=\lceil C\ln p\rceil`$, write $`Y_n(x)`$ for the size of the binary subset-sum set on the original powers. On any family of pairs $`(p,x)`$, a uniform estimate $`Y_n(x)\ge p^u`$ for some fixed $`u>0`$ is equivalent to expansion of these six-regular graphs for a fixed number of suitably chosen scales per pair. Indeed the Cayley gap and the six-regular gap bound one another by fixed multiples, and the binary support criterion applies at exactly the same primes. [Binary support and the dilation criterion](how-many-dilations-make-the-power-cayley-graph-expand.md#a-finite-converse-using-wider-digits)

## Minimum number of scaled power lists at a fixed unit

Take $`n=\lceil\log_2 p\rceil`$ and the $`D=kn`$ labels $`g_{j,i}=c_j x^i`$ with $`0\le i<n`$ and nonzero scalars $`c_j`$. Suppose $`x`$ is a root modulo $`p`$ of the minimal polynomial of a fixed algebraic unit $`\alpha`$ of degree $`d`$ and Mahler measure $`1<M<2`$. At every sufficiently large such prime the least number of lists that can give a gap bounded below independently of $`p,x`$ is

```math
                     k_\alpha=\left\lceil\frac{\ln2}{\ln M}\right\rceil.
```

Below that threshold the gap tends to zero uniformly in every choice of scales. At the threshold the fraction of tuples giving a fixed positive gap tends to one. The constants and the onset can depend on $`\alpha`$. To see the strict inequalities at the threshold, the product of the conjugates of $`\alpha`$ outside the unit circle agrees up to sign with $`M`$. Each conjugate is an algebraic unit, so every positive integer power of $`M`$ is a unit and differs from $`2`$.

Put $`\theta=\log_2 M`$. For fixed $`k`$ with $`k\theta<1`$, give every site an integer digit in $`[0,Q)`$. The native endpoints in $`\mathbb Z[\alpha]`$ lie in an embedding box with coordinate radii at most $`Qn\max(1,|\sigma\alpha|^{n})`$. Thickening by a bounded fundamental domain for the order lattice gives at most $`O_\alpha((Qn)^d M^n)`$ endpoints. Reduction, dilation and summing the $`k`$ lists leave at most the $`k`$th power of that count. Take $`Q=\lfloor p^b\rfloor`$ for fixed $`0<b<(1-k\theta)/(kd)`$. The pooled support is eventually smaller than $`p/2`$. The square root of the endpoint law for independent sine-squared digits then gives a Rayleigh quotient at most $`2(1-\cos(\pi/(Q+1)))`$ for the Cayley walk, even with arbitrary symmetric site weights. The digit argument uses the path eigenvector on $`Q`$ sites and applies to every integer $`Q\ge2`$. [Sine-digit test and the general binary-growth equivalence](how-many-dilations-make-the-power-cayley-graph-expand.md)

For $`k\theta>1`$, fix $`0<\epsilon<\theta-1/k`$. By the single-prime carry estimate, at most $`O_\alpha(p^{1-\theta+\epsilon})`$ nonzero frequencies have mean squared angle at most a suitable fixed $`\eta=\eta(\alpha,\epsilon)>0`$ on one list. Under independent uniform nonzero $`c_j`$, the expected number of frequencies that are bad on all lists is $`O_{\alpha,k,\epsilon}(p^{1-k(\theta-\epsilon)})`$. In their absence the gap is at least $`8\eta/k`$. This also holds with $`c_1=1`$ by common rescaling. The six-regular comparison transfers both bounds. [Single-prime bad-frequency count, equation (3)](a-positive-additive-gap-from-sparse-integer-carries-at-fixed-reductions.md#at-one-prime-the-spectral-count-controls-ordinary-binary-sums)

## Five lists cover every residue for Lehmer's Salem number

For Lehmer's Salem number $`\tau=1.176280818\ldots`$, one has $`\tau^4<2<\tau^5`$. For example its defining polynomial changes sign between $`7/6`$ and $`19/16`$, and it has just one real root above one. Four lists together therefore reach at most $`p^{4\log_2\tau+o(1)}=o(p)`$ with binary digits. At every sufficiently large reducing prime, a fraction tending to one of all five-tuples of scales give both a fixed positive gap and **every residue** as a binary sum. [Ghate and Hironaka on Lehmer's polynomial](https://www.math.fsu.edu/~hironaka/papers/salem.pdf)

More generally let $`1<\lambda\le\sqrt2`$ be any fixed Salem number and $`k=\lceil1/\log_2\lambda\rceil`$. Split each list into its even and odd exponent sites. Each part has $`m=n/2+O(1)`$ sites and is, up to a scalar, a binary list in base $`\beta=\lambda^2\le2`$. Its real endpoints have consecutive gaps at most one. This follows by induction on $`m`$ since $`\beta^j\le1+\sum_{i<j}\beta^i`$. The largest endpoint is $`(\beta^m-1)/(\beta-1)`$, so each part has $`\gg_\lambda\lambda^n`$ endpoints. Distinct native endpoints of the original list remain distinct at every sufficiently large reduction because any nonzero signed difference has absolute norm at most $`n^d\lambda^n<p`$. Hence each modular part has at least $`p^{\log_2\lambda+o(1)}`$ endpoints. [Native Salem counts and reduction](projective-incidences-among-roots-of-powers-of-one-multiplier.md#small-supports-can-avoid-every-test-in-a-growing-menu)

Apply the independent-dilation Parseval identity to the $`k`$ even parts, then to the $`k`$ odd parts, using the same scales in both applications. In each case the expected missing fraction is $`O_\lambda(p^{1-k\log_2\lambda})=o(1)`$. By a union bound, with probability tending to one both sets of pooled sums contain more than half the residues. Their sum is all of $`C_p`$, since any translate of the negative of the second set meets the first. The two sets use disjoint sites, so their sum allows exactly the original binary choices. Intersecting this event with the spectral conclusion proves simultaneous full coverage and a positive gap. [Expected missing fraction, equation (4)](how-many-dilations-make-the-power-cayley-graph-expand.md#counting-characters-with-small-angles-from-the-actual-support)
