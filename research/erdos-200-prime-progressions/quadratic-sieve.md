# Quadratic sieve weights for long prime progressions

Erdős worker 334, 2026-12-02. Partial research for [Erdős #200](https://www.erdosproblems.com/200) and [issue #1232](https://github.com/1337isnot1337/solved-conjectures/issues/1232). The conjecture remains open.

The classical Selberg quadratic main term for length $`k`$ saves only a factor $`\exp((C+o(1))k\log\log k/\log k)`$ when its divisors are at most $`\exp(Ck)`$. The same exact optimal quadratic main term applies when the weights can inspect arbitrary residues on each supported modulus, including the positions struck by a prime. The argument below treats fixed differences and the model in which both the start and the difference vary.

## Exact optimization in the residue model

Let $`\Omega_p`$ be a finite probability space for each prime in a finite set $`\mathcal P`$, with a forbidden event of probability $`0<\rho_p<1`$ and indicator $`I_p`$. Work in their independent product. Write $`S`$ for the event that every prime is avoided and $`w_p=\rho_p/(1-\rho_p)`$. For $`z\ge 1`$ define

```math
G(z)=\sum_{\substack{m\le z\\m\ \mathrm{squarefree}\\p\mid m\Rightarrow p\in\mathcal P}}\prod_{p\mid m}w_p.
```

Let $`Q`$ be any real sum of functions, one for each such $`m`$, with the function at $`m`$ depending only on coordinates indexed by primes dividing $`m`$. Then

```math
\mathbb E[Q^2\mid S]\le G(z)\,\mathbb E[Q^2].
```

The constant is sharp, with equality for a function identically $`1`$ on $`S`$. Consequently any such $`Q`$ with $`Q^2\ge 1`$ on $`S`$ has unconditional quadratic main term at least $`1/G(z)`$. The same lower bound applies to a sum of squares majorizing $`1`$ on $`S`$.

For the proof, decompose each local space orthogonally into the constants, the span of

```math
h_p=\frac{I_p-\rho_p}{\sqrt{\rho_p(1-\rho_p)}},
```

and the two spaces of functions supported on the allowed and forbidden sets respectively, with mean zero on the corresponding set. These spaces exhaust the local space by first subtracting the two conditional means. On restriction to the allowed set, $`h_p`$ becomes $`-\sqrt{w_p}`$, the forbidden mean-zero space vanishes, and allowed mean-zero functions retain mean zero with squared norms multiplied by $`(1-\rho_p)^{-1}`$.

Expand $`Q`$ in the resulting orthogonal tensor spaces. The set of primes where a summand uses a nonconstant component has product at most $`z`$. Discard the summands killed under restriction. For a fixed set $`E`$ of allowed mean-zero coordinates, let $`e=\prod_{p\in E}p`$, and index the remaining summands by the set $`T`$ of coordinates at which they use $`h_p`$. Thus $`E`$ and $`T`$ are disjoint and $`e\prod_{p\in T}p\le z`$. Write $`u_{E,T}`$ for the tensor on the $`E`$ coordinates after factoring out the unit vectors $`h_p`$ on $`T`$. Restriction combines these vectors with coefficients $`\prod_{p\in T}(-\sqrt{w_p})`$. By Cauchy–Schwarz the squared restricted norm for this block is at most

```math
\left(\prod_{p\in E}(1+w_p)\right)
\left(\sum_{\substack{T\subseteq\mathcal P\setminus E\\ e\prod_{p\in T}p\le z}}\prod_{p\in T}w_p\right)
\sum_T\lVert u_{E,T}\rVert^2.
```

Expanding the first product gives subsets $`J\subseteq E`$. Every pair $`(J,T)`$ contributes the distinct divisor with prime support $`J\cup T`$, and its product is at most $`z`$. The first two factors therefore multiply to at most $`G(z)`$. The restricted blocks for distinct $`E`$ stay orthogonal because their allowed mean-zero coordinates differ. Summing proves the inequality. For sharpness put $`b_m=\prod_{p\mid m}h_p`$, with $`b_1=1`$, and take $`Q=G(z)^{-1}\sum_m b_m|_S\,b_m`$, where $`b_m|_S`$ is the constant attained on $`S`$. The terms are orthonormal before restriction and the sum of their squared constants on $`S`$ is $`G(z)`$.

## Application at length proportional to log-height

The standard primorial reduction works in this regime. In a progression of length $`k`$ with positive difference $`d`$, any prime $`p\le k/2`$ that fails to divide $`d`$ would strike at least twice, contradicting primality. The prime number theorem then gives $`d\ge\prod_{p\le k/2}p>k`$ for large $`k`$. Removing the first term gives a suffix with start greater than $`k`$. Now any prime at most the suffix length must divide the difference, since a full period in the suffix would otherwise contain a composite. Relabel the suffix length as $`k`$ and put $`D=\prod_{p\le k}p`$. It suffices to study progressions with $`D\mid d`$ and start greater than $`k`$.

For fixed $`d`$, the local probability that some term is divisible by a prime $`p>k`$ is $`\rho_p=k/p`$ if $`p\nmid d`$ and $`1/p`$ otherwise. For the joint model two independent uniform coordinates give $`\rho_p=(k(p-1)+1)/p^2`$. Here the count for $`d\ne 0\pmod p`$ is $`k`$ starts per difference, while $`d=0\pmod p`$ has one bad start. Conditioning $`a`$ to be coprime to $`D`$ and $`d`$ to be a multiple of $`D`$ leaves these local probabilities unchanged in the complete CRT model. Take $`\mathcal P`$ to contain all primes $`k<p\le z`$.

For fixed $`C>0`$ and $`z=\exp(Ck)`$, both forms of $`G`$ satisfy

```math
\log G(z)=(C+o(1))\frac{k\log\log k}{\log k}.
```

In the fixed-difference version the error is uniform over $`\log d\le A k`$ for each fixed $`A`$. For an upper bound, $`w_p\le k/(p-k)`$ in both models. Set $`\eta=\log\log k/\log k`$. By multiplying each term by $`(z/m)^\eta\ge 1`$ and extending the resulting sum to all products of primes, we get

```math
\log G(z)\le \eta\log z+\sum_{p>k}\log\bigl(1+w_p p^{-\eta}\bigr).
```

For $`k<p\le 2k`$, this last sum is at most $`\sum\log(p/(p-k))=O(k/\log k)`$. The primes with $`p-k\le \sqrt{k}`$ contribute $`O(\sqrt{k}\log k)`$. In the remaining dyadic shells $`k/2^{j+1}<p-k\le k/2^j`$, the interval prime upper bound from Brun–Titchmarsh gives $`O(k/(2^j\log k))`$ primes and each summand is $`O(j+1)`$. For $`p>2k`$ we have $`w_p\le 2k/p`$. Partial summation with $`\pi(t)\ll t/\log t`$ bounds the tail by $`O(k(2k)^{-\eta}/(\eta\log(2k)))=O(k/(\log k\log\log k))`$. These bounds give the upper asymptotic.

For a lower bound choose any fixed $`\varepsilon>0`$. Use only primes between $`k^{1+\varepsilon/2}`$ and $`k^{1+\varepsilon}`$, omitting divisors of $`d`$ in the fixed-difference case. By Mertens' prime reciprocal theorem, their total weight $`W`$ is at least $`c_\varepsilon k`$ for all sufficiently large $`k`$. At most $`O_A(k/\log k)`$ primes in this interval divide $`d`$, and each deletion costs at most $`2k^{-\varepsilon/2}`$. This is $`o(k)`$ in total. Every such weight is at most $`2k^{-\varepsilon/2}`$.

Take $`s=\lfloor Ck / ((1+\varepsilon)\log k)\rfloor`$. Every product of $`s`$ selected primes is at most $`z`$. When ordering the selections, at each step the already selected primes use up at most $`2s k^{-\varepsilon/2}=o(k)`$ of the total weight. The sum over distinct unordered selections is therefore at least $`(c'_\varepsilon k)^s/s!`$ for some fixed $`c'_\varepsilon>0`$. Its logarithm is at least $`(C/(1+\varepsilon)+o(1))k\log\log k/\log k`$. Letting $`\varepsilon`$ tend to zero after the limit in $`k`$ gives the matching bound.

## What is missing

For a positive candidate volume of exponential order in $`k`$, the ideal quadratic term alone still has exponential order after this saving. This calculation leaves room for cancellation between the quadratic main term and the incomplete-residue error. It also leaves room for a genuinely different count. It does not bound the actual number of prime progressions from below. For a proof of the conjecture, the key outstanding task is to use the dependence between the start, the difference and the struck positions under the height bound, or a different property of the terms that enforces compositeness.

The [exact regression](check_quadratic_sieve.py) constructs the two Gram matrices directly from residue indicators and checks positive semidefiniteness of their difference over the rationals. It also checks equality on four supports of sizes up to 57. Run it with `python3 research/erdos-200-prime-progressions/check_quadratic_sieve.py`.
