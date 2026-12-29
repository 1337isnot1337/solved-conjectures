# Forward bias and collisions on the four-edge affine graph

Fix a prime $`p`$, a nonzero residue $`x`$, and $`t\ge1`$. On the residues take the two permutations $`f_b(u)=xu+b`$ for $`b=0,1`$ and their inverses, with all four labels retained. At each step choose a forward direction with probability $`(1+v)/2`$, an inverse direction with probability $`(1-v)/2`$, and independently a fair bit $`b`$. Start at zero. Let $`C_t(v)`$ be the probability that two independent walks finish at the same residue. Use $`|v|<1`$.

Write $`Y_t`$ for the number of distinct binary sums of the first $`t`$ powers of $`x`$, and $`m_t`$ for the largest probability of any such sum under independent fair bits. Put $`E_t=-\log m_t`$. For an absolute constant $`K`$ one has

```math
 (1-v^2)^t\exp\!\left[-K t^{1/3}\log^{2/3}(2t)\right]
       \le C_t(v)\le (1-v^2)^t
       \qquad\text{if }4t\,\mathop{\mathrm{arctanh}}|v|\le E_t.         \tag{1}
```

The lower bound holds at every multiplier and every bias. Thus on any family with $`t\to\infty`$, uniform positive exponential growth of $`Y_t`$ is equivalent to the existence of one fixed $`0<v<1`$ with

```math
              \frac1t\log C_t(v)=\log(1-v^2)+o(1)                    \tag{2}
```

uniformly on the family. This equivalence is pointwise in its field and order assumptions. It applies with $`t\asymp\log p`$ and any specified set of eligible primes and multipliers. For $`x=2`$ at an odd prime and $`t\le\lfloor\log_2 p\rfloor`$, (1) holds throughout $`|v|\le1/3`$. At zero bias even this example has subexponential collision decay.

## Conditioning on the directions

Compose the independent affine maps by appending each new map on the right. The endpoint at zero has the same law as in the original walk because reversing the list of independent identically distributed maps preserves its joint law. The current map has the form $`u\mapsto x^h u+z`$. A forward step from height $`h`$ to $`h+1`$ adds $`b x^h`$ to $`z`$. A backward step from $`h`$ to $`h-1`$ adds $`-b x^{h-1}`$. Hence a path of vertical range $`r`$ crosses $`r`$ consecutive edge levels. Select its first crossing of each, condition on the directions and all the other bits, and complement the selected bits on backward crossings. The remaining law is a translated, nonzero scalar multiple of the ordinary $`r`$-bit sum law.

For $`1\le k\le t`$, splitting the $`t`$ bits into $`\lceil t/k\rceil`$ independent consecutive blocks gives $`m_t\ge m_k^{\lceil t/k\rceil}`$. Each shorter last block has largest atom at least $`m_k`$ by convolution. It follows that $`m_k\le\exp(-kE_t/(2t))`$. For two fixed direction paths their conditional collision probability is bounded by the smaller of their two largest atom bounds. Each range dominates the absolute terminal height. With $`H,H'`$ the independent terminal heights, this gives

```math
 C_t(v)\le\left(\mathbb E_v\exp[-E_t|H|/(4t)]\right)^2.
```

Let $`s=\mathop{\mathrm{arctanh}} v`$. At $`|s|\le E_t/(4t)`$ the integrand is at most $`e^{-sH}`$. Each height increment has exponential moment $`\sqrt{1-v^2}`$ at $`-s`$, proving the upper bound. In base two all sums through width $`t\le\lfloor\log_2 p\rfloor`$ are distinct and $`m_r=2^{-r}`$ for every $`r\le t`$. The same two-path argument uses $`(\log2)/2`$ in place of $`E_t/(4t)`$, and $`\tanh((\log2)/2)=1/3`$.

## A lower bound uniform in the bias

Change the direction law from equal probabilities to bias $`v`$. Its likelihood ratio on a path with terminal height $`H`$ is $`(1-v^2)^{t/2}e^{sH}`$. For an integer $`L\ge1`$, keep the paths that stay in $`[-L,L]`$ and have $`sH\ge0`$. Under the unbiased law their probability is at least $`\frac12\cos(\pi/(2L+2))^t`$. Indeed the unbiased walk killed on exit has the nonnegative eigenfunction $`h\mapsto\cos(\pi h/(2L+2))`$, bounded by one and attaining one at the starting point. Reflection gives the terminal sign condition. The retained mass under bias is therefore at least $`\frac12(1-v^2)^{t/2}e^{-O(t/L^2)}`$.

All retained endpoints use the same $`2L`$ consecutive Laurent powers, with integer coefficients in $`[-t,t]`$. Cauchy–Schwarz bounds their contribution to the collision from below by the square of their mass divided by $`(2t+1)^{2L}`$. Taking $`L=\lceil(t/\log(2t))^{1/3}\rceil`$ proves the lower bound in (1).

## Recovering binary growth from collision decay

First suppose $`\log Y_t\ge c t`$. Choose the lexicographically least binary word per value. If the chosen words realize every pattern on a set of positions, the sums on those positions are distinct. Otherwise one could replace the later of two colliding patterns inside its representative. The Sauer–Shelah bound gives $`Y_t\le\sum_{j=0}^{b}\binom tj`$ for $`b`$ the largest number of positions with all subset sums distinct. Thus $`b\ge c' t`$ for some $`c'>0`$ depending only on $`c`$. Conditioning outside these positions yields $`E_t\ge b\log2`$. Equation (1) now implies (2) on choosing a sufficiently small fixed positive bias. [Counting binary representatives and comparing return probabilities](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md#one-return-probability-at-exactly-the-word-length)

Conversely every affine endpoint uses $`2t`$ fixed Laurent positions with total absolute coefficient sum at most $`t`$. Clip each coefficient to $`[-D,D]`$ for an integer $`D\ge2`$. Translating that box to start at zero and splitting its digits into binary planes gives at most $`Y_{2t}^{\lceil\log_2(2D+1)\rceil}`$ distinct clipped sums. At most $`t/D`$ coefficients have a nonzero remainder. With $`j`$ such coefficients, their positions, signs and positive magnitudes have at most $`\binom{2t}{j}2^j\binom tj`$ possibilities. The sum of these bounds for $`0\le j\le t/D`$ has logarithm $`O(t\log(2D)/D+\log(2t))`$, by $`\binom Nj\le(eN/j)^j`$. Splitting the ordinary $`2t`$-bit word in half gives $`Y_{2t}\le Y_t^2`$. Consequently the logarithm of the total number of affine endpoints is at most

```math
 2\lceil\log_2(2D+1)\rceil\log Y_t
          +O\!\left(t\frac{\log(2D)}D+\log(2t)\right).                \tag{3}
```

This also bounds the logarithm of the ordinary undirected ball about zero of radius $`t`$, since the same coefficient constraints hold for every shorter path. If $`C_t(v)\le e^{-\gamma t}`$ for fixed $`\gamma>0`$, Cauchy–Schwarz requires at least $`e^{\gamma t}`$ endpoints. Choosing a fixed $`D`$ large enough in (3) then gives $`\log Y_t\gg_\gamma t`$. In particular (2) implies the required growth. The open estimate is a positive rate uniform over all the high-order multipliers on the primes specified in the finite-field formulation. [Prime-field formulation of Lehmer’s conjecture](https://doi.org/10.19086/da.8306)

## Counting exceptions in any one subgroup

There is an unconditional estimate at each prime. Run the two walks using a formal indeterminate in place of $`x`$, and let $`C_*`$ be their collision probability as integral Laurent polynomials. If $`p>2t`$, then

```math
 0\le C_t(v;x)-C_*,\qquad
 \sum_{x\in\mathbb F_p^\times}\big(C_t(v;x)-C_*\big)\le 2t-1.       \tag{4}
```

For a pair of paths that differ formally, their difference has coefficients of magnitude at most $`2t`$ and all exponents lie in $`[-t,t-1]`$. Multiplication by $`T^t`$ gives a nonzero polynomial modulo $`p`$ of degree at most $`2t-1`$. Count its roots before averaging over the paths. Formal binary words of every width are distinct, so the conditional height bound gives $`C_*\le(1-v^2)^t`$ for $`|v|\le1/3`$. Hence at most $`(2t-1)/(1-v^2)^t`$ multipliers have $`C_t(v;x)>2(1-v^2)^t`$. In every subgroup of order $`q`$ with $`\varphi(q)(1-v^2)^t/t\to\infty`$, a proportion tending to one of its generators therefore satisfies (2). The uniform lower bound supplies the other side. The count still permits a bad generator in each subgroup.

## An exact collision exponent in base two

For $`x=2`$, $`t\le\lfloor\log_2p\rfloor`$, put $`w=|v|`$. Uniformly in these parameters,

```math
 \log C_t(v;2)=t\begin{cases}
     \log(1-w^2),&0\le w\le1/3,
     \\ 2\log((3-w)/(2\sqrt 2)),&1/3\le w<1
 \end{cases} +O(\sqrt t+\log(2t)).                                    \tag{5}
```

Indeed put $`s=\mathop{\mathrm{arctanh}}w`$, $`u=\min(s,(\log2)/2)`$, $`\theta=\tanh(s-u)`$ and $`M=\cosh(s-u)/\cosh s`$. Measure height in the direction of the drift, reflecting the heights if $`v<0`$. The proof using the two terminal heights bounds $`C_t(v;2)\le M^{2t}`$. This upper bound holds at every multiplier with distinct binary words through width $`t`$.

For the lower bound, give the reflected height increments mean $`\theta`$. Kolmogorov's maximal inequality gives probability at least $`3/4`$ that all heights differ from their means $`\theta j`$ by at most $`2\sqrt t`$. Returning to the original law multiplies a path's probability by $`M^t e^{uH}`$, where $`H`$ is its reflected terminal height. On the retained paths all actual exponents lie in one fixed interval of length at most $`\theta t+4\sqrt t+2`$. Multiplying the dyadic Laurent sums by a common power of two gives integers of absolute value at most $`t\,2^{\theta t+4\sqrt t+2}`$. Reduction modulo the odd prime can only decrease their number. Cauchy–Schwarz now gives

```math
 \log C_t(v;2)\ge 2t\log M+(2u-\log2)\theta t-O(\sqrt t+\log(2t)).
```

Either $`\theta=0`$ or $`2u=\log2`$. Evaluating $`M`$ gives (5), including the change of exponent at bias one third.
