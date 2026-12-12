# When a slow geometric list has no integer relation of bounded cost

For a prime $`p`$, put $`n=\lceil\log_2p\rceil`$ and let $`S_n(x)`$ be the binary subset sums of $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$. Write $`A_n(x)`$ for minus the natural log of the largest endpoint probability under independent fair bits. For an integer $`W\ge2`$ let $`d_W(x)`$ be the real codimension of the span of the integer relations on these sites having coefficient one-norm at most $`W`$. The rank-sensitive support estimate gives a linear comparison between $`\ln |S_n|`$ and $`A_n`$ when this codimension is small enough. [Support bound (4)](how-the-original-binary-support-bounds-low-loss-frequency-counts.md#a-linear-support-bound-from-short-integer-relations-at-the-same-prime)

Suppose Lehmer's conjecture fails. For **every** $`\eta>0`$ and integers $`W\ge2`$ and $`R\ge1`$, there are $`\delta>0`$ and $`j_0\ge1`$ such that at least $`\delta X/\ln X`$ primes in **every** sufficiently large dyadic interval $`(X,2X]`$ admit a common $`y\in\mathbb F_p^\times`$ with the following property. The $`R`$ marks $`y^{j_0},\ldots,y^{j_0+R-1}`$ are distinct and each satisfies

```math
 \mathop{\mathrm{ord}}_p(x)>\sqrt p,\qquad
 \ln |S_n(x)|\le\eta n,\qquad d_W(x)=n.                               \tag{1}
```

Thus every nonzero integral relation on the entire original word costs more than $`W`$. The earlier signed-word construction already makes every binary choice independent on prescribed unions of short intervals. We use its change of algebraic source for arbitrary integer coefficients and count the excluded powers to obtain a whole interval of marks in (1). [Signed relations and local independence](how-slow-binary-growth-can-pass-every-local-independence-test.md#making-sparse-exact-relations-disappear)

## The strides that admit an integer relation

Begin with a nontorsion algebraic unit of logarithmic Mahler measure $`H`$. Partition its conjugates into classes whose ratios are roots of unity. The classes have a common size by Galois transitivity. The product $`\beta`$ of one class is an algebraic unit. Its conjugates are the class products. Distinct class products have nontorsion ratio because each product is a representative raised to the common class size times a root of unity. The positive logarithms of the moduli of the products sum to $`H`$. Consequently $`\ln M(\beta^j)=jH`$ for every positive integer $`j`$. Under the hypothesis of (1), such $`H>0`$ are arbitrarily small.

More generally, let $`k\ge2`$ bound the number of occupied sites and $`B\ge1`$ bound each integer coefficient in absolute value. A bad stride $`j`$ admits a nonzero relation with these bounds at $`\beta^j`$, at any exponents. Choose an inclusion-minimal vanishing subsum, view it at $`\beta`$ and shift its least exponent to zero. The number of such normalized patterns at $`\beta`$ is at most

```math
 C(k,B)=\exp\!\left[C k^5\ln(2k)+C k\ln(2B)\right]                    \tag{2}
```

with an absolute $`C`$. Indeed, there are at most $`\sum_{s\le k}(2B)^s`$ ordered coefficient lists. For a fixed list of length $`s\ge2`$, dividing by the negative of its constant term gives a prescribed unit equation in $`s-1`$ coordinates in a group of rank $`s-1`$. The solution is nondegenerate by minimality and specifies all exponents because $`\beta`$ is nontorsion. The one-variable case has at most one solution. In higher dimension $`v`$ and rank $`r`$, the bound $`(8v)^{4v^4(v+r+1)}`$ gives (2). [Amoroso and Viada, Theorem 6.2](https://iris.unito.it/retrieve/handle/2318/1944876/1212223/Duke5.pdf#page=27)

Let $`g`$ be the gcd of the positive exponents in a normalized pattern. We have $`j\mid g`$. Dividing its exponents by $`g`$ gives an integral polynomial of coefficient one-norm at most $`kB`$ vanishing at $`\beta^g`$. Its Mahler measure is at most $`kB`$ by Jensen's formula and at least $`M(\beta^g)`$ by multiplicativity. Thus $`g\le\ln(kB)/H`$. The number of bad positive strides over all widths is at most

```math
                  C(k,B)\max_{1\le g\le\ln(kB)/H}\tau(g),              \tag{3}
```

where $`\tau`$ is the divisor count and an empty maximum is zero. For fixed $`k,B`$, the elementary bound $`\tau(g)=g^{o(1)}`$ makes (3) at most $`H^{-o(1)}`$ as $`H\downarrow0`$. Among integers in $`[H^{-1/2},2H^{-1/2}]`$ there is a consecutive run of at least $`H^{-1/2+o(1)}`$ good strides. Divide the number of good integers by one plus the number of bad ones.

We may even take $`k=B=W=\lfloor c(\ln(1/H)/\ln\ln(1/H))^{1/5}\rfloor`$ with sufficiently small absolute $`c>0`$. Then $`\ln C(k,B)\le\ln(1/H)/8`$ and the divisor factor in (3) is $`H^{-o(1)}`$. The run has length at least $`H^{-1/3}`$ for all sufficiently small $`H`$. Its sources have logarithmic Mahler measures $`jH`$ between $`\sqrt H`$ and $`2\sqrt H`$.

## The same prime for the whole run

Fix the source $`\beta`$, the run and the budgets before taking primes. At every degree-one reduction of $`\beta`$ put $`y=\bar\beta`$. For a good stride $`j`$ and a nonzero integer test $`F`$ on the original sites with the bounds $`k,B`$, its native value is nonzero. If $`F(y^j)=0`$, its nonzero integral norm is divisible by $`p`$, whereas with $`d=\deg\beta`$,

```math
       |N(F(\beta^j))|\le(kB)^d e^{(n-1)jH}\lt {p}                     \tag{4}
```

for all sufficiently large $`p`$ once $`jH<\ln2`$. This holds simultaneously for all tests and all $`j`$ in the fixed run. Replacing $`kB`$ in the norm bound by $`n`$ also preserves the entire binary partition, since each signed difference has one-norm at most $`n`$. Native embedding boxes for $`\beta^j`$ bound its number of binary values by $`O_{\beta,j}((1+n)^d)e^{njH}`$. Indeed, every embedding has radius at most $`n\max(1,|\sigma(\beta^j)|^{n-1})`$. Disjoint translates of a bounded fundamental cell of the power order give this product bound, counting both real dimensions at each complex embedding. Take $`k=B=W`$, then take $`H`$ small enough that $`2\sqrt H<\min(\eta,\ln2)`$ and the run contains $`R`$ integers. This proves both the support and the cost assertions at every sufficiently large reducing prime.

Primes splitting completely in the normal closure of $`\mathbb Q(\beta)`$ have positive asymptotic proportion in every large dyad. For each of the finitely many fixed units $`\gamma=\beta^j`$ in the run, primes where any reduction has order at most $`Y=\sqrt X/\ln^2 X`$ divide $`\prod_{a\le Y} N(\gamma^a-1)`$. Its log absolute value is $`O_\gamma(Y^2)`$, so these primes cost $`o(X/\ln X)`$. Ford's shifted-prime divisor estimate excludes a further $`o(X/\ln X)`$ primes with a divisor of $`p-1`$ in $`(Y,\sqrt{2X}]`$. The remaining split primes work for the whole run. At such primes $`y`$ also has order greater than $`\sqrt p`$, which eventually exceeds the length of the fixed interval of exponents, giving distinct marks. The proportion and starting dyad may depend on the chosen run. [Fixed-source order sieve](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)

The growing budget can be expressed using the measured peak. The native finite Gaussian estimate at parameter $`r=1`$ gives $`A_n/n\ge\ln(D_{1/2}/D_{e^{-jH}/2})\gg jH`$ for small $`jH`$, where $`D_s=\sum_{a\in\mathbb Z}e^{-a^2/(2s^2)}`$. The last inequality follows from the strictly positive derivative of $`\ln D_s`$ at $`s=1/2`$. The signed-difference norm bound transfers the peak exactly. Together with the support bound this gives $`A_n/n\asymp\sqrt H`$ throughout each fixed run for all sufficiently large reducing primes, with absolute comparison constants. Along a diagonal with $`h=A_n/n\to0`$, full codimension therefore holds even at budgets $`W\gg(\ln(1/h)/\ln\ln(1/h))^{1/5}`$. [Finite native bound (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

