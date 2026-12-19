# The typical and average factorial excess for two factors

**Research candidate for the two-factor case of [Erdős and Graham's problem 400](https://www.erdosproblems.com/400).** This is a computer-assisted argument. It concerns the original two asymptotic questions at $k=2$. The questions for $k\ge3$ remain open.

Let $g_2(n)$ be the largest $a+b-n$ for positive integers $a,b$ with $`a!b!\mid n!`$. Write $\log$ for the natural logarithm.

**Theorem.** For every $\epsilon>0$,
```math
\#\{n\le X: |g_2(n)-\log_2 X|>\epsilon\log_2 X\}=o(X),
\qquad
\sum_{n\le X}g_2(n)\sim X\log_2 X.
```
Thus the coefficient with natural logarithms is $1/\log2$ in both questions.

The proof keeps almost every binary carry. It uses the remaining binary choices to raise the carry counts simultaneously in bases 3 and 5. Three parts of the argument are given separately.

* [The carry distribution and its Fourier entropy](entropy.md) determine the costs of the two biases by a finite matrix estimate.
* [Fourier compression](compression.md) turns those entropy bounds into sparse trigonometric polynomials that tolerate later choices of digits.
* [Averaging over the relative scales](transfer.md) shows that the combined cost, 0.332, fits inside the decay exponent 0.333 of the binary construction after averaging. This step allows arbitrary relations among the logarithms beyond pairwise multiplicative independence of the primes.

The finite inequalities use [the verifier](verify.py) and the two integer tables [for 3](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-400-factorial-excess/two-factors/code3.txt) and [for 5](code5.txt). See [sources and scope](../SOURCES.md) for the original page and the earlier lower bounds. The [general lower bounds](../README.md) are separate from the proof here.

## 1. What is required at each prime

For $T=a+b=n+m$, Legendre's formula gives
```math
\nu_p\binom{T}{a}=\sum_{j\ge1}1_{\{\{a/p^j\}>\{T/p^j\}\}},
\qquad D_p=\nu_p(T!/n!).
```
Braces around a number denote its fractional part. We need the left side to be at least $D_p$ for every prime. The condition at 2 gives the upper bound at once. Indeed $T\le2n$ for an admissible pair, and for $m\ge1$,
```math
m-O(\log(2m))\le \nu_2(m!)\le D_2\le\log_2 T .
```
First this implies $m=O(\log n)$, then $`g_2(n)\le\log_2 n+O(\log\log n)`$ as $n\to\infty$.

For the lower bound fix $0<\epsilon<1$. On $`X\le n\lt 2X`$ set $`m=\lfloor(1-\epsilon)\log_2 X\rfloor`$. For all but $o(X)$ targets, simultaneously for $`p\le(\log X)^4`$,
```math
D_p\le m/(p-1)+O(\log\log X). \tag{1}
```
For each such prime exclude the targets for which any of the $m$ new factors is divisible by the least power of that prime exceeding $`(\log X)^9`$. A union bound costs $`O((\log X)^5(X/(\log X)^9+1))`$. At each remaining level there are at most $`m/p^j+1`$ multiples.

Write $`\tau_p=\log_2 p/(p-1)`$. From (1), we can afford small fixed losses from the following per-position scores over $`\log_p X`$ digits:
```math
a_2=1,\qquad a_3=0.7927,\qquad a_5=0.5810,\qquad
a_p=\tfrac12(1-p^{-2})\quad(p\ge7). \tag{2}
```
Indeed each $a_p\ge\tau_p$. For $3,5$ these are the strict inequalities (E1). For $p\ge7$ the right side of (2) increases and $\tau_p$ decreases, with strict inequality at 7. We also have $a_p\ge0.48$ for every prime.

## 2. Blocks of scales

Take small positive constants $\eta,\rho$ and a large integer $L$. Put $`w=\lfloor\rho L\rfloor`$ and $J=L-2w$. Use the consecutive blocks indexed by $l$ with
```math
X^\eta\le U=2^{(l-1)L}\lt H=2^{lL}\le X^{1-\eta}.
```
There are $`B=(1-2\eta)\log_2 X/L+O(1)`$ of them. We work downwards. Start anywhere with $H$ consecutive integers in $`[X/4,X/2]`$ at the largest scale, so $a$ and $b=T-a$ stay positive. At each block choose $U$ consecutive integers inside the current $H$. They are the parent interval for the next step.

We first use only a fixed finite set of primes consisting of 2 and the odd primes $\mathcal P$ through a constant $P_0\ge7$. This cutoff will depend on $\eta$ only. Put
```math
A=H2^{-w},\qquad P_p=p^{\lfloor\log_p A\rfloor},\qquad
\lambda_p=A/P_p,\qquad J_p=\lfloor J\log_p2\rfloor.
```
For 2 this gives $P_2=A$, $\lambda_2=1$ and $J_2=J$. Use the $J_p$ positions with moduli $`P_p/p^{i-1}`$ for $1\le i\le J_p$. These are powers of $p$ in $(U,H]$, hence disjoint across blocks. Let $d_p$ be the first $J_p$ digits of $`\{T/P_p\}`$ in base $p$. A strict comparison of the corresponding suffixes starting at $i$ for $a$ and $T$ gives the required carry at that position.

For the binary choices use the measure $\nu$ of [the transfer estimate](transfer.md). In a parent interval, take $t$ uniform on a string of $`2^{w-1}`$ consecutive integers such that $`[At,A(t+1))`$ lies in the parent, viewed as a half-open interval with integral endpoints. This is possible for large $L$ since the parent length is $2^w A$. Let $y$ have $J$ binary digits, each at least the corresponding digit of $d_2$, with the free bits uniform and independent. If there is a target zero in the last $w$ positions, force one such bit to be one. We will require such a zero in a good block.

Select the child interval
```math
[A(t+y),A(t+y)+U)\cap\mathbb Z.
```
Its endpoints are integral since $`A2^{-J}=2^w U`$. Throughout the child the first $J$ binary digits of the fractional part after division by $A$ are unchanged. The forced bit guarantees at least $J-w$ binary carries. For any odd prime in $\mathcal P$, throughout the child
```math
a/P_p=\lambda_p(t+y)+z,\qquad
0\le z\le p\,2^{w-L}\le p\,2^{-w}p^{-J_p}. \tag{3}
```

## 3. Simultaneous scores on a block

We show that for most blocks a probability law on the children gives conditional expectations, uniformly in the parent, of at least $`(a_p-\xi)J_p`$ guaranteed carries for every fixed odd prime, where $\xi>0$ is arbitrarily small. The distinction between uniform independent target words and actual target words is addressed in Section 4.

For now let the words $d_p$ be independent uniform words. In bases 3 and 5 take $W_p,G_p$ as in the [compression lemma](compression.md) with tolerance $\xi/4$ and a sufficiently small spectral allowance $\sigma$ in terms of $\rho$. The bounds there with $J_p$ imply the hypotheses of (T5), since $J_p\le J$. For every point of the child, (3) and the pointwise lower approximation show that
```math
J_p G_p(\lambda_p(t+y))
```
is a lower bound on its carry count at the selected positions. The perturbation in (3) fits the tolerance once $L$ is large.

For each $`p\in\mathcal P`$ with $p\ge7$ we use two digits at a time. For $i=1,\ldots,J_p-1$ test whether digits $i,i+1$ of the argument exceed the corresponding target pair in lexicographic order. A success suffices for the carry at $i$. As in the lower approximation of the compression lemma, use a bounded polynomial on the two-digit cells with a small margin for changes of the argument. More explicitly, for the target pair with value $d$, apply the cell trimming and Fejér convolution there to the function
```math
1_{\{\lfloor p^2\{v\}\rfloor>d\}}.
```
Choose the tolerance so that the integral loses at most $\xi/8$. Evaluate the polynomial at $`p^{i-1}v`$, sum over $i$ and divide by $J_p$. Call the result $G_p(v)$. Again (3) is within the margin, even after scaling by $p^{i-1}$. The frequency bound is $O(p^{J_p})$ and the coefficient sum in absolute value is bounded independently of $J_p$ because we average polynomials from a fixed finite list with only the frequencies dilated. Also $|G_p|\le1$. The mean integral of the unsmoothed test over a uniform pair is $`(1-p^{-2})/2`$. Splitting by the parity of $i$ gives independent pairs within each class, so $`\int G_p\ge a_p-\xi/4`$ except with probability $o(1)$.

Write $x=t+y$. Change the law $\nu$ by multiplying by the nonnegative weight
```math
W_3(\lambda_3x)W_5(\lambda_5x)
```
and normalizing. Apply (T5) first to this weight and then to its product with $`G_p(\lambda_px)`$ for **one prime at a time**. For $p=3$ or 5 this uses the local spectrum estimate for $W_pG_p$. For $p\ge7$ there is just one additional factor with bounded coefficient sum. The independent-coordinate integrals are one for the weight and at least $`a_p-\xi/4`$ for each product.

Use the sum of absolute nonconstant contributions in (T5) as the error bound. It is independent of the first index in the string for $t$. For words satisfying the preceding conditions and (T2), the Haar expectation of each such error is $o(1)$, uniformly in the words. For fixed $\mathcal P$ the sum of these errors is therefore at most $\xi/8$ with probability $1-o(1)$ over the scales. On such a block the normalizer is positive and the normalized expected scores are at least $`a_p-\xi`$. In particular this holds for any parent, including one chosen with knowledge of the target.


## 4. Actual targets and actual scales

Take the joint distribution in which $n$ is uniform on the integer interval and $l$ uniform on the $B$ blocks. At **fixed** $L,w,\mathcal P$, as $X\to\infty$, the scale point $\theta_l$ of [the transfer estimate](transfer.md) and the vector of fractional parts $`(\{T/P_p\})_{p\in\{2\}\cup\mathcal P}`$ converge in distribution to the product of the scale measure $\mathbb P_L$ and independent uniform coordinates on the circle.

To prove this, test against a character on the fractional-part coordinates with nonzero frequency vector $k$. Its phase in $n$ has frequency
```math
\frac{k_2+\sum_{p\in\mathcal P} k_p\lambda_p}{A}.
```
The numerator is bounded for each fixed character. It vanishes on a Haar-null set of scale points by the exponential-polynomial argument in the transfer estimate, also with the constant term included. If all odd frequencies vanish it is a nonzero constant. The scale discontinuities from taking fractional parts are also null since each coordinate is uniform. Outside a neighborhood where the numerator has magnitude below $\delta$, the average of the character in $n$ is $`O_k(A/(X\delta))=o(1)`$ by the geometric sum, uniformly in $l$, since $A\to\infty$ uniformly and $A\le X^{1-\eta}$. The same estimate holds against any bounded continuous multiplier in $\theta_l$. The proportion of discarded scales tends to zero as $\delta\downarrow0$ by the scale equidistribution, choosing continuity levels. For the zero character use that equidistribution directly. This proves the assertion by trigonometric approximation. No independence between different blocks is needed.

For fixed $L$ there are finitely many word arrays. Fix the polynomials for each admissible array in advance. Word boundaries have limit measure zero. The error sums in Section 3 are continuous in the scale point away from the null coordinate boundaries. We may choose a threshold in $`[\xi/16,\xi/8]`$ avoiding all atoms of their distributions for these finitely many arrays. Define a block as good when the required zero exists, the word conditions and the binary estimate hold, and the error sum is below that threshold. In (T2) one can use the finite prefix bounds proved there to select the binary masks. The preceding convergence applies to this event. Since absence of the required zero has probability $2^{-w}$, the conclusions of Section 3 give
```math
\lim_{L\to\infty}\limsup_{X\to\infty}
\mathbb E_n\frac{\#\{\text{bad blocks for }n\}}{B}=0. \tag{4}
```

## 5. Joining the blocks

For any target with at most $\xi B$ bad blocks, choose a child in each good block by the normalized law in Section 3. In a bad block keep any $U$ consecutive integers and count zero. Use $J-w$ for the good binary score and $`J_pG_p(\lambda_p x)`$ for each good odd score. These scores are lower bounds even if some are negative. Every later refinement preserves them.

At a fixed prime the sum of the scores minus the sum of their conditional expectations has second moment at most $4BL^2$, by orthogonality of martingale differences. For fixed $L$ and sufficiently large $X$ there is therefore a path with losses no more than $2LB^{2/3}$ at all fixed primes simultaneously. For binary the guaranteed count divided by $\log_2 X$ is at least
```math
(1-\xi)(1-2\eta)(1-3\rho)-o(1).
```
For an odd fixed prime it is, after division by $\log_p X$, at least
```math
(1-\xi)(1-2\eta)(1-2\rho)(a_p-\xi)-O_{\mathcal P}(1/L)-o(1).
```

Choose $\eta,\rho,\xi$ sufficiently small in terms of $\epsilon$, for example all equal to $\epsilon/100$. Fix $P_0$ as in Section 6, then take $L$ sufficiently large. By (2) each bound is strictly above $`(1-\epsilon)\tau_p`$, with a fixed margin, so (1) is covered. The final interval contains at least $X^\eta$ consecutive choices.

## 6. The remaining primes

Here a density-one version of the large-prime argument suffices. Choose $a$ uniformly on the final interval. All estimates are uniform in its position.

For $`P_0\lt p\le(\log X)^4`$ put $`D=\lfloor(\eta/2)\log_p X\rfloor`$. The vector of the first $D$ least significant digits of $T$ differs from uniform in total variation by $`O(X^{-1+\eta/2})`$. For sufficiently large $P_0$ at least $D/10$ of these digits are below $\lfloor p/4\rfloor$, outside a binomial tail of size $`\exp(-\Omega(D))`$ under uniform residues. Once such a target is fixed, on those positions at least $D/100$ digits of $a$ are at least $`\lceil3p/4\rceil`$, with the same type of tail estimate and total variation error $`O(X^{-\eta/2})`$. All these errors sum to $o(1)$ over the prime range since $`D\gg_\eta\log X/\log\log X`$. Each strict digit inequality gives a carry. Take $P_0$ large enough that $D/100$ covers (1) with room to spare uniformly in this range. This is possible since $`(p-1)/\log p\to\infty`$ and $`D/\log\log X\to\infty`$ uniformly.

For $`p>(\log X)^4`$ dividing $T!/n!$, only one of the $m$ new factors is divisible by $p$. If its valuation is $e$, then $`T\bmod p^j\lt m`$ for each $1\le j\le e$. The single condition $`a\bmod p\ge m`$ gives all $e$ carries. It fails with probability at most $`m/p+mX^{-\eta}`$. There are $O((\log X)^2)$ distinct prime divisors of $T!/n!$, so the total failure probability tends to zero. Thus a point in the final interval meets all prime demands.

## 7. Limits

For fixed $\epsilon$ and any $\delta>0$, take $L$ so large that (4) and Markov's inequality make the limiting upper proportion of targets with more than $\xi B$ bad blocks less than $\delta$. The other exceptional proportions tend to zero at fixed $L$. Hence
```math
g_2(n)\ge\lfloor(1-\epsilon)\log_2 X\rfloor
```
outside $o(X)$ integers of $[X,2X)$, since $\delta$ is arbitrary and the desired inequality itself is independent of $L$. Together with the upper bound this proves the asserted typical law, by taking a fixed number of dyadic intervals below $X$ and letting their number increase. The uniform logarithmic upper bound and nonnegativity imply the summatory asymptotic as well.

## Reproducing the finite step

Use Python 3 with `python-flint==0.9.0` and assertions enabled. Run `python3 verify.py` from this directory. The three checks certify (T3) and the two instances of (E5). All other steps in the proof are analytic. The code uses integer weights and rigorous real and complex balls at 240 bits. The computation requires no target samples, large prime searches or empirical limit estimates.
