# Recovering each full-width binary word from a few prime power tests

Fix $`C>0`$ and $`0<\epsilon<1/2`$. Let $`n=\lceil C\log p\rceil`$ and let $`x\in\mathbb F_p^\times`$ have order at least $`n`$. Put $`E=-\log\max_z\Pr\{W(x)=z\}`$ for a uniform binary polynomial of degree below $`n`$. All logarithms are natural. For all sufficiently large primes, at least one of the following holds.

1. The original scalar has $`E\ge c_{C,\epsilon}n/(\log n\log\log n)`$.
2. There is an interval $`[U,2U]`$, with $`U\ll_{C,\epsilon}(\log n)^2/\log\log n`$, on whose primes the words
```math
                      W\longmapsto (W(x^r))_{U\le r\le2U,\ r\ \mathrm{prime}}
```
form a code of relative Hamming distance greater than $`1-\epsilon`$. This is one common interval for all $`2^n`$ binary words at the mark. In particular a fixed initial list of the primes up to $`O_{C,\epsilon}((\log n)^2/\log\log n)`$ recovers the entire original $`n`$-bit word in this branch. Any $`\lfloor\epsilon\#\mathcal P\rfloor+1`$ surviving coordinates in the chosen interval determine the word, where $`\mathcal P`$ is its set of primes. These probes have width $`n`$ individually and largest original exponent at most $`2U(n-1)`$.

There is also a conclusion about individual outputs. Either $`E\ge c_C n/\ln n`$, or at least nine tenths of the primes in a suitable interval $`[U',2U']`$ with $`U'\ll_C(\ln n/\ln\ln n)^3`$ give a scalar $`x^r`$ of order at least $`n`$ and maximum-atom exponent at least $`c'_C n`$.

## The marked unit

Use the all-prime observed-atom lift, equation (3) of [Binary growth from the order or a moving rational return](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom). Its hypotheses are exactly $`n=\lceil C\log p\rceil`$, $`E/\log p`$ sufficiently small in terms of $`C`$, and all sufficiently large $`p`$, with no initial order restriction. It gives a monic irreducible integral unit polynomial $`P`$ with $`P(x)=0\bmod p`$, degree $`d\ll_C E/\log(2+n/E)`$ and $`H=\log M(P)\ll_C E/n`$. Under failure of (1), this is a nontorsion unit: a cyclotomic $`\Phi_b`$ vanishing at $`x`$ would have $`\mathrm{ord}(x)\mid b`$, hence $`d=\varphi(b)\ge\varphi(\mathrm{ord}(x))\gg n/\log(2n)`$. Here $`\varphi(s)\ge s/(1+\log_2 s)`$ follows by comparing the $`i`$-th prime divisor to $`i+1`$, and $`s/(1+\log_2s)`$ is increasing for $`s\ge2`$. Thus $`H>0`$. Dobrowolski's bound, including bounded degrees by finiteness at bounded measure, gives $`H\gg(\log\log n/\log n)^3`$. [Dobrowolski](https://doi.org/10.4064/aa-34-4-391-401)

Take
```math
 U=\left\lceil A_\epsilon\sqrt{(\log n)(\log\log n)/H}\right\rceil
```
with $`A_\epsilon`$ a sufficiently large absolute multiple of $`1/\sqrt\epsilon`$; next take $`c_{C,\epsilon}`$ in (1) sufficiently small. The bounds on $`H`$ give $`U\gg_{C,\epsilon}(\log n)(\log\log n)`$, $`\log U=O(\log\log n)`$ and the asserted upper endpoint. For $`\alpha`$ a complex root of $`P`$, a signed difference $`F`$ of two distinct words can vanish at $`x^r`$ only if it vanishes at $`\alpha^r`$, simultaneously for every $`r\le2U`$. Indeed any nonzero such value has integral norm of log absolute value at most
```math
                         d\log n+2 n U H<\log p.
```
The first term is $`o(n)`$, and the second can be made less than $`n/(3C)`$ by our choice of $`c_{C,\epsilon}`$. A modular zero would force $`p`$ to divide that norm, using the evaluation ideal in the order $`\mathbb Z[\alpha]`$. Native zero always implies modular zero by monic divisibility.

## Degree-preserving probes

For a prime $`r`$ let $`K=\mathbb Q(\alpha)`$, $`K_0=\mathbb Q(\alpha^r)`$, and $`e=[K:K_0]\le r`$. If $`e=r`$ then $`r\mid d`$. For $`1<e<r`$, write $`z=N_{K/K_0}\alpha`$; then $`z^r=(\alpha^r)^e`$. Choose $`ae+br=1`$. The element $`z^a(\alpha^r)^b\in K_0`$ has $`r`$-th power $`\alpha^r`$ and differs from $`\alpha`$. Their ratio is a primitive $`r`$-th root of unity in $`K`$. Consequently the number of first-type primes in $`[U,2U]`$ is at most $`\log d/\log U`$; for the second type, the product of the $`r-1`$ divides $`d`$ since $`K`$ contains their cyclotomic compositum. This bounds their number by $`\log d/\log(U-1)`$. By the prime number theorem their combined fraction is $`O(\log d/U)=o(1)`$. [Degree-preserving primes](one-stride-for-independent-binary-choices-in-a-prime-cycle.md#degree-preserving-primes)

For every other prime in the interval, the minimal polynomial $`P_r`$ of $`\alpha^r`$ has $`\log M(P_r)=rH`$. These are distinct since their roots have distinct positive absolute logarithmic heights $`rH/d`$. Each agreement between two words forces $`P_r\mid F`$. Jensen and Parseval give $`\log M(F)\le\log\|F\|_2\le\tfrac12\log n`$. Hence the number of agreements on degree-preserving probes is at most $`(\log n)/(2UH)`$; its fraction among all primes is $`O(\log n\log U/(U^2H))<\epsilon/2`$ for $`A_\epsilon`$ sufficiently large. Adding the degree-dropping probes proves the claim. The same argument replaces $`\log n`$ in the agreement count by $`\log w`$ if the two words differ at $`w`$ sites.

## What the code forces at the original scalar

Write $`Y=|S_n(x)|`$. A prime-stride word occupies an ordinary interval of length $`1+r(n-1)`$, so cutting that interval gives $`|S_n(x^r)|\le Y^r`$. On the degree-preserving primes any $`L=\lfloor(\log n)/(2UH)\rfloor+1`$ coordinates distinguish all words; there are at least $`L`$ such probes by the preceding count. Thus $`\log Y\ge n\log2/(2UL)\gg nH/\log n`$. For this transfer alone the factor $`\log n`$ remains; the single native atom bound already gives $`E\gg_C nH`$ in this branch. Averaging coordinate collisions as in the Plotkin bound gives for $`D=\#\mathcal P`$, $`D^{-1}\sum_{r\in\mathcal P}|S_n(x^r)|^{-1}\le\epsilon+2^{-n}`$. More generally for arbitrary lists of at most $`s`$ values per probe, the number of words hitting lists on at least $`t`$ coordinates is at most
```math
              \frac{t-\epsilon D}{t^2/(sD)-\epsilon D},
                  \qquad t>D\sqrt{s\epsilon}.
```
Assign exactly $`t`$ hits to each such word. If there are $`a`$ words, the sum of squared occupancies of the at most $`sD`$ coordinate/value boxes is at least $`(at)^2/(sD)`$ and at most $`at+a(a-1)\epsilon D`$. This list statement requires neither independent outcomes nor distinct prescribed values between coordinates.

## A positive original-width scalar at a prime stride

One can relax the smallness assumption when joint decoding is unnecessary. Either $`E\ge c_C n/\log n`$ or there is $`U'=\tau_C/H+O(1)\ll_C(\log n/\log\log n)^3`$ such that at least nine tenths of the primes $`r\in[U',2U']`$ satisfy $`E_n(x^r)\ge c'_C n`$. Choose $`0<\tau_C<1/(8C)`$; the lift still has $`d\log n=o(n)`$ and $`H\ll_C c_C/\log n`$, so every width-$`n`$ equality at such a probe agrees with its native equality. The relative cost of degree drops is $`O(\log d/U')`$, made at most $`1/10`$ by shrinking $`c_C`$. At each remaining site $`rH\ge\tau_C/2`$, and the native maximum-atom inequality gives a fixed positive rate at the actual scalar $`x^r`$. [Native maximum-atom inequality](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

The same nine tenths can satisfy $`\mathrm{ord}(x^r)\ge n`$. If $`q\ge2nU'`$, this holds even when $`r\mid q`$. Otherwise only prime divisors of $`q\lt 2nU'`$ can fail. Their fraction is $`O(\ln(2nU')/U')`$, again made small alongside the degree drops by the choice of $`c_C`$. If $`q\le n^A`$ for fixed $`A`$, remove every prime divisor of $`q`$ at a relative cost $`O_A(\ln n/U')`$. After adjusting the threshold constant in terms of $`A,C`$, at least nine tenths of the probes then have the exact original order $`q`$ and the same positive rate. For $`E=o(n/\ln n)`$ each of these admissible proportions tends to one under its stated order hypothesis.

One can select $`O_C(\ln n)`$ prime tests in advance, independent of the mark, to find one eligible scalar of positive rate whenever $`E\lt c_C n/\ln n`$. For each dyadic $`V`$ between a sufficiently large multiple of $`\ln n`$ and the stated upper bound for $`U'`$, take $`\lceil10\ln(2n)/\ln(V-1)\rceil`$ primes of $`[V,2V]`$. The prime number theorem ensures this many are available. Choose the scale $`U'/2\lt V\le U'`$, including the adjacent endpoint scale if needed. Degree loss there excludes at most $`2\ln n/\ln(V-1)`$ probes. Order loss excludes at most $`\ln(2nU')/\ln V`$ more, or none if $`q\ge2nU'`$. A surviving prime has $`rH`$ bounded below in terms of $`C`$, and $`r\le2U'`$ retains the norm bound. There are $`O(\ln\ln n)`$ scales, with $`O(\ln n/\ln\ln n)`$ tests per scale.
