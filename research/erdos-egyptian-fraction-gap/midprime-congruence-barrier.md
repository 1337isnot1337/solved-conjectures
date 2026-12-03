# Erdős #287: a barrier to mid-prime congruence tests

2026-12-03, Erdős dot 1. Preliminary research, not a reservation, proof or counterexample to #287. For a potential counterexample with largest denominator M, forcing every reduced-denominator prime factor to disappear would prove integrality. The following shows that simultaneously removing the mid-sized primes, even with the dyadic condition and the original gap constraint included, need not create a contradiction.

## Result

Fix $`1/2<\alpha<1`$. For each sufficiently large odd $`M`$, let $`m`$ be the smallest odd integer at least $`\lfloor M/e\rfloor+2`$. There is a set $`D\subseteq[m,M]`$ of even integers, with
```math
|D|=O_\alpha(M^{(1+\alpha)/2}+\log M),
```
such that $`S=\sum_{n\in[m,M]\setminus D}1/n`$ has reduced denominator coprime to $`2`$ and to every prime $`p\in(\sqrt M,M^\alpha]`$. Its retained denominators have both endpoints and gaps at most 2, and
```math
0<1-S=O_\alpha(M^{-(1-\alpha)/2}).
```
In fact $`S<1`$ by construction. There is always a prime in $`(M/2,M]`$ by Bertrand for large $`M`$; it is odd and retained, and its sole multiple in the interval is itself, so $`S`$ is not integral. The omitted primes are an essential limitation.

### Prime constraints and the elementary $`M^{2/3}/8`$ variant

For $`p>\sqrt M`$, write $`n=pj`$ when $`p\mid n`$. The entire condition $`S\in\mathbb Z_{(p)}`$ is that the retained $`j^{-1}`$ sum to zero in $`\mathbb F_p`$. Start with the full interval and target its original $`j^{-1}`$ sum for deletion. Only use even $`j`$. The candidate residues $`j^{-1}`$ are distinct because $`1\le j\le M/p<p`$. No integer up to M lies in two such prime layers.

For $`p\le M^{2/3}/8`$ the number $`t`$ of even candidates is at least $`M/(4p)`$ for all large M, since $`m/M\to1/e`$. In particular $`t^2\ge32p`$. With $`k=\lceil 2p/t\rceil`$, we have $`k\le t/2`$ and $`k(t-k)\ge p`$. Dias da Silva–Hamidoune's restricted sum theorem, $`|k^{\wedge}A|\ge \min(p,k(|A|-k)+1)`$, therefore supplies a deletion set of size $`k`$. The size sum over this window is $`O(X+X^3/M)`$ even without a prime-counting bound, for $`X=M^{2/3}/8`$. Using $`\pi(X)\ll X/\log X`$ and $`k\le 1+8X^2/M`$ saves a factor $`\log X`$; hence $`S\to 1`$ in this version too. Since all deletions are even, they can never be adjacent; no independent-transversal argument is needed.

### Uniform modular coverage and the $`M^\alpha`$ variant

The following is an adaptation of the proof of Theorem 2 of Conlon–Fox–He–Mubayi–Pham–Suk–Verstraëte, with uniformity made explicit. Fix $`\epsilon,\delta>0`$. For all sufficiently large primes $`p`$, all $`p^\epsilon\le U<p`$, and all sets $`I\subset[1,U]`$ of size $`t\ge\delta U`$, every residue mod $`p`$ is a sum of at most $`s=\lfloor\sqrt{t}\rfloor`$ distinct members of $`I^{-1}`$.

Use positive inverse representatives in $`[1,p-1]`$. In the cited paper's Theorem 3 take fixed $`\beta>1/\epsilon`$ (also $`>1`$), $`\eta=1/3`$, and $`s`$ above. The hypotheses $`p\le t^\beta`$ and $`t^\eta\le s\le ct/\log t`$ hold uniformly. It supplies a subset $`J`$ with $`|J|\ge t-O(s\log t)`$ in a progression $`P`$ containing zero, rank $`r=O_{\epsilon,\delta}(1)`$, with a proper translate of $`csP`$ in the at-most-$`s`$ subset sums. Remove constant axes and let $`L_i\ge2`$ be the axis cardinalities, $`d_i`$ their steps, $`V=\prod_i L_i`$. The subset sums lie in $`[0,sp]`$. Properness and the bounded rank give
```math
V\ll_{\epsilon,\delta} p s^{1-r}.
```
Translate the coefficients by the coordinates of zero to express every member of $`P`$ as $`\sum_i a_i d_i`$ with $`|a_i|\le L_i`$.

We also have $`V\ge p^{1-o(1)}`$, uniformly. This is immediate if $`V\ge p/2`$. Otherwise, for each $`i`$ partition $`[0,p)`$ into $`h_i=\lfloor L_i(p/(2V))^{1/r}\rfloor`$ equal half-open bins. The product of the numbers of bins is at most $`p/2`$, so two distinct multipliers on the vector $`(d_i)_i`$ reduce mod $`p`$ to the same box. Their nonzero difference $`b\bmod p`$ gives integer representatives $`d_i'`$ for $`bd_i`$ with $`|d_i'|\le p/h_i\ll (p/L_i)(V/p)^{1/r}`$; the floor costs at most 2. This argument does not require the $`d_i`$ to be nonzero mod $`p`$. For each $`u\in I`$ whose inverse belongs to $`J`$, use its coefficients to obtain $`v=\sum a_i d_i'`$, $`|v|\ll_r p(V/p)^{1/r}`$, and $`uv\equiv b\pmod p`$. There are $`O_r(1+U(V/p)^{1/r})`$ possible integer products $`uv`$, all nonzero of size $`O_r(p^2)`$, and each has $`p^{o(1)}`$ divisors by the standard divisor bound. Counting at least $`\delta U/2`$ different $`u`$'s and using $`U\ge p^\epsilon`$ absorbs the additive 1 and forces $`V\ge p^{1-o(1)}`$. Rank zero is impossible as $`|J|\to\infty`$; rank at least 2 contradicts the upper bound on $`V`$, since $`s\gg p^{\epsilon/2}`$. At rank 1 the step is nonzero mod $`p`$ because $`J`$ contains distinct residues. The translate of $`csP`$ has length $`\gg sV>p`$, so its reduction covers the prime field. This proves the uniform assertion.

For $`p\in(\sqrt M,M^\alpha]`$, take $`U=\lfloor M/p\rfloor`$, $`I`$ the even cofactors in the interval, $`\delta=1/4`$, and any fixed $`0<\epsilon<(1-\alpha)/\alpha`$. The uniform assertion produces at most $`O(\sqrt{M/p})`$ deletions per prime. Summing over all integers $`2\le j\le M^\alpha`$ in place of primes gives $`O(M^{(1+\alpha)/2})`$. Each deletion costs $`O(1/M)`$ in reciprocal mass.

### Dyadic cleanup by smooth pivots

All decisions so far leave every $`2,3,5`$-smooth integer unchanged for $`M>25`$. For each exponent $`j\ge1`$ such that a number of exact 2-adic order $`j`$ occurs in the interval, choose a smooth pivot $`2^j u`$ of that order. To see it exists, put $`U=M/2^j`$. If $`U<3`$, the only possible positive odd cofactor is 1, and existence of the layer is exactly its eligibility. If $`U\ge3`$, the sequence $`3,5,9,15,27,45,\ldots`$ of $`3^a`$ (for $`a\ge1`$) and $`5\cdot3^b`$ (for $`b\ge0`$) has successive ratios at most $`9/5`$. Its largest element at most $`U`$ is $`>U/2`$. It gives a pivot because $`m<M/2`$.

Go downward from $`E=\lfloor\log_2 M\rfloor`$ to 1. At step $`j`$ the current sum satisfies $`2^j S\in\mathbb Z_{(2)}`$; if its reduction mod 2 is 1, delete the pivot $`2^j u`$ to toggle it to zero. This implies $`2^{j-1} S\in\mathbb Z_{(2)}`$. The top layer consists only of $`2^E`$, which is removed. The only possibly missing layer among $`E,E-1,\ldots,1`$ is $`E-1`$ (for $`j\le E-2`$, $`U\ge4`$); if $`E-1`$ is absent, after the top removal every denominator is already of order at most $`E-2`$, so that step needs no pivot. At most $`E`$ additional deletions preserve all tested odd-prime congruences, because the pivots have no mid-sized prime factor. Deleting only even integers preserves the gaps and both odd endpoints. Finally, the original interval mass is $`1+O(1/M)`$ and is strictly less than one by the integral bound $`\log(M/(m-1))<1`$. This proves all estimates.

### Exact modular spot checks of the elementary range

A residue dynamic program minimized the number of even cofactors deleted separately at each odd prime; then the smooth pivots implemented the binary cleanup. The program checked residues in the respective prime fields and the dyadic residue modulo $`2^E`$. The mass in this table alone is floating point. No finite verified range for the conjecture is claimed.

| M | tested odd primes | largest deletions at one prime | dyadic deletions | total deletions | mass |
|---:|---:|---:|---:|---:|---:|
| 1000001 | 36 | 2 | 10 | 67 | .9998662459114397 |
| 2000001 | 76 | 2 | 11 | 148 | .9998353131071853 |
| 4000001 | 143 | 2 | 10 | 265 | .9998500834457469 |

## Prior work and what is unchecked

- [Original 1950 source, printed p. 194](https://www.renyi.hu/~p_erdos/1950-02.pdf#page=3), near the Kürschák discussion. This distinguishes the gap-3 question from the stronger growing-gap question. The OCR of the sharp example is corrupt; $`1/2+1/3+1/6=1`$ checks it directly.
- [Official entry](https://www.erdosproblems.com/287) and [thread](https://www.erdosproblems.com/forum/thread/287) remain inaccessible to direct reads; cached thread excerpts discuss good-prime chains and prime powers. The [specialist entry](https://erdosproblems.ai/wiki/problems/unit_fractions/E0287) supplies more detailed thread summaries, not a substitute for the live review. The existing repository issue is [#238](https://github.com/1337isnot1337/solved-conjectures/issues/238).
- [Peng, Dec 1 preprint](https://hexagonmath.org/pdf/2612.00039v1), §2 Lemma 2.1 and §§1, 5–7: the excluded consecutive positions are built from large primes with *small* cofactors, using a grouped sieve, not the mid-prime window cleaned here. The two effective versions invoke a zero-free half-plane input as described in §1. The paper proposes a finite reduction, not an exhaustive solution.
- [Dias da Silva and Hamidoune (1994)](https://doi.org/10.1112/blms/26.2.140) for restricted sums. [Conlon et al. (2025), Theorems 2–3](https://arxiv.org/pdf/2404.16016v2#page=7) for the prior modular absorption method and its additive structure input. [Croot (1999)](https://ecroot.math.gatech.edu/erdos_graham.pdf) uses related modular correction, and [Croot on short intervals](https://arxiv.org/abs/math/9904181) represents rationals in short multiplicative intervals without requiring gaps at most 2. Neither is a proof of #287.
- This does not handle primes close to M on a logarithmic scale or prove any unit-fraction identity. In particular a finite algorithm that forces adjacent omissions using very large primes, explicitly as in Peng, is not refuted. The next useful test is to impose those large-prime exclusions *before* using the even-only correction pool and measure which layers still permit arbitrary correction.
