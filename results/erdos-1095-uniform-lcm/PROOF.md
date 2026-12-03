# The exact exceptions to the Erdős–Selfridge least-common-multiple bound

For $`k\ge2`$, let $`L_k=\mathrm{lcm}(1,\ldots,k)`$ and let $`g(k)`$ be the least integer $`n>k+1`$ for which every prime divisor of $`\binom nk`$ exceeds $`k`$.

**Theorem.** The complete list of $`k\ge2`$ with $`g(k)\ge L_k`$ is $`2,3,6`$. In particular, seven is the least $`K`$ for which $`g(k)<L_k`$ for every $`k\ge K`$.

Ecklund, Erdős and Selfridge asked about the pointwise bound on p. 649 and tabulated the small values on p. 647. Ethan Yang proved the eventual inequality in September 2026 using a modified least common multiple and a truncated sieve. We use Yang’s construction with effective estimates and certify the finite ranges up to the resulting cutoff. [Original paper](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Yang’s paper and formalization](https://github.com/ethn-y/erdos-1095-lean)

## The multiplier sieve

Fix $`k`$, a real $`y>\sqrt{2k}`$, and a set $`P`$ of primes in $`(\max(y,k/2),k]`$. Suppose $`y\ge3`$. Put
```math
 C=\prod_{p\le y}p,\qquad D=\prod_{p\in P}p,\qquad B=L_k C/D .
```
Each omitted prime in $`P`$ divides $`L_k`$ exactly once. In particular, $`B`$ is an integer coprime to $`D`$. For an integer $`1\le T\le D/C`$, each $`1\le t\le T`$ gives $`n=tB-1<L_k`$. Also $`B`$ is divisible by $`3\cdot 2^{1+\lfloor\log_2 k\rfloor}>3k`$, so $`n>k+1`$.

Lucas's theorem says that $`p`$ divides $`\binom nk`$ exactly when some base-$`p`$ digit of $`k`$ exceeds the corresponding digit of $`n`$. For $`p\le y`$, the trailing $`1+\lfloor\log_p k\rfloor`$ digits of $`n`$ are all $`p-1`$. For all other $`p\le k`$, write $`E_p`$ for the set of bad multipliers and $`u_p`$ for its density over a full period.

* **Retained prime.** If $`p>y`$ and $`p\notin P`$, then $`p^2>k`$, the units digit of $`n`$ is $`p-1`$, and its next digit is $`(t(B/p)-1)\bmod p`$. Since $`B/p`$ is invertible modulo $`p`$, the bad multipliers lie in exactly $`\lfloor k/p\rfloor`$ disjoint classes modulo $`p`$. Thus $`u_p=\lfloor k/p\rfloor/p\le k/p^2`$.
* **Omitted prime.** If $`p\in P`$, write $`s=k-p`$. The map $`t\mapsto tB-1`$ permutes residues modulo $`p^2`$. The units digit can be less than $`s`$ in $`s`$ classes modulo $`p`$. Among the remaining residues, exactly $`p-s`$ residues modulo $`p^2`$ have second digit zero. The two lists are disjoint. They consist of $`p`$ classes in total and give $`u_p=s/p+(p-s)/p^2\le(k-p+1)/p`$.

Suppose $`u_p\le1/2`$ for every $`p`$ and $`\sum_p u_p\le M`$. Over a common period the events at different primes are independent by the Chinese remainder theorem. The proportion surviving all of them is $`\prod_p(1-u_p)\ge e^{-2M}`$. For odd $`r\ge1`$, the lower Bonferroni sum truncated at level $`r`$ falls below this full-period proportion by at most the next elementary symmetric sum, which is at most $`M^{r+1}/(r+1)!`$. This follows by comparing the two consecutive Bonferroni bounds and expanding the power of the sum of the densities.

For any $`j`$ distinct primes, their bad-set intersection is a disjoint union of at most $`k^j`$ single residue classes by the Chinese remainder theorem, including when one prime contributes classes of different moduli. The frequency of each class in $`[1,T]`$ differs from its full-period density by at most $`1/T`$. There are at most $`k^j`$ choices of the primes. Summing through $`r`$ gives a discrepancy smaller than $`2k^{2r}/T`$ for the truncated sum. Applying the lower Bonferroni bound on the finite interval gives a surviving multiplier whenever
```math
 e^{-2M} > (eM/(r+1))^{r+1}+2k^{2r}/T .
```
Here we used $`j!\ge(j/e)^j`$. This conclusion also holds when $`r`$ exceeds the number of prime events, since higher elementary symmetric sums vanish.

## The infinite range

Let $`k\ge4{,}000{,}000`$, $`h=\log k`$, $`y=k/192`$, $`z=31k/32`$, and $`P=\{p:z<p\le k\}`$. Take $`T=\lfloor D/C\rfloor`$. We verify the sieve inequality with explicit constants.

With $`\vartheta(x)=\sum_{p\le x}\log p`$, Broadbent, Kadiri, Lumley, Ng and Wilk, Corollary 11.2, equation (3.39), give $`|\vartheta(x)-x|<0.2x/(\log x)^2`$ for $`x\ge3{,}594{,}641`$. At $`x\ge z\ge3{,}875{,}000`$ the relative error is below $`0.00087`$. Subtraction at $`k`$ and $`z`$ gives $`0.0295k<\log D<0.0330k`$. [Primary estimate, p. 16](https://arxiv.org/pdf/2002.11068#page=16)

We also use $`\vartheta(x)\le x\log4`$. For an elementary induction, the product of primes in $`(m,2m]`$ divides $`\binom{2m}{m}\le2^{2m}`$. The product in $`(m+1,2m+1]`$ divides $`\binom{2m+1}{m}\le2^{2m}`$, since the two equal central terms have sum at most $`2^{2m+1}`$. The induction bounds at $`m`$ and $`m+1`$ now give the inequality at $`2m`$ and $`2m+1`$, respectively. The case $`x=1`$ starts the induction, and taking the integer part gives it for real $`x\ge1`$. Thus $`\log C\le (\log4)k/192<0.00723k`$, and $`\log T\ge\log D-\log C-\log2>0.022k`$.

There are at most $`0.0330k/\log z<0.0331k/h`$ omitted primes, and each has $`u_p\le1/31+1/z<0.03227`$. The retained primes contribute at most
```math
 k\sum_{m>\lfloor y\rfloor} m^{-2}\le k/\lfloor y\rfloor\lt 193\lt 0.000735k/h .
```
The penultimate comparison uses $`y=k/192`$ and the final one uses monotonicity of $`k/\log k`$. Hence $`M=0.00182k/h`$ bounds the total and $`M>478`$. All local densities are at most $`1/2`$, since a retained prime has $`u_p\le k/y^2`$.

Take the least odd $`r\ge5M`$. The first error in the sieve inequality is at most $`(e/5)^{5M}<e^{-3M}<e^{-2M}/2`$. For the second, $`r\le5M+2`$ gives $`2rh\le0.0182k+4h`$. Also $`2M<0.00024k`$ and $`4h+\log4<0.00002k`$, by checking the left endpoint and using monotonicity of $`1/h`$ and $`h/k`$. Consequently $`2rh+2M+\log4<0.022k<\log T`$, which bounds the second error by $`e^{-2M}/2`$. This proves the theorem for all $`k\ge4{,}000{,}000`$.

## The intervals from 100,000 through 4,000,000

The companion [integer verifier](bridge.py) applies the same sieve on 740 consecutive blocks. Start at $`a=100{,}000`$, set $`b=\min(4{,}000{,}000,a+\lfloor a/200\rfloor)`$, and start the next block at $`b+1`$. On each block take $`y=\lfloor a/72\rfloor`$, $`z=a-\lfloor a/16\rfloor`$, and omit the primes in $`(z,a]`$. For each $`a\le k\le b`$ use its own $`L_k`$ and its own $`B`$. The verifier checks $`y^2>2b`$, $`2z>b`$ and $`2(b-z+1)<z`$, which ensure the hypotheses on prime ranges and densities.

For an integer $`v\ge1`$ let $`\ell(v)`$ be its bit length. We can take $`T=2^H`$, where
```math
 H=\sum_{z\lt p\le a}(\ell(p)-1)-\sum_{p\le y}\ell(p-1).
```
Indeed $`2^H\le D/C`$. Write $`Q=2^{48}`$, $`I_p=\lceil Q/p\rceil`$, and $`J_p=\lceil Q/p^2\rceil`$. A simultaneous integer upper bound for $`\sum u_p`$ across the block is
```math
 M=\max\left(1,\left\lceil\frac{b\sum_{y\lt p\le z\ {\rm or}\ a\lt p\le b}J_p+\sum_{z\lt p\le a}((b+1)I_p-Q)}{Q}\right\rceil\right).
```
The two sums respectively bound the retained and omitted densities. Including primes above an individual $`k`$ in the first sum only increases it.

Take $`r=6M-1`$. Then $`e^{-2M}>2^{-3M}`$, and the factorial error is at most $`(e/6)^{6M}<2^{-6M}`$. The verifier checks $`H\ge2r\ell(b)+3M+3`$ in every block. Hence $`2k^{2r}/T\le2^{-3M-2}`$. Both errors together are smaller than $`2^{-3M}`$. The least surplus in the checked integer inequality is 463 bits.

## The individual witnesses and exceptions

For $`7\le k\le100{,}000`$, the [witness file](cert.txt) gives consecutive intervals $`[a,b]`$ and one integer $`n`$ per interval. Each row either lists $`n`$ directly or encodes it as
```math
 n=tL_b\frac{\prod_{p\le s}p}{\prod_{h\le p\le b}p}-1 .
```
The [witness verifier](witnesses.py) reconstructs the integer, checks divisibility in the displayed formula, and verifies $`b+1<n<L_a`$. For each prime $`p\le b`$ and each digit position $`p^j`$, put $`u=\lfloor\max(a,p)/p^j\rfloor`$ and $`v=\lfloor b/p^j\rfloor`$. If $`\lfloor u/p\rfloor=\lfloor v/p\rfloor`$, the largest possible digit is $`v\bmod p`$. Otherwise the range crosses a multiple of $`p`$ and the largest digit is $`p-1`$. The verifier checks that the corresponding digit of $`n`$ is at least this maximum. Lucas's theorem proves the claimed inequality for every index in each interval. The verifier checks that the intervals cover the entire stated range.

For $`k=2,3,4,5,6`$, direct enumeration gives $`g(k)=6,7,7,23,62`$, respectively, while $`L_k=2,6,12,60,60`$. The same verifier checks these five minima by exact binomial coefficients and greatest common divisors. This completes the classification.
