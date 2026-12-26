# A counterexample to the adjacent gcd prediction of Erdős, Freud and Hegyvári

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Which constant?

Write $`\mathbb N=\{1,2,\ldots\}`$. For each bijection $`a:\mathbb N\to\mathbb N`$ put

```math
g_i(a)=\gcd(a_i,a_{i+1}),\qquad
L(a)=\liminf_{i\to\infty}\frac{g_i(a)}{i},\qquad
\gamma=\sup_a L(a).
```

Erdős, Freud and Hegyvári proved that some permutation satisfies $`g_i(a)>i/2`$ for every $`i\ge1`$ and that every permutation satisfies $`L(a)\le61/90`$. They suggested $`1/2`$ as the sharp value of the latter bound. See Theorem 5, (6)–(7) and the sentence after (7), *Arithmetical properties of permutations of integers*, Acta Mathematica Hungarica **41** (1983), p. 170, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=2>.

**Theorem.** There are bijections $`a,b:\mathbb N\to\mathbb N`$ with

```math
L(a)=\frac{108}{215}>\frac12,\qquad
L(b)=\frac{125}{248}>\frac{108}{215}.
```

In particular $`\gamma>1/2`$. For each real $`c\lt L(b)`$ there is an $`I=I(c)`$ such that $`g_i(b)>ci`$ for every $`i\ge I`$. The permutation $`b`$ is fixed before choosing $`c`$.

## 2. Joining blocks into one permutation

The five-term block

```math
A=(9,36,12,24,8)
```

comes from Erdős, Freud and Hegyvári’s Remark 1, p. 175, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=7>. Terms 4 through 8 of their finite example are $`j(54,216,72,144,48)=6jA`$. We will use many disjoint copies of $`A`$ at different scales. Section 4 also uses $`B=(15,60,20,80,16)`$.

For $`R=A,B`$ let $`d_R`$ be the smallest entry. The successive gcds are

```math
A:\ (9,12,12,8),\qquad B:\ (15,20,20,16).
```

In each case the minimum gcd equals $`d_R`$. Take pairwise disjoint blocks $`kR`$, meaning that we multiply all entries of $`R`$ by $`k\in\mathbb N`$ and keep their order. Give each block its smallest entry $`kd_R`$ as label. Make each remaining integer a singleton with its own value as label. The labels are distinct. In both applications there are infinitely many blocks of type $`A`$, and for a fixed positive integer $`D`$ every multiple of $`D`$ is a singleton.

We adapt the common multiples from the proof of Theorem 5 on p. 174, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=6>. Write the block of least label. At each subsequent step take the least label still available, skipping singletons whose values have appeared. Let $`x`$ be the last entry written and $`y`$ the first entry of the chosen block.

For the $`j`$-th join, starting with $`j=1`$, choose as connector the smallest positive integer divisible by $`D,x,y`$ that exceeds $`2^j`$, every entry written so far and every entry of the chosen block. Write the connector and then the entire chosen block.

The connector is a fresh singleton with label larger than the chosen label. It can never take an entry from a five-term block. At each finite step there are still infinitely many such blocks to come. Each label has only finitely many smaller labels, so its block is eventually written or its singleton has already served as a connector. This proves bijectivity. In particular every block we write has a following connector.

### Counting positions

Group each written block with the connector that **follows** it. For $`t\in\mathbb N`$ let $`P(t)`$ be the total length of these groups through label $`t`$. A group contains two or six positions. If the left position $`i`$ of an edge belongs to the group labeled $`t`$, then

```math
P(t)-5\le i\le P(t),\qquad g_i\ge t.
```

Indeed, the internal gcds meet the bound. If the block ends in $`x`$ and the next one starts with $`y`$, the two edges through the connector have gcds $`x\ge t`$ and $`y>t`$, respectively. The second edge starts at $`P(t)`$. This accounts for the transition even if several intervening labels were skipped.

Write $`U_R(z)`$ for the number of chosen scales $`k\le z`$ of type $`R`$ and $`S(t)`$ for the number of connectors of value at most $`t`$. Then $`0\le S(t)\le\log_2 t`$ and

```math
P(t)=2t+
\sum_{R\in\{A,B\}}\left(
6U_R(t/d_R)-2\sum_{r\in R} U_R(t/r)
\right)-2S(t).
```

Start with two positions per integer through $`t`$. Each entry $`kr\le t`$ of a five-term block removes a singleton. Each label $`kd_R\le t`$ adds all six positions, even when some entries exceed $`t`$. Finally, each skipped singleton would have occupied two positions with its own connector. Its earlier use as a connector is already included in the preceding count.

Suppose $`U_R(z)=\rho_R z+o(z)`$, allowing an absent family to have density zero. The two coefficients saved per unit density are

```math
\begin{aligned}
2\sum_{r\in A}\frac1r-\frac68&=\frac79-\frac34=\frac1{36},
\\ 2\sum_{r\in B}\frac1r-\frac6{15}&=\frac5{12}-\frac25=\frac1{60}.
\end{aligned}
```

Thus $`P(t)/t\to\alpha=2-\rho_A/36-\rho_B/60`$. The assigned label $`t`$ tends to infinity with $`i`$, so $`i/t\to\alpha`$ on the whole sequence. It follows that $`\liminf_i g_i/i\ge1/\alpha`$. In each block $`kA`$ the edge from $`24k`$ to $`8k`$ starts at $`P(8k)-2`$ and has gcd $`8k`$. There are infinitely many such edges, proving equality.

## 3. A single family suffices

Use only $`kA`$ for $`\gcd(k,6)=1`$. Removing all powers of 2 and 3 from any entry recovers $`k`$, and division by $`k`$ recovers the multiplier. This proves disjointness. No entry of these blocks is divisible by 16, so use $`D=16`$. The two reduced residue classes modulo 6 give $`\rho_A=1/3`$. Hence

```math
\alpha=2-\frac1{108}=\frac{215}{108},\qquad
L(a)=\frac{108}{215}=\frac12+\frac1{430}.
```

## 4. Two families at once

Let $`v_p(n)`$ denote the exponent of the prime $`p`$ in $`n`$. This time use exactly the following scales.

* For $`kA`$ require $`4\mid v_2(k)`$, $`2\mid v_3(k)`$ and $`v_5(k)=0`$.
* For $`kB`$ require $`v_2(k)\bmod 4\in\{0,1\}`$ and $`v_3(k)=v_5(k)=0`$.

For an entry $`n`$ put $`u=v_2(n)\bmod 4`$, $`w=v_3(n)`$ and $`z=v_5(n)`$. In the order of $`A`$ the pairs $`(u,w\bmod 2)`$ are

```math
(0,0),\ (2,0),\ (2,1),\ (3,1),\ (3,0).
```

In the order of $`B`$ the triples $`(\lfloor u/2\rfloor,w,z)`$ are

```math
(0,1,1),\ (1,1,1),\ (1,0,1),\ (0,0,1),\ (0,0,0).
```

Within either family this determines the multiplier and hence the scale. Across the families, only the last entry $`16k`$ of $`kB`$ can have $`z=0`$, as all entries of the first family do. It has $`u\le1`$ and $`w=0`$. The only multiplier in $`A`$ allowing $`u\le1`$ is 9, which forces $`w\ge2`$. Thus all blocks are disjoint. Every entry has $`z\le1`$, so use $`D=25`$.

The density of $`v_p(k)=e`$ is $`(1-1/p)p^{-e}`$. For fixed exponents these densities multiply by the Chinese remainder theorem. Discarding exponents at least $`E`$ costs at most $`2^{-E}+3^{-E}+5^{-E}`$ in upper density, so we may sum the geometric series. This gives

```math
\begin{aligned}
\rho_A&=\frac{1/2}{1-1/16}\cdot\frac{2/3}{1-1/9}\cdot\frac45
=\frac8{25},
\\ \rho_B&=\frac{1/2+1/4}{1-1/16}\cdot\frac23\cdot\frac45
=\frac{32}{75}.
\end{aligned}
```

Now $`\rho_A/36+\rho_B/60=2/125`$. Thus $`\alpha=248/125`$ and $`L(b)=125/248`$, proving the theorem.

**The first few positions.** In each construction the first seven labels are unskipped singletons. The block $`A`$ then occupies positions 15–19. Its final internal edge has $`g_{18}=8\lt9`$. Neither example satisfies (6) at every index. The conclusion concerns the liminf in (7).

## Appendix A. A universal upper bound

Chengshuang Ji reported the upper bound $`13/20`$ for this liminf in 2011. See the abstract of *排列中相邻两项的最大公因子*, <https://www.oalib.com/research/5141837>. We prove $`L(a)\le13/24`$ for every permutation using a finite inequality on sums of reciprocals.

### A.1. The finite inequality

For an ordered list of $`\ell\ge1`$ distinct positive integers $`b_1,\ldots,b_\ell`$, let $`d`$ be its smallest adjacent gcd, or $`b_1`$ for a singleton. We claim that

```math
\sum_{i=1}^{\ell}\frac{d}{b_i}\le \frac{13}{24}(\ell+1).
```

Call the numbers $`w_i=d/b_i`$ weights and those exceeding $`1/2`$ peaks. All weights are distinct and at most 1. Dividing two adjacent entries by their gcd gives distinct positive integer quotients, each at most the reciprocal of its weight. Thus at a peak $`x`$ the quotient is 1 and each neighboring weight is $`x/m`$ for an integer $`m\ge2`$. Peaks cannot be adjacent.

Two adjacent nonpeaks cannot both exceed $`1/3`$. Their entries would be in $`[2d,3d)`$ and their quotients at most 2, forcing one entry to be twice the other. Nor can two adjacent weights both lie in $`(1/4,1/3]`$. The entries would lie in $`[3d,4d)`$ while the larger of two distinct quotients at most 3 is at least $`3/2`$ times the smaller.

If there are no peaks the claim follows immediately. Otherwise split the list at the peaks, assigning half of each peak to each side. A gap between consecutive peaks $`x,y`$ has weight $`W`$ equal to $`(x+y)/2`$ plus the sum of its $`h\ge1`$ intervening nonpeaks. The two tails each contain half a peak and $`h\ge0`$ nonpeaks. Give each part a budget of $`13(h+1)/24`$. For $`p`$ peaks there are $`p+1`$ parts and $`\ell-p`$ nonpeaks, so the budgets sum to the claimed upper bound.

### A.2. Which gaps can exceed their budgets?

A tail weighs at most $`(h+1)/2`$. Two consecutive nonpeaks weigh at most $`5/6`$ together. Three consecutive nonpeaks weigh at most $`7/6`$, as follows.

If at most one of the three exceeds $`1/3`$, add $`1/2+1/3+1/3`$. Otherwise both outer weights exceed $`1/3`$. Write the entries as $`a,b,c`$, so $`a,c\in[2d,3d)`$ and $`b\ge3d`$. For $`b\ge6d`$ use $`1/2+1/6+1/2`$. For $`b\lt6d`$ the distinct reduced fractions $`a/b,c/b`$ lie strictly between $`1/3`$ and 1, with numerators at most 2 and denominators at most 5 by the adjacent gcds. The options are $`1/2,2/3,2/5`$. The last two have ratio $`5/3`$, too large for $`a,c`$. The pair $`1/2,2/3`$ requires $`b\ge4d`$ and gives total weight $`(9/2)d/b\le9/8`$. The pair $`1/2,2/5`$ requires $`b\ge5d`$ and gives $`(11/2)d/b\le11/10`$.

Pairing the nonpeaks, with one triple when $`h`$ is odd, now gives

```math
W\le\frac{x+y}{2}+
\begin{cases}
5h/12 & h\ge4\text{ even},
\\ 7/6+5(h-3)/12 & h\ge3\text{ odd}.
\end{cases}
```

Both estimates fit the budget even with $`x=y=1`$.

**One nonpeak.** Orient the gap so that $`x>y`$. The middle weight is $`x/m=y/n`$ with integers $`m>n\ge2`$. Thus

```math
W=x\frac{m+n+2}{2m}.
```

For $`m\ge n+2`$ this is at most 1. For $`m=n+1`$ it is $`x(1+1/(2n+2))=y(1+3/(2n))`$. To exceed $`13/12`$ we need $`n=2,3,4`$. Substituting these values gives the three rows below.

**Two nonpeaks.** The interior weights are $`x/m,y/n`$. If both are at most $`1/3`$, one is at most $`1/4`$ and $`W\le1+1/3+1/4\lt13/8`$. Otherwise orient the gap so that $`x/m>1/3`$. Then $`m=2`$ and $`y/n\le1/3`$. Divide the interior entries by their gcd. The first quotient is 1 or 2. The second entry is larger, so its ratio to the first has the form $`D/2`$ with an integer $`D\ge3`$. Consequently

```math
y=\frac{nx}{D},\qquad
W=x+\left(\frac12+\frac1n\right)y
=x\left(1+\frac{n+2}{2D}\right).
```

For $`n>D`$ this gives $`W=y(1/2+(D+1)/n)\le3/2`$. Equality $`n=D`$ would repeat an endpoint. For $`n\lt D`$ we get $`W\le x(3/2+1/(2D))`$. Exceeding $`13/8`$ therefore requires $`D=3`$, $`n=2`$, $`x>39/40`$ and $`y=2x/3`$. The excess is at most $`1/24`$, covered by the first row.

In every gap over budget the smaller peak $`y`$ has interior neighbor $`y/n`$ and the excess is bounded by $`e_n`$ as follows.

| $`n`$ | Range of $`y`$ | $`e_n`$ |
| --- | --- | --- |
| 2 | $`13/21\lt y\le 2/3`$ | $`1/12`$ |
| 3 | $`13/18\lt y\le 3/4`$ | $`1/24`$ |
| 4 | $`26/33\lt y\le 4/5`$ | $`1/60`$ |

### A.3. Paying the excess from the other side of a peak

Transfer each excess to the part on the other side of $`y`$, marking that endpoint of the receiving part. The three ranges are disjoint. If $`y`$ were the smaller peak of two gaps over budget, both neighbors would have weight $`y/n`$, impossible by distinctness. The larger peak of every gap over budget exceeds $`13/14`$, since for one nonpeak $`W\le7x/6`$ and for two we found $`x>39/40`$. Hence a receiving part is within budget before the transfer. At a marked endpoint the neighbor in the receiving part, if present, is $`y/k`$ with $`k\ge2`$ and $`k\ne n`$.

We check that adding all incoming amounts keeps each receiving part within budget.

**Tails and gaps with at least three nonpeaks.** In every row $`y/2+e_n\le1/2`$. Use the preceding estimates with each marked half peak replaced by $`1/2`$. This also covers empty tails.

**One nonpeak, both ends marked.** The weight is at most $`7/6`$ times the larger peak. If both are at most $`3/4`$, the total with transfers is at most $`(7/6)(3/4)+1/6=25/24`$. Otherwise the larger is in row 4 and the total is at most $`(7/6)(4/5)+1/60+1/12\lt13/12`$.

**One nonpeak, one end marked.** If the marked $`y`$ is the larger peak, use $`(7/6)(4/5)+1/12\lt13/12`$. Otherwise the other peak is $`z=\ell' y/k`$ with $`\ell'>k`$. Here $`k\ge n+1`$, since $`k=n`$ is excluded and $`k\lt n`$ would give $`z\ge(1+1/(n-1))y>1`$ by the table. We have $`W=z/2+(1/2+1/k)y`$.

* In row 2, $`k=3`$ forces $`\ell'=4`$ by $`z\le1`$, so $`W=3y/2\le1`$. For $`k\ge4`$ use $`W\le1/2+3y/4\le1`$.
* In row 3, $`k=4`$ forces $`\ell'=5`$, so $`W=11y/8\le33/32`$. For $`k\ge5`$ use $`W\le1/2+7y/10\le41/40`$.
* In row 4, $`k\ge5`$ gives $`W\le1/2+7y/10\le53/50`$.

In each case $`W+e_n\le13/12`$.

**Two nonpeaks, both ends marked.** Each side with its transfer contributes at most $`(1/2+1/k)y+e_n\le49/60`$ by the table. On at least one side $`y/k\le1/3`$. There either $`k\ge3`$, giving at most $`(5/6)(4/5)+1/12=3/4`$, or $`k=2`$ and $`y\le2/3`$, giving at most $`2/3+1/12=3/4`$. The sum is below $`13/8`$.

**Two nonpeaks, one end marked.** Write $`z`$ for the other peak. The contribution from $`y`$ before transfer is $`(1/2+1/k)y`$ and that from $`z`$ is at most 1.

* In row 2 we have $`k\ge3`$. If $`k\ge4`$, then $`W\le3/2`$. For $`k=3`$, if the other interior weight is at most $`1/3`$, then $`W\le5/6+5/9`$. Otherwise apply the two-nonpeak formula of A.2 starting at $`z`$, so $`y=3z/D`$. The case $`D=3`$ repeats an endpoint. For $`D=4`$ we have $`z\le8/9`$ and $`W\le(13/8)(8/9)`$. For $`D\ge5`$ we have $`W\le3/2`$. All these bounds leave at least $`1/12`$.
* In rows 3 and 4, if $`k=2`$ then $`y/2>1/3`$. Apply the same formula starting at $`y`$ to get $`W\le\max(3/2,5y/3)\le3/2`$. The remaining choices in row 3 have $`k\ge4`$, giving $`W\le1+(3/4)^2=25/16`$. In row 4, $`k\ge5`$ gives $`W\le1+(7/10)(4/5)=39/25`$. For the last possibility, row 4 with $`k=3`$, an opposite interior weight at most $`1/3`$ gives $`W\le5/6+(5/6)(4/5)=3/2`$. A larger one would give $`y=3z/D`$ with $`D\ge4`$, contradicting $`y>3/4`$. Again $`W+e_n\le13/8`$.

This accounts for every excess and proves the finite inequality.

### A.4. From lists to permutations

Suppose $`g_i(a)\ge ci`$ for every $`i\ge I`$, with $`c>0`$. Divide positions $`I,\ldots,N`$ into consecutive lists of a fixed length $`b`$ and possibly one shorter final list. A list starting at $`i`$ has $`d\ge ci`$, including a singleton since $`a_i\ge g_i(a)`$. Its reciprocal sum is at most $`13(b+1)/(24ci)`$. Summing over starts $`I,I+b,\ldots`$ gives

```math
\sum_{i=1}^N\frac1{a_i}
\le\frac{13}{24c}\left(1+\frac1b\right)\log N+O_{a,b,c,I}(1).
```

All integers up to $`cN`$ occur by position $`N`$ for $`N\ge I`$, since later entries are larger. Their reciprocal sum is $`\log N+O_c(1)`$. Divide by $`\log N`$, let $`N\to\infty`$ and then $`b\to\infty`$. This gives $`c\le13/24`$ for every positive $`c\lt L(a)`$, proving the upper bound.

## Appendix B. Finite approximation and attainment

We give rational bounds on $`\gamma`$ whose difference tends to zero. We then prove that one permutation attains $`\gamma`$. This argument is independent of the explicit bounds.

The factorization below has a precedent in N. McNew’s partition into sets $`M_{r,n,s}`$ in *Permutations and the divisor graph of [1, n]*, p. 12, <https://arxiv.org/pdf/2207.09652#page=12>. We use the common factor free of small primes to group consecutive entries of an infinite permutation.

### B.1. A finite minimization

Fix integers $`L\ge2`$ and $`M\ge1`$. Put

```math
P=\prod_{p\le L}p,\qquad \delta=\prod_{p\le L}(1-1/p),
```

where the products range over primes. Call an integer smooth here if it has no prime factor greater than $`L`$. Write each positive integer uniquely as $`rs`$, with $`\gcd(r,P)=1`$ and $`s`$ smooth. Let

```math
S=\{s\le M:s\text{ is smooth}\},\qquad
\tau=1-\delta\sum_{s\in S}\frac1s.
```

This includes $`1\in S`$. The density of integers with smooth part outside $`S`$ is $`\tau`$, by counting the complementary classes using $`\#\{r\le x:\gcd(r,P)=1\}=\delta x+O_L(1)`$. For fixed $`L`$ the reciprocal sum over all smooth numbers is $`1/\delta`$ by geometric series, so $`\tau\to0`$ as $`M\to\infty`$.

For any nonempty finite ordered block $`B`$ of distinct positive integers let $`d(B)`$ be its smallest adjacent gcd, or its single entry if it has length one. In either case $`d(B)\le\min B`$. Minimize over all partitions $`\mathcal B`$ of $`S`$ into blocks, including every ordering within each block. Define

```math
F=\min_{\mathcal B}\sum_{B\in\mathcal B}\frac{|B|+1}{d(B)},\qquad
Q=\delta F,\qquad C=Q+2\tau.
```

We will show

```math
\frac1C\le\gamma\le\frac{1+2/L}{Q}.
```

Each block costs at least the sum of its entries’ reciprocals, and the singleton partition costs twice the reciprocal sum. Hence $`1-\tau\le Q\le2(1-\tau)`$. Taking the first $`M`$ with $`\tau\le1/L`$ gives interval width

```math
\frac{2}{LQ}+\frac{2\tau}{QC}
\le\frac{2}{L(1-1/L)}+\frac{2}{L(1-1/L)^2}.
```

This specifies approximations by finite operations. The number of partitions may be large.

### B.2. Realizing a partition as a permutation

Consider a partition of $`\mathbb N`$ into finite ordered blocks with integer labels $`1\le t(B)\le d(B)`$. A block costs $`|B|+1`$ positions, including one connector. Assume that

```math
H(u)=\sum_{t(B)\le u}(|B|+1)
```

is finite at every cutoff and that $`\limsup_{u\to\infty} H(u)/u\le D`$ for some $`0\lt D\lt\infty`$. We construct a permutation with liminf at least $`1/D`$.

Write a least-label block, breaking ties by least entry. Whenever the current sequence ends in $`x`$, choose a least-label remaining block in the same way and let $`y`$ be its first entry. Take a multiple of both $`x`$ and $`y`$ larger than every written entry and every entry of the chosen block. This number belongs to another remaining block. Remove it there and retain the nonempty pieces on either side, each with its old label. Write the removed number as connector and then write the chosen block.

Splitting creates no internal edge, and each surviving entry is at least the old label. The pieces of a block of length $`b`$ cost at most $`(b-1)+2=b+1`$ positions together. Thus at each cutoff, the total cost of processed and pending blocks through that label never exceeds the original $`H(u)`$. This counts each processed block with its following connector even before we choose that connector.

No entry is repeated. Infinitely many finite blocks remain after every finite step. At any fixed cutoff the pending cost cannot increase and decreases each time a block through that cutoff is processed. Such blocks have precedence over every higher label. Each integer is therefore written, either in its block or as a connector, and the labels of the processed blocks tend to infinity. The edge starting at a position paid for by label $`t`$ has gcd at least $`t`$, including both edges at the join. Its index is at most $`H(t)`$. This proves the asserted liminf bound.

For the lower estimate in B.1 use a minimizing partition of $`S`$. For every $`r`$ coprime to $`P`$, take its scaled blocks $`rB`$ labeled $`r d(B)`$. Use the integers with smooth part outside $`S`$ as singletons labeled by their values. The earlier residue count gives

```math
H(u)=\delta F u+2\tau u+O_{L,M}(1)=Cu+O_{L,M}(1).
```

Indeed the complementary singleton count is $`\lfloor u\rfloor`$ minus the counts for the finitely many $`s\in S`$. This proves $`\gamma\ge1/C`$.

### B.3. Extracting partitions from a permutation

Suppose $`g_i(a)\ge ci`$ for all $`i\ge I`$ with $`c>0`$ and $`I>L`$. Among positions $`I,\ldots,N`$ keep just those with $`a_i\le Lci`$ and smooth part in $`S`$. Take the maximal runs of consecutive kept positions.

Consecutive kept entries have the same factor $`r`$ coprime to $`P`$. In fact

```math
\frac{a_i}{g_i(a)}\le L,\qquad
\frac{a_{i+1}}{g_i(a)}\le L(1+1/i)\lt L+1.
```

Both quotients are integers, so every prime factor of either is at most $`L`$. Each run thus lies in one $`rS`$ and has length $`b\le |S|`$. Its ordered block of values $`B'`$, starting at $`i`$, satisfies $`d(B')\ge ci`$, also for a singleton. Consequently

```math
\frac{b+1}{d(B')}
\le\frac1c\sum_{h=0}^b\frac1{i+h}+O_{L,M,c}(i^{-2}).
```

Indeed $`1/i-1/(i+h)\le h/i^2`$. Each run uses one extra position on the right, possibly $`N+1`$. These extended intervals are disjoint since successive runs are separated by at least one discarded position. The total cost in this reciprocal sum is at most $`c^{-1}\log N+O_{L,M,c,I}(1)`$.

For every $`r\le cN/M`$ coprime to $`P`$, all of $`rS`$ occurs by position $`N`$ because later entries exceed $`cN`$. Complete the runs in each such $`rS`$ to a partition by adding the missing entries as singletons. Entries before $`I`$ cost at most $`2(I-1)`$ in total. Each remaining missing entry has $`a_i>Lci`$, so their total added cost is at most $`\sum_{i=I}^N 2/(Lci)`$.

Dividing the entries of a completed partition by $`r`$ multiplies its cost by $`r`$ and gives a partition of $`S`$. Thus each completed partition costs at least $`F/r`$. Summation gives

```math
\delta F\log N+O_{L,M,c}(1)
=\sum_{\substack{r\le cN/M\\ \gcd(r,P)=1}}\frac{F}{r}
\le\frac{1+2/L}{c}\log N+O_{L,M,c,I}(1).
```

The equality follows by partial summation of the residue count in B.1. Let $`N\to\infty`$ after division by $`\log N`$. Applying the result to every positive $`c\lt L(a)`$ and every permutation proves the upper estimate of B.1.

### B.4. One permutation attains the supremum

For $`j=2,3,\ldots`$, take $`L=j`$ and the first $`M_j`$ with $`\tau\le1/j`$. Let $`\mathcal T_j`$ be the partition from B.2 before any joins. Write $`C_j`$ for the limit of its $`H(u)/u`$. By B.1 we have $`C_j\le2`$ and $`C_j\to1/\gamma`$. We shall combine the partitions first and insert connectors only at the end.

Let $`R_j(n)`$ be what remains of $`n`$ after removing all powers of primes at most $`j`$. We have $`R_{j+1}(n)\mid R_j(n)`$. In each of $`\mathcal T_j,\mathcal T_{j+1}`$, every block has a common value of $`R_{j+1}`$ and its label is at least that value.

**Cost in one residue class.** Fix $`h=j`$ or $`j+1`$ and a prime $`q>j+1`$. Restrict $`\mathcal T_h`$ to blocks with $`R_{j+1}\equiv a\pmod q`$. The limit of their cost through $`u`$ divided by $`u`$ is $`C_h/q`$, even in residue zero. The limit is unchanged if we also require $`R_{j+1}\ge T`$ for any fixed $`T`$.

Indeed, for each possible value $`r=R_{j+1}`$, the blocks and labels are $`r`$ times a fixed list on the $`(j+1)`$-smooth integers. To see this, write $`n=rs`$ with $`s`$ smooth at $`j+1`$. Its smooth part at $`h`$ depends only on $`s`$, and $`R_h(n)=rR_h(s)`$. This also describes the singleton part. For a block $`b`$ in the unscaled list with label $`t_b`$, each entry is at most $`M_h t_b`$. Hence

```math
\sum_b\frac{|b|+1}{t_b}
\le 2M_h\sum_{s\ \text{smooth at }j+1}\frac1s\lt\infty.
```

For each $`b`$ we count the allowed $`r\le u/t_b`$ coprime to all primes through $`j+1`$. The Chinese remainder theorem gives equal limiting density in every class modulo $`q`$, and deleting $`r\lt T`$ has no effect on this density. After dividing by $`u`$ the contribution for $`b`$ is bounded by $`(|b|+1)/t_b`$. The convergent series justifies summing the limits and proves the assertion.

**Changing the partition.** Start with $`\mathcal T_2`$. At the start of stage $`j`$ the current partition agrees with $`\mathcal T_j`$ on all integers with $`R_j`$ above all earlier thresholds. This set is a union of whole blocks. At the first stage it is all of $`\mathbb N`$.

Choose a prime $`q=q_j>j+1`$. Process the $`q`$ residue classes in turn. For each class $`a`$ choose a new integer threshold $`T`$ greater than every previous threshold. Replace the blocks on the set

```math
\{n:R_{j+1}(n)\equiv a\pmod q,\ R_{j+1}(n)\ge T\}
```

by those of $`\mathcal T_{j+1}`$ there. Since $`R_j\ge R_{j+1}\ge T`$ on this set and earlier changes at this stage used other residues, the outgoing blocks there are exactly those of $`\mathcal T_j`$. Both partitions use whole blocks on this set. Every inserted or removed label is at least $`T`$. At the end of the stage the stated agreement holds for $`j+1`$.

By the residue count, after $`m`$ changes at this stage the limit of $`H(u)/u`$ for the current partition is

```math
(1-m/q)C_j+(m/q)C_{j+1}.
```

This holds initially and each replacement adds $`(C_{j+1}-C_j)/q`$ to the limit. To control positions between changes, choose each new $`T`$ so large that for **every** $`u\ge T`$ the two estimates below hold before the replacement.

* The current $`H(u)/u`$ is at most $`\max(C_j,C_{j+1})+1/q`$.
* The cost through $`u`$ of the entire incoming residue class in $`\mathcal T_{j+1}`$, divided by $`u`$, is at most $`3/q`$.

The second limit is $`C_{j+1}/q\le2/q`$. Taking the whole residue class here avoids dependence on the new threshold. Removing old blocks only reduces cost. Therefore, from this threshold up to but excluding the next one, the ratio in the final partition is at most

```math
\max(C_j,C_{j+1})+4/q_j.
```

Indeed later changes leave all labels below their thresholds alone, even at a change of stage.

Every integer $`n`$ belongs to a permanent finite block once the thresholds exceed $`n`$. Every bounded set of labels also stabilizes with finite cost. Thus we obtain a partition of all positive integers. Since $`q_j>j+1`$ and $`C_j\to1/\gamma`$, its $`\limsup H(u)/u`$ is at most $`1/\gamma`$. Applying B.2 now gives a single permutation with $`L(a)\ge\gamma`$. Equality follows from the definition of the supremum.
