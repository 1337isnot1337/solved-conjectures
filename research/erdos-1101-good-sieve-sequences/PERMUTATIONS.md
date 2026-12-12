# Early covers from permutations of the Chinese remainder assignments

[The open problem](README.md) · [Proof checks and prior work](permutation-review.md) · [Finite tests](check_permutations.py) · [Issue 1149](https://github.com/1337isnot1337/solved-conjectures/issues/1149)

## 1. Which sequences does this exclude?

Use [Erdős's definition](https://www.erdosproblems.com/1101). A strictly increasing sequence $`u_1,u_2,\ldots`$ of pairwise coprime integers greater than one has $`\sum_i 1/u_i\lt\infty`$. Let $`a_1\lt a_2\lt\cdots`$ list the positive integers divisible by none of them, and put

```math
 D=\prod_i(1-1/u_i),\qquad
 t_x=\max\{t:\prod_{i\le t}u_i\le x\},\qquad
 G(x)=\max_{a_i\lt x}(a_{i+1}-a_i).
```

The survivors have density $D>0$, by counting for a fixed prefix and bounding the discarded tail in $`[1,x]`$ by $`x\sum_{i>k}1/u_i`$. The sequence is good if $`\limsup_{x\to\infty} DG(x)/t_x\le1`$.

**Theorem 1.** Fix any finite real $`C>7/4`$. In each sufficiently large block $`m=2^j`$ choose a uniform subset of $m$ distinct primes from $`[m^C,(2m)^C)`$. List the chosen primes in increasing order. Almost surely

```math
 u_i\asymp_C i^C,\qquad
 \limsup_{x\to\infty}\frac{D G(x)}{t_x}\ge 1+\eta_C
 \tag{1}
```

for some $`\eta_C>0`$. Independence between blocks is unnecessary. The conclusion even holds uniformly after discarding a sufficiently small fixed proportion of primes in each block.

This settles the behavior of the [earlier random construction](PROOF.md) at **every bounded limiting exponent allowed there**, including its polynomial specialization. See Section 7 for the exact dyadic convention and the dichotomy. Question 1 about the existence of **any** good polynomially bounded sequence remains open. The argument permits an exceptional class of deterministic choices.

The mechanism is a power saving over the elementary Chinese remainder theorem (CRT). To cover many consecutive positions we use one prime per position that survives a fixed initial sieve. The matching can be permuted. We prove that its CRT representatives are well distributed on intervals exponentially small in $`m\log m`$ as a fraction of the covering modulus.

## 2. A finite statement

Let $m$ tend to infinity through multiples of four and $`Y=m^{C+o(1)}`$. Let $`\mathcal P`$ be a set of $`m^{C+o(1)}`$ primes in $`[Y,AY]`$ for a fixed $A>1$. Choose a uniform ordered list of $m$ **distinct** primes $`p_1,\ldots,p_m`$ from this pool. Write $`P=\prod_i p_i`$. For an invertible residue $v$ modulo $p$, write $`[v^{-1}]_p`$ for its inverse in the field. We view a residue divided by $p$ as an element of $`\mathbb R/\mathbb Z`$.

**Theorem 2.** There are constants $`\kappa,\xi>0`$ depending only on $C$ with the following property outside an event of probability at most $`m^{-\xi m}`$ for all sufficiently large $m$. Keep any index set $I$ of size $`l\ge(1-\kappa)m`$. Write $`P_I=\prod_{i\in I}p_i`$. Take any positive integer $`F\le m^{\kappa m}`$ coprime to $`P_I`$, and any $l$ distinct integer offsets in $`[1,Hm]`$, where $H$ is any fixed constant. There is a permutation $`(b_i)_{i\in I}`$ of those offsets and an integer $z$ such that

```math
 0\lt z\le P_I m^{-\kappa m},\qquad
 Fz+b_i\equiv0\bmod p_i \quad(i\in I).
 \tag{2}
```

The constants are independent of $H$, with the cutoff for sufficiently large $m$ allowed to depend on it. In fact the normalized representatives $`z/P_I`$ meet **every** open interval of length $`m^{-\kappa m}`$ on the circle. The saving is relative to $`P_I`$, even after deletion.

## 3. Two estimates for characters

Use multiplicative characters of a finite unit group, with the principal character included unless excluded explicitly. Extend them by zero off the units. For a function on the group use the normalized Fourier coefficient

```math
 \widehat g(\chi)=\mathbb E_{v\ \mathrm{unit}}g(v)\overline{\chi(v)}.
```

**Intervals.** Suppose $`p\in\mathcal P`$. For a cyclic interval $J$ of at most $`p/m+2`$ residues, restricted to nonzero residues, we have

```math
 \left(\sum_{\chi\bmod p}|\widehat{1_J}(\chi)|^4\right)^{1/4}
 \le m^{-\tau+o(1)},\qquad
 \tau=\min\{1,(C+2)/4\}.
 \tag{3}
```

Indeed for an interval of $L$ sites with $`2L^2\lt p`$ write $`r(\lambda)`$ for the number of points $`(u,v)\in J^2`$ with $`u=\lambda v`$ modulo $p$. Choose consecutive integer representatives for the interval, ignoring zero modulo $p$. All differences of points counted by one $`r(\lambda)`$ lie on the same line over the field. Any two such differences have integer determinant of magnitude at most $`2L^2`$, so they are collinear over the integers as well. If $`r(\lambda)\ge2`$, a primitive integer direction with maximum coordinate size $d$ determines $`\lambda`$, and $`r(\lambda)\le 1+L/d`$. At most $`O(d)`$ directions have size $d$. Including singleton lines gives

```math
 \sum_\lambda r(\lambda)^2\ll L^2\log(2L).
```

By character orthogonality the fourth power in (3) is this energy divided by $`(p-1)^3`$. For a longer interval split into pieces of at most $`\lfloor\sqrt p/2\rfloor`$ sites and use the triangle inequality in the fourth norm. This yields (3) in both ranges, including $`C=2`$. Multiplicative scaling or inversion of $J$ does not change the norm. For the union of at most $`m^\epsilon`$ disjoint intervals as above, followed by a common inversion and scaling, the norm is at most $`m^{-\tau+\epsilon+o(1)}`$.

**Large sieve.** For complex coefficients $`a_1,\ldots,a_N`$ we need only

```math
 \sum_{\substack{2\le q\le Q\\q\ \mathrm{squarefree}}}
 \sum_{\chi\bmod q}^{*}
 \left|\sum_{n\le N}a_n\chi(n)\right|^2
 \ll (N+Q^2)\sum_{n\le N}|a_n|^2 ,
 \tag{4}
```

where the star requires a nonprincipal component at **each** prime divisor. Here is a proof. Put $`e(t)=\exp(2\pi i t)`$ and $`T(x)=\sum a_n e(nx)`$. The reduced fractions $`b/q`$ modulo one in (4) have mutual distance at least $`1/Q^2`$. On a centered interval of that length the value of $`|T|^2`$ at the center is at most its average plus the integral of $`2|T T'|`$ over the interval. Summing the disjoint intervals and applying Parseval and Cauchy–Schwarz bounds the sum of the sampled squares by $`(Q^2+4\pi N)\sum |a_n|^2`$.

For a starred character,

```math
 \sum_{b\bmod q}\overline{\chi(b)}e(nb/q)
   =\chi(n)\sum_{b\bmod q}\overline{\chi(b)}e(b/q).
```

This follows by substitution for a unit $n$, and by summing the nonprincipal component at a prime dividing $n,q$ otherwise. The squared modulus of the last Gauss sum is $q$ by additive orthogonality on summing over $n$ modulo $q$. Thus the contribution for $q$ in (4) is at most $`\varphi(q)/q`$ times the sum of $`|T(b/q)|^2`$ over its reduced fractions, by multiplicative character orthogonality. This proves (4).

## 4. Most lists avoid phase concentration

Here and below all constants in exponents can be chosen independently of the pool, for fixed $C$. Fix

```math
 f=m/4,\qquad \Delta=\tau-\tfrac34(3-C)>0 .
```

For $`7/4\lt C\le2`$ the saving $`\Delta=C-7/4`$ comes from combining (3) with (4). Fix $`0<\epsilon<\min(1/8,\Delta/8)`$ and use the partition of the circle into $m$ half-open intervals of equal length.

**Phase lemma.** There are $`\gamma,\xi>0`$ depending only on $C$ such that, except on an event of probability at most $`m^{-\xi m}`$, the following holds. For **all** positive integers $`k,q\le m^{\gamma m}`$ and every union $U$ of at most $`m^\epsilon`$ partition intervals, fewer than $f$ indices $i$ with $`p_i\nmid kq`$ satisfy

```math
 \theta_i=\frac{k[(q P/p_i)^{-1}]_{p_i}}{p_i}\bmod 1\ \in U .
 \tag{5}
```

**Proof.** For now fix $k,q,U$ and the $f$ indices, taken by symmetry to be the first $f$. Sample the $m$ primes independently from the pool of size $L$. We bound the probability of (5) at all the prescribed indices together with distinctness. The probability of distinctness itself is at least $`\exp(-O(m^2/L))=m^{-o(m)}`$, since $`L/m\to\infty`$. Consequently we can pass to sampling without replacement at the end.

Expose the first $f$ primes and require that they be distinct and coprime to $kq$. Let $`W=\prod_{i\le f}p_i`$ and $`V=\prod_{i>f}p_i`$. For each $`i\le f`$ the test in (5) requires $V$ modulo $`p_i`$ to lie in a set $`E_i`$ of units. This set is the inversion and scaling by $`k[(q W/p_i)^{-1}]_{p_i}`$ of the nonzero residues whose normalized positions lie in $U$. Its relative size $`\mu_i`$ and the centered function $`g_i=1_{E_i}-\mu_i`$ on the units satisfy

```math
 \mu_i\le m^{-1+\epsilon+o(1)},\qquad
 \left(\sum_\chi |\widehat g_i(\chi)|^4\right)^{1/4}
 \le m^{-\tau+\epsilon+o(1)} .
 \tag{6}
```

The latter follows from (3) by removing the principal coefficient. Extend $`g_i`$ by zero at nonunits. Then $`\prod_{i\le f}(\mu_i+g_i(V))`$ is nonnegative even when $V$ meets the exposed primes and it equals one on the desired event. Expand this product.

Fix a subset $J$ of $d$ indices using the $g_i$ terms. At $`d\le(1-\lambda)f`$, with a fixed small $`\lambda>0`$ chosen below, the contribution is bounded absolutely by $`m^{(-1+\epsilon+o(1))(f-d)}`$ using $`|g_i|\le1`$. For the other subsets write $`R=\prod_{i\in J}p_i`$. The product of centered functions has a Fourier expansion only on starred characters modulo $R$. The coefficients factor across the primes. Conditional on the exposed primes, each character has expectation on $V$ equal to $`A(\chi)^{3f}`$, where

```math
 A(\chi)=L^{-1}\sum_{p\in\mathcal P}\chi(p).
```

Apply Hölder with exponents $4$ and $4/3$ over characters, then average over the exposed primes. Drop the factors $`\mu_i\le1`$ outside $J$. By (6) and concavity of the power $3/4$, the absolute contribution is at most

```math
 m^{(-\tau+\epsilon+o(1))d}
 \left(\mathbb E_{\mathrm{exposed}}
  1_{\mathrm{valid}}\sum_{\chi\bmod R}^{*}|A(\chi)|^{4f}\right)^{3/4}.
 \tag{7}
```

The indicator restricts to the valid first $f$ primes. On this event every possible value of $R$ has probability at most $`d!/L^d`$ in the unconditioned sample. Take $`a_n`$ to be the probability that a product of $2f$ independent draws from the pool equals $n$. Unique factorization gives $`\sum a_n^2\le (2f)!/L^{2f}`$. Since $`A(\chi)^{2f}=\sum a_n\chi(n)`$, (4) bounds the quantity inside parentheses in (7) by

```math
 \ll\frac{d!}{L^d}
  \big((AY)^{2f}+(AY)^{2d}\big)\frac{(2f)!}{L^{2f}}
 \le m^{2f-(C-1)d+o(m)} .
 \tag{8}
```

Hence the exponent in (7), apart from $`o(m)`$, is at most

```math
 \tfrac32 f-\big(\tau-\epsilon+\tfrac34(C-1)\big)d .
```

At $d=f$ this is $`-(\Delta-\epsilon)f`$. Fix $`0\lt\lambda\lt1`$ sufficiently small that for $`(1-\lambda)f\lt d\le f`$ the exponent is at most $`-\Delta f/2`$. Together with the estimate for smaller $d$ this gives a power saving in $`m^m`$ for each subset. The $`2^f`$ terms cost only $`m^{o(m)}`$.

Finally one may choose the $f$ positions in at most $`2^m`$ ways. The number of unions is at most $`(1+m)^{1+\lfloor m^\epsilon\rfloor}=m^{o(m)}`$. Divide by the probability of distinctness and take the union bound over all $k,q$ by choosing $`\gamma`$ sufficiently small. This proves the phase lemma.

## 5. The permutation average

Fix a list satisfying the phase lemma. Choose $`\kappa>0`$ sufficiently small in terms of $`C,\gamma,\epsilon`$ as specified by the inequalities below. For $I,F$ as in Theorem 2 put $`P_0=P/P_I`$. Consider the uniform law on permutations of the $l$ offsets. The CRT representative in (2), normalized by $`P_I`$ and viewed modulo one, is

```math
 -\sum_{i\in I} b_i
   \frac{[(F P_I/p_i)^{-1}]_{p_i}}{p_i}\pmod1.
 \tag{9}
```

For each integer $`1\le h\le m^{3\kappa m}`$, the phases at frequency $h$ in (9), before multiplication by the offsets and the minus sign, are exactly (5) with $`k=h P_0`$, $`q=F`$. Indeed $`P=P_I P_0`$ and the factors of $`P_0`$ are coprime to the retained primes. Since $`P_0\le m^{(C+o(1))\kappa m}`$, it suffices to take $`(C+4)\kappa\lt\gamma`$. At most $`3\kappa m/(C+o(1))`$ retained primes divide $h$. Require $`\kappa\lt1/32`$, so more than $`3m/4`$ indices remain after excluding them and the deletions.

Call a bin heavy if it contains more than $`m^{1-\epsilon}`$ of these remaining phases. There are at most $`m^\epsilon`$ heavy bins. The phase lemma puts fewer than $f$ indices in their union. Select any $`r=\lfloor m/2\rfloor`$ remaining rows in nonheavy bins. Form the matrix $`M_{ij}=e(-\theta_i b_j)`$ on the selected rows and all offset columns, using here a fixed ordering of the offsets.

**Norm estimate.** Extend the matrix by using all integer columns from 1 through $`\lfloor Hm\rfloor`$. Extension cannot decrease its operator norm. The absolute row sums of the extended Gram matrix are $`O_H(m^{2-\epsilon}\log m)`$. In fact each entry with phases at circular distance $x$ is bounded by $`\min(Hm,1/x)`$, with the first bound used at zero. Group the other rows by circular bin distance. The same and adjacent bins cost $`O_H(m^{2-\epsilon})`$, and bins at distance $j\ge2$ cost $`O(m^{2-\epsilon}/(j-1))`$ for the two bins combined. Hence

```math
 \|M\|\ll_H m^{1-\epsilon/2}\sqrt{\log m}.
 \tag{10}
```

For any complex $r$ by $r$ matrix $B$, $`|\mathop{\mathrm{per}} B|\le\|B\|^r`$. Indeed the permanent is the matrix coefficient of $`B^{\otimes r}`$ at the unit vector formed by summing all permutations of the tensor of distinct coordinate vectors and dividing by $`\sqrt{r!}`$. Condition on all assignments outside the selected rows. The conditional average of the exponential at frequency $h$ is a unit scalar times the permanent of a square submatrix of $M$ divided by $r!$. Using $`r!\ge(r/e)^r`$ and (10), its absolute value is at most $`m^{-\epsilon m/6}`$ for large $m$. The same holds unconditionally, and also for negative frequencies by conjugacy.

Set $`w=m^{-\kappa m}`$ and take $`\kappa\lt\epsilon/12`$. A triangular test of height one centered in a given interval of length $w$, decreasing linearly to zero at its ends, has integral $w/2$. Its Fourier coefficients have absolute sum one by the convolution formula for two intervals of length $w/2$. The tail beyond frequency $`m^{3\kappa m}`$ has absolute sum $`O(1/(w m^{3\kappa m}))=O(w^2)`$ by the squared geometric integral bound. Consequently the expectation of the test at (9) is at least

```math
 w/2-m^{-\epsilon m/6}-O(w^2)>0.
```

Taking the interval from zero to $w$ gives (2). The same argument works for any translate and completes Theorem 2.

## 6. Converting an early covering into a normalized gap

Here is a deterministic application. Suppose a pairwise coprime increasing sequence with convergent reciprocal sum satisfies

```math
 \log(u_1\cdots u_t)=(C+o(1))t\log t .
 \tag{11}
```

Suppose it contains, for infinitely many $m$, at least $`(1-\kappa)m`$ primes from an $m$-element list as in Theorem 2 satisfying the phase lemma. Then

```math
 \limsup_{x\to\infty} D G(x)/t_x\ge C/(C-\kappa)>1 .
 \tag{12}
```

In particular the location of these primes within the sequence is immaterial. The hypothesis uses one fixed $C$ in both (11) and the size of the primes.

Fix a prefix of length $j$, write $`F=u_1\cdots u_j`$, and let $`D_j=\prod_{i\le j}(1-1/u_i)`$. For large $m$ the selected $l$ primes are outside this prefix and coprime to $F$. Use as offsets the first $l$ positive integers divisible by none of the prefix terms. The last one is

```math
 b_{\max}=l/D_j+O_F(1)
```

by periodicity. Thus the bound on the offsets in Theorem 2 holds for any fixed $`H>1/D_j`$ and all sufficiently large $m$. Apply (2). In the interval from $`Fz+1`$ through $`Fz+b_{\max}`$, the other positions are eliminated by the prefix. Set

```math
 x=2 F P_I m^{-\kappa m}.
```

Since $`1\le Fz<x`$, the gap starting at the last survivor at or before $Fz$ has length greater than $`b_{\max}`$. We have $`\log x=(Cl-\kappa m+o(m))\log m`$, which is comparable to $`m\log m`$. By (11) and the consecutive prefix products bracketing $x$,

```math
 t_x=l-(\kappa/C)m+o(m).
```

In particular $x$ tends to infinity. It follows that the limsup in (12) is at least $`(D/D_j)C/(C-\kappa)`$ since $`l\le m`$. Let $j$ tend to infinity. The fixed-prefix choice is made after the list property is known, so the proof needs no independence between this prefix and those lists.

**Proof of Theorem 1.** In the dyadic model the pool has $`m^{C+o(1)}`$ primes by the prime number theorem. The failure probabilities from the phase lemma are summable over the dyadic sizes. Almost surely every sufficiently large block has the list property by the first Borel–Cantelli lemma. The property is invariant under reordering. Any deletion of at most a proportion $`\kappa`$ per block leaves the index of a mark in the block comparable to $m$, by summing over the previous blocks. Thus $`u_i\asymp_C i^C`$, the reciprocal sum converges and (11) holds. Now (12) proves (1), on the same probability-one event for every allowed deletion.

## 7. Dichotomy for the earlier block law

In [the earlier construction](PROOF.md) the pool for block $j$ consists of the primes in $`[2^j,2^{j+1})`$. The number chosen brings the cumulative count to

```math
 T(j)=\left\lfloor 2^{j/\varphi(j)}\right\rfloor .
```

Keep its hypotheses on $`\varphi`$ and its uniform choices. If $`\varphi(j)\to\infty`$, the certificate exclusion and its application in [Sections 3–5](PROOF.md) give goodness almost surely. If $`\varphi`$ is bounded it has a limit $C\ge2$ by monotonicity. Then $`\log_2 T(j)=j/C+o(j)`$. Comparing an index in block $j$ with $`T(j-1)`$ and $`T(j)`$ gives $`u_i=i^{C+o(1)}`$ and hence (11).

For infinitely many $j$, the increment $`T(j)-T(j-1)`$ is at least $`T(j)/j^2`$. Otherwise the successive growth factors would be bounded by $`(1-j^{-2})^{-1}`$ eventually, keeping the product bounded. At those indices take the largest multiple $m$ of four not exceeding the increment, so $`2^j=m^{C+o(1)}`$. In a random ordering keep the first $m$ primes of the block. Their ordered list is uniform without replacement. Its failure probability is summable since these $m$ grow exponentially in $j$. Almost surely the full sequence contains such lists for all sufficiently large selected blocks. The conclusion concerns the original sequence alone, so auxiliary ordering randomness can be dropped. By (12) the sequence is almost surely **not good**.

Thus for this random law the superpolynomial condition on the limiting exponent is necessary as well as sufficient. This does not rule out exceptional deterministic sequences, including sequences of composite moduli, or determine the sharp gap constant at any fixed finite exponent.

## 8. A necessary condition for every polynomial candidate

The permanent bound also gives a deterministic restriction on **arbitrary pairwise coprime moduli**, without any primality, randomness or regular-growth assumption.

**Theorem 3.** Suppose $u$ is good and $`u_i\le i^B`$ eventually for a constant $`B\ge1`$. Write $`P_m=\prod_{i\le m}u_i`$. Fix $`0\lt\theta\lt1`$ and put $`\alpha=\theta^2/100`$. There exists a fixed prefix length $j$ such that for every sufficiently large $m$ and **every** choice $S$ of $m$ sequence terms containing that prefix and with product $`P_S\le P_m m^{\alpha m}`$, there is an integer $`1\le h\le m^{5\alpha m}`$ for which at least $`(1-\theta)m`$ of the phases

```math
 \frac{h[(P_S/v)^{-1}]_v}{v}\bmod 1,\qquad v\in S,
 \tag{13}
```

lie in the union of at most $`m^\theta`$ of the $m$ equal half-open bins of the circle. Here the brackets use inversion in the units modulo $v$.

**Proof.** Fix $j$ large enough that $`D/D_j>1-\alpha/(2B)`$. Suppose the conclusion fails along arbitrarily large $m$. With $S$ as in the failure, prescribe residue zero for the first $j$ moduli, and permute the negatives of the first $`m-j`$ positive prefix survivors as residues for the others. Their sizes are $`O_j(m)`$. Let $n$ be the least nonnegative CRT representative for an assignment. Its normalized frequency $h$ exponential is the product over the remaining moduli of the exponentials from (13) with the corresponding negative offsets as multipliers. This formula only requires the coprimality of the moduli to one another.

For each $h$ in the stated range, bins containing more than $`m^{1-\theta}`$ phases number at most $`m^\theta`$. By the failure there are more than $`\theta m`$ indices outside these bins, so even after dropping the prefix we can select $`r=\lfloor\theta m/2\rfloor`$ rows there. As in (10) the operator norm is $`O_j(m^{1-\theta/2}\sqrt{\log m})`$. Conditioning on the rest and dividing by $r!$ bounds the average exponential by $`m^{-\theta^2 m/6}`$ for all sufficiently large $m$.

Use the triangular test from Section 5 with width $`w=m^{-2\alpha m}`$ on the interval from zero to $w$. The Fourier tail beyond $`m^{5\alpha m}`$ costs $`O(m^{-3\alpha m})`$. Both this and the low-frequency error are $o(w)$. Some assignment therefore has

```math
 0\lt n\le P_S m^{-2\alpha m}\le P_m m^{-\alpha m}.
```

Take $`x=2P_m m^{-\alpha m}`$, which tends to infinity since $`P_m\ge m!`$. Then $`P_m/P_{t_x}\ge m^{\alpha m}/2`$. Each omitted factor is at most $`m^B`$, so $`t_x\le(1-\alpha/B+o(1))m`$. On the other hand the prefix and the assigned moduli give $`G(x)\ge(m-j)/D_j+O_j(1)`$ just as in Section 6. This contradicts goodness by the choice of $j$.

In particular (13) is required on every sufficiently large initial segment itself, with an effectively small exponent relative to the permitted loss of phases. The frequency can depend on the segment. The argument does not show that simultaneous concentration of this kind is impossible.

[Sources, scope and finite checks](permutation-review.md) · [Test program](check_permutations.py). Cinna Davis with OpenAI Codex, 12 December 2026. Written result with author checks only, without independent mathematical review, external refereeing or Lean verification.
