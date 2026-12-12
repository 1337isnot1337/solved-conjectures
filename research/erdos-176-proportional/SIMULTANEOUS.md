# Fixed minority fractions at all large lengths in one coloring

**Theorem.** There are absolute constants $`c,\delta_0>0`$ with the following property. For every $`0\lt\delta\lt\delta_0`$ there is one red-blue coloring of $`\mathbb Z`$ such that for every

```math
 a\in\mathbb Z,\qquad m\ge \delta^{-100},\qquad
 1\le d\le \exp\big(c\,m\log(1/\delta)\big),
 \tag{1}
```

the progression $`a,a+d,\ldots,a+(m-1)d`$ has at least $`\delta m`$ terms of **each** color. The length and step are integers. The coloring may depend on $`\delta`$. The numerical power 100 is for convenience.

This gives a simultaneous lower bound for [the interior question in Erdős 176](README.md). For example it implies $`N(m,(1-3\delta)m)>\lfloor\delta^{-cm}\rfloor`$ in the stated range. The [finite-interval theorem](PROOF.md) gives a better leading constant as the minority fraction tends to zero. Here the same coloring works at every starting point and all indicated lengths and steps. At fixed $`\delta`$ the step range is still only exponential in $`m`$. The fixed-interior problem remains open.

## Why constant probabilities need a change

We use the [Cohen construction, Sections 1–7](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/PROOF.md), which in turn builds on [OpenAI, Sections 2–6](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026). That construction gives a vanishing minority fraction at shorter lengths. To get a fixed fraction, we assign the same small probability $`p`$ to a change at every level.

A direct sum of the costs of these changes would charge a positive proportion of a word at each of unboundedly many levels. We do two things to prevent this.

- For levels far below the length of a block we use the periods of the keys. The intervening levels now number only $`O(\log(1/p))`$.
- We extend the short-return argument up to a small fixed fraction of the length, depending on $`p`$. This also bounds the number of larger levels that can affect a block in the long-return case.

We give the parameter changes and counts below. The geometric facts about boxes are recalled with their hypotheses so the proof does not require a uniformity assumption on the earlier asymptotic statement.

## 1. Grids

Set $`p=20000\delta`$ and $`L=\log(1/p)`$. All unmarked logarithms are natural. Choose small absolute constants in the order

```math
 0\lt\theta\ll 1,\qquad 0\lt\eta\ll 1,\qquad
 0\lt\alpha\ll \min(\theta,\eta),\qquad 0\lt b\ll\alpha .
```

Here each choice can depend on earlier constants. We specify the inequalities in the proof, always taking $`p`$ sufficiently small afterwards. We use $`c=b/4`$.

Take dyadic integers $`K_j=2^j`$, $`j_0\le j\le J`$, starting with the least one at least $`p^{-100}`$ and ending at an arbitrary later level. Put

```math
 A_{j_0}=1,\qquad
 A_j=2^{\lceil bLK_j/\log 2\rceil}\quad(j>j_0),\qquad
 B_{j_0}=1,\qquad B_j=A_{j-1}\quad(j>j_0).
```

Define $`A_j`$ above the last level when needed. At level $`j`$ write $`K,A,B`$ for its parameters. Use

```math
 D=\lceil p^{-3}\rceil,\quad
 q=2^{\lceil 3 bLK/(D\log 2)\rceil},\quad
 P=Aq^D,\qquad U=K^{12}.
```

Uniformly over the levels,

```math
 K A_{j+1}\lt P/2,\quad
 \log P\le 5 b LK,\quad \log q\le 4 b L K/D .
 \tag{2}
```

Indeed $`q^D\ge e^{3bLK}`$ and all rounding costs are $`O(D)`$ in the logarithm. The number $`q`$ exceeds every fixed power of $`K`$ for small enough $`p`$. After the first level $`A/B\ge \tfrac12 e^{bLK/2}`$, so $`B/A`$ is smaller than $`q^{-10}`$. At the first level there is no rounding of the input.

For $`n\in\mathbb Z`$ write $`n'=B\lfloor n/B\rfloor`$. In each of the following $`D`$ coordinates take the representative in $`[-1/2,1/2)`$:

```math
 y_r(n)=n'/(Aq^r)\pmod1,\qquad 1\le r\le D .
```

Partition each coordinate into $`U`$ equal intervals. The **box** is the list of their indices. The **key** is

```math
 F_j(n)=\left(\mathrm{box}(y(n)),\ \lfloor q^2 |y(n)|^2\rfloor\right),
```

with Euclidean length. The key has period $`P`$, since $`B`$ divides $`P`$.

Put $`M=\mathop{\mathrm{lcm}}(1,\ldots,\lfloor p^5 K\rfloor)`$ and $`S=\mathop{\mathrm{lcm}}(1,\ldots,\lfloor\eta K\rfloor)`$. We use $`\log M=O(p^5K)`$ and $`\log S=O(\eta K)`$ from the elementary binomial coefficient bound on these least common multiples. The level label records the following.

1. For each $`r`$, the half of the centered interval containing $`y_r`$ and a refined index by distance from the adjacent cut at $`-1/2`$ or $`1/2`$. Separate zero distance and the midpoint, and divide each dyadic range of positive distances into $`U`$ equal pieces. Only distances at least $`B/(Aq^r)`$ can occur when positive. There are $`K^{O(1)}`$ indices, and two distances in a common cell differ by at most the smaller divided by $`U`$.
2. For each $`r`$, the index of $`n'/(MAq^r)`$ modulo one among $`MU`$ equal intervals.
3. The index of $`n'/(SP)`$ modulo one among $`SU`$ equal intervals.

All partitions use fixed boundary conventions. Write $`W`$ for the tuple of all level labels. The coloring will be

```math
 X(n)=\xi(W(n))+\sum_{j=j_0}^J b_j(F_j(n))\pmod2 ,
 \tag{3}
```

where the functions on keys will be fixed first and the outer bits $`\xi`$ last.

## 2. Words and the geometry of a single level

Fix a target level $`i`$, put $`k=K_i`$ and consider

```math
 n_t=a+td,\qquad 0\le t\lt k,\qquad A_i\le d\lt A_{i+1}.
 \tag{4}
```

We require the inputs $`n'`$ to be constant along the word at each level $`j\ge i+3`$ present. This is enough. An interval of $`2k`$ terms spans less than $`A_{i+2}=B_{i+3}`$ in the integers, by the definitions. All later grid sizes are multiples of that one. Thus there is a contiguous subword of length $`k`$ as required. Call the levels up to $`i+2`$ active, truncating at $`J`$. They have $`K\le4k`$. The rest of (3) adds constant entries to $`W`$ and one constant bit to the sum.

Here are the box estimates from [Section 2 of the Cohen proof](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/PROOF.md#2-runs-within-a-box), in the form we need. At one level on any progression with at most $`K^4`$ terms:

- On the visits to any particular box, each key occurs in at most 20 runs in that visit order.
- At the target level in (4) each key occurs at most 20 times.
- If $`\|d/P\|_{\mathbb R/\mathbb Z}\le 2/U`$, the word of bits from this level has at most $`40T`$ adjacent changes, where $`T`$ counts the distinct keys assigned one on this progression.

To verify the estimates here, put $`\Delta_r=B/(Aq^r)`$, $`\delta_t=\{n_t/B\}`$ and $`w_t=y(n_t)+\delta_t\Delta`$. At the first level $`\delta_t=0`$. Within one box the vectors $`w_t`$ lie on an affine path in the index. Indeed for any three visits $`s,t,u`$, the vector

```math
 (t-s)(w_u-w_s)-(u-s)(w_t-w_s)
```

is integral and its sup norm is at most $`2K^4(1/U+\Delta_1)\lt1`$. Also $`q^2\big||w_t|^2-|y(n_t)|^2\big|\lt1`$ by (2) and $`B/A\lt q^{-10}`$ after the first level, and directly at the first.

If no two of these vectors are closer than $`1/(3q)`$ in sup norm, the squared lengths of the $`qw_t`$ in one key lie in a band of length three. Its intersection with a line has length at most $`\sqrt3`$ on either side of the closest point to zero. The multiplicity is at most 20. A close pair $`s,t`$ forces

```math
 \|(t-s)d/P\|_{\mathbb R/\mathbb Z}\lt 1/(3q^D).
 \tag{5}
```

In fact successive coordinates of the difference satisfy $`q(w_{t,r+1}-w_{s,r+1})=w_{t,r}-w_{s,r}`$ since the discrepancy is an integer of modulus less than one. The difference is parallel to $`\Delta`$. All visits then have $`w_u=w_s+z_u\Delta`$ with $`z_u`$ affine in $`u`$. The last coordinate gives $`z_u\equiv(n_u-n_s)/B\pmod{P/B}`$, so $`y(n_u)=y(n_s)+\lfloor\delta_s+z_u\rfloor\Delta`$. This is monotone on a line and has at most two runs for a key. At the target level (5) is impossible since $`A_i\le |t-s|d\lt P/2`$.

For the change estimate only the case of a close pair in some box needs more work. Represent $`d`$ modulo $`P`$ by $`d_*`$ with $`|d_*|\le 2P/U`$. Since the word has at most $`K^4`$ terms, (5) yields $`|d_*|\lt A/3`$. By periodicity use this step instead. The rounded inputs move monotonically by at most $`K^4 A/3+B`$ in total. Before reduction each coordinate moves less than $`1/U`$, so each box occurs on one interval. The bound on runs now gives the asserted change bound.

## 3. Counts and the extended short-return range

Write $`h`$ for the minimum gap between equal full labels on (4), taking $`h=k`$ if all labels differ. Define

```math
 E_k=D\log^2(2k).
```

In particular $`E_k=o(p^{10}k)`$ as $`p\to0`$, uniformly in $`k\ge p^{-100}`$. We use three counts.

**Label words.** If $`h\lt k`$, the log count of full label words through any specified tuple, and also of equality patterns without that specification, is $`O(E_k)`$. For $`h=k`$ the log count through any specified tuple is at most

```math
 C_1(\eta+p^2)k+O(E_k).
 \tag{6}
```

The constants are absolute. To see this, at each active level specify the floor word $`f_t=\lfloor\{a/B\}+t\{d/B\}\rfloor`$, with $`k^{O(1)}`$ possibilities. Every scalar path needed for the labels has the form $`u+t v+\gamma f_t`$ modulo one with $`0\le u,v\lt1`$ and fixed $`0\le\gamma\le1`$. This follows by expanding $`\lfloor n_t/B\rfloor`$. For an alphabet of $`N`$ intervals or points there are at most $`(kN)^{O(1)}`$ words by comparing to all lifted boundaries. In these counts we use the elementary bound of $`(s+1)^{O(1)}`$ sign patterns for $`s`$ affine comparisons in bounded dimension, including ties. See the [comparison argument](PROOF.md#number-of-words).

If there is a repeated full label then for each uniform partition of size $`N`$ we need only $`k^{O(1)}`$ relative words, modulo translation of all bin indices together. Indeed a repeated pair $`t,t+h`$ gives $`|h v+\gamma(f_{t+h}-f_t)-l|\lt1/N`$ for one of $`O(k)`$ integers $`l`$. On this interval of possible $`v`$, the expression $`\{Nu\}+Njv+N\gamma f_j`$ varies over length at most $`1+2k/h`$ at each index $`j`$. The floors modulo $`N`$ give the relative word by the same affine comparison bound. One specified absolute bin recovers the whole word. Equality of labels only needs relative words and refined indices. The inactive tail is constant, and one specified tuple fixes it. With no repeat the extra cost is at most a constant times

```math
 \sum_{\text{active}} (D\log M+\log S)=O((p^2+\eta)k).
```

These bounds use at most $`O(\log k)`$ active levels and $`\sum K\le8k`$ on them.

**Box words.** At any level with $`p^4 h\le K\le4k`$ on a block of length $`h`$ with $`h>p^{10} k`$, the box word alone costs $`O(D\log k)`$ in logarithmic count. This uses the same lifted comparisons with $`U`$ intervals.

**Short-return keys.** If $`h\le p^{10}k`$, the log count of the simultaneous words of all active **keys** is

```math
 O\big(E_k+(p^4+p^3)Lk\big)=o(pk)
 \quad(p\to0).
 \tag{7}
```

For $`K\lt p^4 k`$ use the two residues of $`a,d`$ modulo $`P`$. These cost at most $`20bLp^4 k`$ altogether by (2) and dyadic summation.

At every other level $`h\le p^5 K`$, so $`h`$ divides $`M`$. We detail the short-return calculation from [Section 4 of the Cohen proof](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/PROOF.md#4-short-gaps-and-norm-words). At an equal pair with gap $`h`$, the uniform indices give

```math
 \left|h d/(A q^r)-l M\right|\le 1/U+\Delta_r
```

for some integer $`l`$ in each coordinate. Thus $`d/(Aq^r)`$ has a representative $`v_r`$ with $`|v_r|\le2/U`$. Before centering we may use the lifts

```math
 a/(Aq^r)+t v_r-\delta_t\Delta_r.
```

Here $`k\le p^{-4}K\le K^2`$. If a lift uses different centering integers, it straddles a cut and all representatives are within $`k|v_r|+\Delta_r`$ of that cut modulo one. The equal pair is on the same half. Hence by the refined labels

```math
 h|v_r|\le \Delta_r+(k|v_r|+\Delta_r)/U,\qquad |v_r|\le2\Delta_r .
```

In this case the whole representative word has $`k^{O(1)}`$ possibilities. Subtract the crossed half-integer and divide the lifts by $`\Delta_r`$. This gives integers since $`1/\Delta_r`$ is even. Restoring $`\delta_t`$ gives an affine expression with initial value of modulus at most $`2k+2`$ and slope at most two in modulus. Its floors recover the integers, including at the cut. Use affine comparisons again.

Fix those crossing words and the floor word $`f`$. All other coordinates after centering are affine combinations of $`1,t,f_t`$. Thus the scaled squared norms are a known word plus a linear combination of

```math
 1,\ t,\ f_t,\ t^2,\ t f_t,\ f_t^2.
```

Comparing to the integer boundaries between zero and $`Dq^2`$ in these six coefficients costs $`O(\log k+\log q)`$ in logarithmic count. Box words at these levels cost $`O(D\log k)`$ per level by the scalar comparison argument. Summing and using (2) proves (7).

## 4. Fix the bits on keys

Draw all $`b_j(F)`$ independently, equal to one with probability $`p`$. We impose two properties.

**A bound on distinct keys assigned one.** At every level, on any progression of length $`1\le m\le K^4`$, require their number to be at most

```math
 T_K(m)=\alpha K+\sqrt p\,m .
 \tag{8}
```

For a fixed word this number is binomial with at most $`m`$ trials. Its probability of exceeding the threshold is at most $`(e\sqrt p)^{T_K(m)}\le\exp(-L\alpha K/3)`$ by the binomial tail bound. There are at most $`K^4P^2`$ words per level by periodicity. Take $`b\lt \alpha/100`$ in (2). The sum of the resulting failure bounds tends to zero with $`p`$, uniformly in $`J`$.

**Short returns with few labels.** For every word (4) with $`h\le p^{10}k`$ and at most $`pk/1000`$ distinct full labels, require at least $`pk/40`$ terms of each color for **every** assignment to the outer labels. Condition on the bits outside the target level. There are at most

```math
 \exp\big(o(pk)+(pk/1000)\log2\big)
```

tests for this length by (7), the equality-pattern count and the assignments to those labels. The constant tail bit can be absorbed in the assignment. In each test take one occurrence of every distinct target key. There are at least $`k/20`$ by Section 2. On these positions the indicators of either chosen color are independent with probabilities at least $`p`$. A multiplicative Chernoff bound gives failure probability at most $`2\exp(-pk/160)`$ for the two colors combined. This bound on the union is uniform in the conditioning. Sum over target levels after removing the conditioning.

The two properties hold together with positive probability. We used the original product distribution for each, without conditioning on success of (8). Fix the key bits now.

## 5. Many usable blocks for a long return

Suppose $`h>p^{10}k`$. Take $`\lfloor k/h\rfloor`$ disjoint consecutive blocks of length $`h`$ from the beginning of the word. They cover at least $`k/2`$ positions. Every block has distinct full labels.

We show that on blocks covering at least $`k/4`$ positions, the bit word added to the outer coloring in (3) lies in a family of at most $`\exp(h/200)`$ words fixed for $`k,h`$. It is essential to obtain many positions here, since one good block alone might have length only slightly above $`p^{10}k`$.

**Levels with $`K\le h/\eta`$.** Use periods for $`K\lt p^4 h`$ at total log cost at most $`20b Lp^4 h`$. On the remaining levels specify the box word in the block using Section 3. These costs sum to $`O(E_k)=o(h)`$. At each such level list positions grouped by box in a fixed order, keeping the order within each box. By Section 2 and (8) this list of bits has at most $`20T_K(h)`$ runs of ones, since $`h\le K^4`$. The box word restores the original order.

A binary word with at most $`r`$ runs of ones uses at most $`2r`$ endpoints among $`h+1`$ gaps. Thus for $`T_K(h)/h`$ sufficiently small, the logarithmic cost of the list is at most

```math
 C T_K(h)\log(eh/T_K(h)).
```

Sum over $`p^4 h\le K\le h/\eta`$ and divide by $`h`$. The result is at most

```math
 C'\left(\frac{\alpha}{\eta}\log\frac{e\eta}{\alpha}
      +\sqrt p\,(1+L)^2\right).
 \tag{9}
```

Indeed $`z\log(e/z)`$ is subadditive on the positive arguments here. Sum the contribution from $`\alpha K/h`$ by the geometric series and its first moment. The $`\sqrt p`$ term occurs only $`O(1+L)`$ times for fixed $`\eta`$ and sufficiently small $`p`$.

**Levels with $`K>h/\eta`$.** We take $`\eta\lt1/8`$, so there are no such active levels if $`h=k`$. Otherwise the equal pair of full labels with gap $`h`$ has matching last uniform indices at each of these levels. As $`h`$ divides $`S`$, this gives $`\|d/P\|_{\mathbb R/\mathbb Z}\le 2/U`$ by the same calculation as for $`M`$ in Section 3, using $`B/P\le1/U`$. Also $`k\le K^4`$, since $`K>p^{10}k`$ and $`k\ge p^{-100}`$.

Apply the change bound in Section 2 to the **whole** word at these levels. The number of changes in their sum modulo two is at most

```math
 40\sum_{K>h/\eta} T_K(k)
 \le 40\left(8\alpha+C''\sqrt p\,(1+L)\right)k,
 \tag{10}
```

using $`h>p^{10}k`$. The sums are over active levels. For $`\alpha`$ and then $`p`$ small enough, this is less than $`\theta k/4`$. Thus blocks with more than $`\theta h`$ internal changes cover less than $`k/4`$ positions. For every remaining block the initial bit and at most $`\theta h`$ change positions specify the sum from these levels, including the constant tail. This costs at most $`C\theta\log(e/\theta)h+O(1)`$ in the logarithm.

Choose $`\theta`$ so this last cost is at most $`h/1000`$ for large $`h`$. Choose $`\eta\lt1/8`$ so that $`C_1\eta\lt1/1000`$ in (6). Next take $`\alpha`$ sufficiently small that (9) is below $`1/1000`$ and (10) below $`\theta k/4`$ for small enough $`p`$. Taking $`b\lt\alpha/100`$ and finally shrinking $`p`$ handles the period and box counts. This gives the asserted family and coverage.

## 6. The outer coloring

Choose the bits $`\xi`$ independently and fairly. Each test below uses $`r`$ distinct tuples with a prescribed added bit on each. The bad event is that one of the colors occurs fewer than $`r/4`$ times there. It has probability at most $`2e^{-r/8}`$ by Hoeffding's inequality.

- If $`h\le p^{10}k`$ and the number $`r`$ of distinct tuples exceeds $`pk/1000`$, test the first occurrence of each tuple with the actual perturbation bits. For each specified tuple the log count of tests using it is $`o(pk)`$ by (7) and the repeated-label count. One further bit covers the constant tail. We need only the words through that tuple and the possible active key words.
- If $`h>p^{10}k`$, for each full label word test each of the blocks from Section 5 against every member of the family there. Each test has $`r=h`$. Per specified tuple and fixed $`k,h`$, the log count is at most $`h/200+O(E_k+\log k)`$ for $`h\lt k`$, using the repeated-label count. When $`h=k`$ add the first term of (6). The block choice costs at most $`\log k`$.

Repetitions of identical tests may be discarded. Consequently, for fixed $`k,h,r`$ the number of tests through a specified tuple is at most $`e^{r/40}`$ for all sufficiently small $`p`$. Every test has $`r\ge p^{10} k`$. Join tests sharing a variable and assign weight $`e^{-r/20}`$. The sum of weights through a variable is at most

```math
 \sum_{k\ge p^{-100}} k^2 e^{-p^{10} k/40}=o(1)
```

as $`p\to0`$, even counting all integer lengths. In particular the neighboring weight sum for a test of size $`r`$ is at most $`r/100`$. All weights are below one half, so the weight times the product of one minus each neighboring weight is at least $`e^{-r/20-2r/100}\ge2e^{-r/8}`$. The finite [asymmetric local lemma](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) applies since the variables are independent and each test uses variables disjoint from all its nonneighbors together. There are finitely many distinct tests for each $`J`$.

Fix an assignment avoiding these events. The long-return words have at least $`k/16`$ occurrences of each color, by applying the tests to the actual bits on the usable blocks. The short-return words have at least $`pk/4000`$ occurrences of each color by the first test or the few-label case of Section 4.

## 7. One coloring

We have obtained at least $`pk/4000`$ terms of each color on every progression of length $`2k`$ in the band (4), for each $`i`$ from $`j_0`$ through $`J`$. Take a pointwise convergent subsequence of these colorings on $`\mathbb Z`$ as $`J\to\infty`$ by diagonal selection. Every required bound involves finitely many terms and therefore survives.

Given (1), choose the unique level $`i`$ with $`A_i\le d\lt A_{i+1}`$. If $`i>j_0`$, then

```math
 b L K_i\le \log d\le (b/4)m\log(1/\delta)
 \le (b/2)m L
```

for small enough $`\delta`$. At the first level $`2K_{j_0}\lt4p^{-100}\le\delta^{-100}`$. Thus always $`m\ge2K_i`$. Tile the progression by disjoint blocks of length $`2K_i`$ leaving a shorter remainder. These blocks cover at least half the positions, so each color occurs on at least $`pm/16000>\delta m`$ terms. This proves the theorem.

[Scope, sources and checks](SIMULTANEOUS-CHECKS.md) · [Issue 1498](https://github.com/1337isnot1337/solved-conjectures/issues/1498)
