# One signing for all lengths and starting points

The proof of [the fixed-length result](PAIRED-SCALES.md) extends to a single signing for every sufficiently large length. We use the rounding and nested grids from the [Cohen construction](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/PROOF.md). The labels here satisfy the same multiplicity bound for all allowed steps in their band. This lets us assign a sign directly to each tuple of labels.

**Theorem.** For each $`0<\varepsilon<1`$ there are $`c>0`$, $`m_0`$ and **one** function $`X:\mathbb Z\to\{-1,1\}`$ such that

```math
 \left|\sum_{u=0}^{m-1}X(a+ud)\right|\lt\varepsilon m
```

for all integers $`a`$, all integers $`m\ge m_0`$ and all integers

```math
 1\le d\le\exp\big(c\,m^{3/2}/\sqrt{\log m}\big).
```

## Grids and step intervals

Put $`B_i=2^i`$, $`D_i=\lfloor\gamma\sqrt{B_i/\log B_i}\rfloor`$ and $`Q_i=B_i^{\lfloor D_i^2/4\rfloor}`$, with $`\gamma>0`$ small in terms of $`\varepsilon`$. For a sufficiently large starting index $`i_0`$ set

```math
 A_{i_0}=H_{i_0}=1,\qquad
 A_i=2^{\lfloor iD_i^3/100\rfloor},\qquad H_i=A_{i-1}
 \quad(i>i_0).
```

Write $`g(x)=x^{3/2}/\sqrt{\log x}`$. Away from the modified first value, $`\log A_i\sim\gamma^3 g(B_i)/100`$ and $`\log(Q_i^{D_i})\sim\gamma^3 g(B_i)/4`$. Since $`g(2x)/g(x)\to2^{3/2}`$, we have, for all $`i\ge i_0`$,

```math
 H_i\mid A_i,\qquad H_i=1\ \text{or}\ H_i/A_i\le B_i^{-4D_i^2},
 \qquad B_i A_{i+1}\lt A_i Q_i^{D_i}/2,\qquad
 B_i A_{i+1}\lt A_{i+2}.
\tag{1}
```

Indeed, $`\log A_i-\log A_{i-1}`$ eventually dominates $`4D_i^2\log B_i=O_\gamma(B_i)`$, and $`2^{3/2}/100\lt1/4`$ even without the factor $`A_i`$ in the third bound. The powers of two increase strictly.

At each level use the label $`F_i`$ of [Section 1](PAIRED-SCALES.md#1-a-label-with-two-scale-indices) with parameters $`B_i,D_i,A_i,H_i`$. Fix any finite last level $`I\ge i_0`$. Use as variables independent fair signs, one for each possible tuple of labels $`(F_l)_{i_0\le l\le I}`$. Color each integer with the sign of its tuple.

## Simultaneous choice of signs

For every $`i_0\le i\le I`$ consider the words of tuples on progressions of length $`B_i`$ and step $`A_i\le d\lt A_{i+1}`$, subject to one restriction. For $`l\ge i+3`$ up to $`I`$, require $`\lfloor n/H_l\rfloor`$ to be constant on the progression. Each such label is then constant too. We want every word considered to have absolute sum less than $`\varepsilon B_i/2`$.

By (1) and [Section 3](PAIRED-SCALES.md#3-no-three-occurrences), a tuple occurs at most twice in the word, since its entry at level $`i`$ has that property. The exponential moment estimate in [Section 4](PAIRED-SCALES.md#4-signing-the-labels) bounds each failure probability by $`2\exp(-\varepsilon^2 B_i/16)`$.

Through **any specified tuple**, the logarithm of the number of these words for fixed $`i`$ is at most

```math
 C\sum_{l=i_0}^{\min(i+2,I)}
 D_l^2\log(2B_l B_i)\le C'\gamma^2 B_i .
\tag{2}
```

Indeed the higher constant entries are fixed by that tuple. For the others apply [the word count](PAIRED-SCALES.md#2-counting-words-at-all-steps) at length $`B_i`$, even for levels much smaller than the length. To check the last inequality use $`\sum_{l=i_0}^{i+2}2^l/l=O(2^i/i)`$ by splitting the sum at $`i/2`$. The constants are absolute.

Take one bad event per distinct word and level, joining events sharing a variable. There are finitely many events, since the labels have finite range. Use the finite asymmetric Lovász local lemma in the form of [Lemma 4.1 in the September paper](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026). Each event is independent of the collection outside its closed neighborhood by independence of the signs. Give an event at level $`i`$ weight $`\exp(-\lambda B_i)`$, where $`\lambda=\varepsilon^2/32`$. Choose $`\gamma`$ so that $`C'\gamma^2\lt\lambda/2`$, then $`i_0`$ sufficiently large. The weight sum through a variable is at most $`\sum_{i\ge i_0}\exp(-\lambda B_i/2)\lt\lambda/8`$, uniformly in $`I`$. Thus each event has neighboring weight sum below $`\lambda B_i/8`$. All weights are below $`1/2`$. Its weight times the product of one minus each neighboring weight is at least

```math
 \exp(-5\lambda B_i/4)\ge 2\exp(-2\lambda B_i),
```

which suffices. This proves the existence of the desired signs.

## From selected blocks to every progression

For $`A_i\le d\lt A_{i+1}`$ and $`i\le I`$, consider any interval of $`m`$ consecutive positions along a progression of step $`d`$. Cut it at the boundaries where $`\lfloor n/A_{i+2}\rfloor`$ changes, and tile each piece by disjoint blocks of $`B_i`$ terms, discarding the short remainder. Each full block satisfies the restriction above, since $`H_l`$ for $`l\ge i+3`$ is a multiple of $`A_{i+2}`$. The number of pieces is at most $`2+md/A_{i+2}`$. Hence the discarded fraction is at most

```math
 \frac{2B_i}{m}+\frac{B_i A_{i+1}}{A_{i+2}} .
```

The second term tends to zero, so take it below $`\varepsilon/4`$ by increasing $`i_0`$. For $`m\ge 8B_i/\varepsilon`$ the first is at most $`\varepsilon/4`$. The full blocks have discrepancy below $`\varepsilon/2`$ times their length, giving the claimed strict bound for the whole progression.

Take a pointwise convergent subsequence of the finite-level signings on $`\mathbb Z`$ as $`I\to\infty`$, by diagonal selection. Every fixed finite word is eventually identical to its limit on this subsequence. The bound just proved therefore holds at every level in the limit.

Finally take $`m_0\ge8B_{i_0}/\varepsilon`$. For $`i>i_0`$, $`\log d\ge\log A_i\ge\gamma^3 g(B_i)/200`$. If $`m\lt8B_i/\varepsilon`$, then $`g(m)\le (8/\varepsilon)^{3/2}g(B_i)`$ by monotonicity and the logarithm in the denominator. Choose $`c\lt(\gamma^3/200)(\varepsilon/8)^{3/2}`$. The stated upper bound on $`d`$ then precludes this case, completing the proof.
