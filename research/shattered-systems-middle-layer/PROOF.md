# A lower bound for shattered systems in the middle layer

This is a partial result on [Frankl and Pach, Problem 16](https://arxiv.org/pdf/2005.04880v1#page=10), tracked in [issue 3484](https://github.com/1337isnot1337/solved-conjectures/issues/3484). It also treats the question following Theorem 2 for ordinary matchings. The proof has not been independently reviewed.

Write $`n=2m`$ and fix $`r\ge2`$. An $`r`$-system of size $`k`$ consists of $`k`$ disjoint $`r`$-element blocks. A transversal takes exactly one point per block and no points outside the blocks. A family shatters a system if every transversal is the trace of some member on the union of the blocks. Let $`k_r(n)`$ be the largest $`k`$ for which every maximal intersecting family of $`m`$-subsets of $`[n]`$ shatters some such system.

## A finite bound

**Proposition.** Suppose $`v=rk=m+h`$ with $`h\gt0`$, $`rh\le v`$ and
```math
 \binom vk \gt r^k\sum_{i=0}^{rh-1}\binom vi .
```
Then $`k_r(n)\ge k`$.

**Proof.** Let $`\mathcal F`$ be maximal intersecting in the middle layer. It contains exactly one of each pair of complementary sets, since the only $`m`$-set disjoint from an $`m`$-set is its complement.

Fix a $`v`$-set $`V`$ and let $`\mathcal B`$ consist of the $`k`$-sets in $`V`$ missing from the traces of $`\mathcal F`$ on $`V`$. If a partition of $`V`$ into $`r`$-sets is shattered we are done. Otherwise every such partition has a transversal in $`\mathcal B`$. A uniformly random partition has $`r^k`$ transversals and every $`k`$-set is equally likely to be one. The expected number of missing transversals gives
```math
  1\le\frac{r^k|\mathcal B|}{\binom vk}.
```

By the Sauer–Shelah lemma, there is an $`rh`$-set $`D\subseteq V`$ on which $`\mathcal B`$ realizes every subset as a trace. Choose a $`v`$-set $`W`$ such that $`V\cap W=D`$. There is room since $`rh\ge 2h=2v-n`$. Partition $`W`$ into $`r`$-sets so that $`D`$ is a union of $`h`$ blocks. Every transversal $`S`$ has $`|S\cap D|=h`$. Choose $`B\in\mathcal B`$ with $`B\cap D=D\setminus S`$. Now
```math
  F=S\cup(V\setminus B)
```
has size $`k+(v-k)-h=m`$, meets $`W`$ exactly in $`S`$ and meets $`V`$ exactly in $`V\setminus B`$. Its complement meets $`V`$ in the missing trace $`B`$, so $`F\in\mathcal F`$. Thus the partition of $`W`$ is shattered. ∎

## The leading coefficient

Let $`H(x)=-x\log_2 x-(1-x)\log_2(1-x)`$ and let $`\alpha_r\in(0,1/2)`$ be the smaller root of
```math
 H(\alpha_r)=H(1/r)-(\log_2 r)/r=(1-1/r)\log_2\frac{r}{r-1}.
```
For each fixed $`r`$, as $`n`$ tends to infinity through even integers,
```math
 k_r(n)\ge\frac{n}{2(r-\alpha_r)}-O_r(1).
```

Indeed, put $`k=\lfloor m/(r-\alpha_r)-C\rfloor`$ for a fixed positive $`C`$. For large $`m`$ we have $`h\gt0`$ and $`x=rh/v=r-m/k\to\alpha_r`$. Stirling's formula gives
```math
  \frac{\binom vk}{r^k}\gg_r v^{-1/2}2^{vH(\alpha_r)},\qquad
  \sum_{i=0}^{rh-1}\binom vi\ll_r v^{-1/2}2^{vH(x)} .
```
For the second estimate, the ratio of successive terms going down from $`\binom v{rh}`$ is at most $`x/(1-x)`$, bounded away from one. The constants can be taken independent of $`C`$ once $`x\in[\alpha_r/2,\alpha_r]`$. Concavity gives
```math
 v\bigl(H(\alpha_r)-H(x)\bigr)
 \ge H'(\alpha_r)r\bigl(m-(r-\alpha_r)k\bigr)
 \ge H'(\alpha_r)r(r-\alpha_r)C .
```
Since $`H'(\alpha_r)\gt0`$, taking $`C`$ large enough proves the proposition's hypothesis.

This strictly improves the coefficient $`1/(2r)`$ from disjoint supports. In particular the matching coefficient improves from $`1/4`$ to $`1/(4-2H^{-1}(1/2))`$, taking the inverse on $`[0,1/2]`$. The [upper bound in Theorem 7](https://github.com/1337isnot1337/solved-conjectures/blob/18909c97a93cca729db2416814492723b0efe534/results/shattered-matchings/SLICE.md) is $`(1+o(1))n/[r(1+c_r)]`$ with $`c_r=1/r+(1-1/r)2^{-1/(r-1)}`$. The leading constant is still open.

## What the overlap requires

The proof only needs the traces on $`D`$ taking $`r-1`$ elements per block. Each such trace costs $`(r-1)h`$ of the $`k`$ available points of $`B`$. The following variant allows the first support to depend on the transversal.

Fix $`U`$ of size $`v+(r-2)h`$ and collect all sets $`P=V\setminus B`$ with $`V\subseteq U`$ of size $`v`$ and $`B`$ a missing $`k`$-trace on $`V`$. If these $`P`$ shatter an $`r`$-system of size $`h`$ in $`U`$, then $`\mathcal F`$ shatters an $`r`$-system of size $`k`$. Indeed, append any partition of $`[n]\setminus U`$ into $`k-h`$ blocks. For every resulting transversal $`S`$, choose $`P`$ tracing its first $`h`$ choices on the old blocks. Then $`P\cup S`$ again has size $`m`$, realizes $`S`$, and its complement has missing trace $`B`$ on the corresponding $`V`$. This proves the assertion.
