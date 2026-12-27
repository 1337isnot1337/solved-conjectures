# What a density failure would force on translates of the infinite set

OpenAI Codex and Cinna Davis

[Erdős asked in 1989](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1) whether bounded gaps force the existence of a density for finite subset sums. We prove two partial results for [that question](https://github.com/1337isnot1337/solved-conjectures/issues/1813). The lower density always equals the limiting density on complete finite prefixes. If the upper density is larger, the **infinite** set must exhibit arbitrarily large families of independent membership tests under translation. The number of these tests must grow faster than the available weight divided by the cutoff.

## Statement

Take nondecreasing positive integers $`a_i`$ tending to infinity. Write $`S_n=\sum_{i\le n}a_i`$ and suppose $`a_{n+1}\le S_n+c`$ for a fixed positive integer $`c`$, starting at $`n=0`$. One can increase $`c`$ to absorb finitely many exceptions. If the sequence stays bounded instead, it is eventually constant and the sums form a finite union of arithmetic progressions.

Write $`\Sigma(B)`$ for the finite subset sums from indices in $`B`$, including zero. Put $`P_n=\Sigma([1,n])`$, $`P=\Sigma(\mathbb N)`$ and take integer endpoints throughout. The [finite-prefix lemma](https://github.com/1337isnot1337/solved-conjectures/blob/ce5f4a29e8ae6e4dc7cb8f5ac6e4ed64d40bbf9b/results/erdos-124-powers/prefix-density.md) gives a limit $`\alpha`$ for $`|P_n|/(S_n+c)`$. It also gives density at least $`\alpha-o(1)`$ uniformly on all long intervals in $`[0,S_n+c)`$, with equality up to $`o(1)`$ on intervals of any fixed positive relative length. The lower bound transfers to $`P`$ on every long interval in the nonnegative integers.

For a positive integer $`x`$ put

```math
 n=n(x)=\#\{i:a_i<x\},\qquad S=S_n,\qquad
 R=R(x)=S/x,\qquad V=P\cap[0,x)=P_n\cap[0,x).
```

**First conclusion.** The lower natural density and the lower Banach density of $`P`$ both equal $`\alpha`$. More precisely there are integers $`X`$ tending to infinity on which, for every fixed $`C\gt 1`$,

```math
 \sup_{X\le x\le CX}\left|\frac{|P\cap[0,x)|}{x}-\alpha\right|\longrightarrow0.
 \tag{1}
```

For the second conclusion, fix $`0\lt \eta\le1`$. Take any $`B\subseteq[1,n]`$ of weight at least $`\eta S`$. For a tail sum $`z\in\Sigma(\{n+1,n+2,\ldots\})`$ and an integer $`0\le u\le S`$, consider the family of subsets of $`V`$

```math
 \mathcal F(B,z,u)=
 \{\,\{v\in V:z+y+v\in P\}: y\in\Sigma(B)\cap[u,u+x)\,\}.
 \tag{2}
```

A family shatters a finite set $`E`$ if its intersections with $`E`$ include all subsets of $`E`$. Its VC dimension is the largest size of a shattered set, taken as zero for the empty family.

**Second conclusion.** Fix $`\delta\gt 0`$. Along any cutoffs tending to infinity where $`|V|\ge(\alpha+\delta)x`$, we have $`R\longrightarrow\infty`$ and

```math
 \frac{1}{R}\max_{z,u}\ \min_{B}\ \operatorname{VCdim}\mathcal F(B,z,u)\longrightarrow\infty,
 \tag{3}
```

with the ranges above. In particular the same window works for every such $`B`$, although the shattered sets may differ. All tests use shifts of $`P`$ itself.

Thus **bounded VC dimension of the translates of $`P`$ suffices for natural density**. So does a bound $`O(1+R)`$ for the quantity after $`1/R`$ in (3) at all large $`x`$. By counting alone, a family with at most $`x`$ members cannot shatter more than $`\log_2 x`$ points. The conclusion thus recovers $`S=o(x\log x)`$ and the shift count obstruction in the [earlier deletion argument](https://github.com/1337isnot1337/solved-conjectures/blob/0e481839b3d745ed655a35641c34c94fc85e4fad/research/erdos-ruzsa-density/diverse-window.md). It requires the shifts to realize all binary patterns on a common set of test points, even when many different shifts are available.

## 1. Intervals of convergence

If $`|V|\ge(\alpha+\delta)x`$, then $`R\longrightarrow\infty`$ by the macroscopic part of the finite-prefix lemma, since $`x\le a_{n+1}\le S+c`$. We use the following observation from the [original discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-7650463201). For every fixed $`0\lt \rho\lt 1`$, the weight in $`[\rho x,x)`$ is $`o(S)`$ at those cutoffs.

Indeed choose one witness $`I_v\subseteq[1,n]`$ for each $`v\in V`$. If the indicated labels have weight at least $`bS`$ for some fixed $`b\gt 0`$, reserve them independently with probability $`p=\rho\delta/8`$. The reserved weight has mean at least $`pbS`$ and variance at most $`xS=o(S^2)`$. Each witness uses at most $`1/\rho`$ such labels. The expected number hit is at most $`\delta x/8`$. Thus for large $`x`$ some reservation has weight at least $`pbS/2`$ and hits at most $`\delta x/2`$ witnesses.

Along the partial sums of the reserved indices, gaps are less than $`x`$. For each $`j\ge0`$ with $`3jx\le pbS/2`$, take the first partial sum at least $`3jx`$. The interval of length $`x`$ starting there has density at least $`\alpha+\delta/2`$ in $`P_n`$ by the surviving witnesses. These intervals cover a fixed positive fraction of $`[0,S+c)`$, with gaps of length at least $`x`$. They start at zero and the final gap tends to infinity. The uniform lower bound on the gaps contradicts the limiting density on the whole prefix.

Write $`s(t)=S_{n(t)}`$. Infinitely many powers of two $`X`$ satisfy $`s(X)\ge(3/2)s(X/2)`$, since otherwise dyadic iteration contradicts $`s(X)\ge X-c`$. Take those $`X`$. For $`X\le x\le CX`$ the weight in $`[x/(2C),x)`$ is at least $`s(x)-s(X/2)\ge s(x)/3`$. The observation excludes any fixed surplus and proves (1). The lower bound on arbitrary long intervals gives both density assertions.

## 2. A sampling bound

We recall the double sampling argument of [Haussler and Welzl](https://doi.org/10.1007/BF02187876). For every fixed $`0\lt \varepsilon\lt 1`$ there is a constant $`\lambda\gt 0`$ with the following property. If a family on a finite probability space has VC dimension at most $`\lambda k`$ and every member has measure at least $`\varepsilon`$, then $`k`$ independent samples miss some member with probability $`o(1)`$ as $`k\to\infty`$, uniformly in the space and family.

If the first sample misses a member, fix one such member. A second independent sample of size $`k`$ hits it at least $`\varepsilon k/2`$ times with conditional probability at least $`1/2`$ for all sufficiently large $`k`$, by the binomial variance bound. We may instead sample $`2k`$ points and split their indices uniformly at random into two equal parts. A fixed trace of size at least $`\varepsilon k/2`$ on these indices lies entirely in the second part with probability at most $`2^{-\varepsilon k/2}`$.

There are at most $`\sum_{i=0}^d\binom{2k}i`$ traces for dimension $`d`$, since repeated sample points cannot raise the dimension. To see this count on $`N`$ positions, delete the last position. The projected family has dimension at most $`d`$, while the projections with both extensions have dimension at most $`d-1`$, since a set shattered by them could be enlarged by that last position. Induction with Pascal's identity gives the count, with at most one trace in dimension zero. For $`d\le\lambda k`$ and $`0\lt \lambda\lt 1`$, weighting each term by $`(\lambda/2)^i`$ bounds the sum by $`(2/\lambda)^{\lambda k}(1+\lambda/2)^{2k}`$. Choosing $`\lambda`$ sufficiently small makes twice this bound times $`2^{-\varepsilon k/2}`$ tend to zero. Complementing all members leaves the dimension unchanged.

## 3. A sparse window on the infinite set

Return to cutoffs with $`|V|\ge(\alpha+\delta)x`$. For each fixed $`0\lt \gamma\lt 1/4`$ and all sufficiently large such $`x`$, there are $`z`$ as in (2) and an integer $`0\le u\le\gamma S`$ such that **every** integer $`y\in[u,u+x)`$ satisfies

```math
 |P\cap[z+y,z+y+x)|<(\alpha+\delta/2)x .
 \tag{4}
```

Indeed set $`L=S+c`$. Every interval $`[a,a+L)`$ of nonnegative integers contains a tail sum. Translating $`[0,L)`$ by the tail sums covers all nonnegative integers, since each successive label is at most the current covered length. Apply this covering at $`a+L-1`$.

If (4) fails for some large $`x`$, split the nonnegative integers into blocks of length $`2L`$. Choose a tail sum $`z`$ in the first $`L`$ positions of each block. For $`u=3jx`$ with $`0\le3jx\le\gamma S`$, choose $`y\in[u,u+x)`$ violating (4). The resulting intervals $`[z+y,z+y+x)`$ have density at least $`\alpha+\delta/2`$. They lie within their blocks for large $`x`$ since $`x=o(S)`$, and cover at least $`\gamma S/3`$ positions in each block. Consecutive intervals are separated by at least $`x`$ positions, including across block boundaries. On a long initial segment comprising whole blocks, use the uniform lower bound $`\alpha-o(1)`$ on the intervening gaps, where the error tends to zero as $`x`$ grows. The two outer gaps may be discarded at cost at most $`4L`$. Letting the number of blocks tend to infinity would give lower natural density strictly above $`\alpha`$ for all sufficiently large such $`x`$, contrary to Section 1. This proves (4).

## 4. Keeping weight after a random sample

Fix an arbitrary constant $`K\gt 0`$. Take $`k=\lceil KR\rceil`$ independent uniform samples from $`V`$, with replacement. For $`i\in B`$ let $`p_i`$ be the probability that a single sampled witness uses index $`i`$. We have

```math
 \sum_{i\in B}a_i p_i\le x.
```

Delete from $`B`$ the union of the $`k`$ sampled witnesses. If $`M`$ denotes the weight left and $`b=\sum_{i\in B}a_i\ge\eta S`$, convexity gives

```math
 \mathbb E M=\sum_{i\in B}a_i(1-p_i)^k
 \ge b(1-x/b)^k
 \ge \eta S(1-1/(\eta R))^k .
 \tag{5}
```

Use $`x/b\lt 1`$ for large $`x`$. The last factor tends to $`\exp(-K/\eta)`$. Choose $`\gamma=\eta\exp(-K/\eta)/8`$. Since $`0\le M\le S`$, for large $`x`$ the probability of $`M\ge\gamma S`$ is at least $`\gamma`$. This bound is uniform in $`B`$.

Choose $`z,u`$ by Section 3 for this $`\gamma`$, independently of $`B`$. On the event $`M\ge\gamma S`$, there is a sum $`y`$ of remaining labels in $`[u,u+x)`$. Take the first partial sum reaching $`u`$, since each label is less than $`x`$. The tail indices of $`z`$ are disjoint from $`[1,n]`$. Thus $`z+y+v\in P`$ for every sampled $`v`$ by appending its witness. The sample misses a member of the family of complements in $`V`$ of (2).

By (4) every such complement has at least $`\delta x/2`$ elements and hence uniform measure at least $`\delta/2`$ in $`V`$. The sampling bound with $`\varepsilon=\delta/2`$ shows that for all sufficiently large $`x`$ the dimension in (2) exceeds $`\lambda k`$ for **every** $`B`$ under consideration. The constant $`\lambda`$ is independent of $`K`$. Letting $`K`$ grow proves (3).

This argument does not bound the dimension for an arbitrary sequence. The general question remains open.
