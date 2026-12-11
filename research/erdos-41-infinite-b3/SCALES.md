# What most prefixes of an odd-order Sidon sequence must look like

A partial result for [Erdős 41](https://www.erdosproblems.com/41), tracked in [#1396](https://github.com/1337isnot1337/solved-conjectures/issues/1396). Written argument, self-checked, without independent review or formalization. [Source and overlap notes](SOURCES.md).

Call $`A`$ a $`B_h`$ set if every sum of $`h`$ members identifies the multiset of summands. Repeated summands are allowed. Write $`A(N)=|A\cap[1,N]|`$.

## A finite concentration theorem

For every $`0\lt\varepsilon\lt1`$ there are integers $`K,L_0`$ with the following property. Take **any** finite or infinite $`B_3`$ set of positive integers and **any** block of $`L\ge L_0`$ consecutive nonnegative integer exponents $`j`$. At all but at most $`\varepsilon L`$ of these exponents, putting $`N=2^j`$, one can cover all but $`\varepsilon N^{1/3}`$ elements of $`A\cap[1,N]`$ by at most $`K`$ real intervals of total length less than $`\varepsilon N`$.

In particular, for a putative counterexample with $`A(N)\ge cN^{1/3}`$ eventually, the uncovered **proportion** can be made arbitrarily small. The number of intervals can depend on the desired accuracy and on $`c`$ but is uniform in the length and location of the block.

More generally take $`h=2r+1\ge3`$ and fix any $`r`$ signs. Apply the cover to the signed sums of ordered $`r`$-tuples from $`A\cap[1,N]`$, counting tuples with multiplicity. The allowed exception is $`\varepsilon N^{r/h}`$ tuples, and the constants can also depend on $`h`$. The intervals need not be the same for different signs.

## 1. A weighted packing estimate

Fix a block $`s\le j\lt s+L`$ and write

```math
 \mu_j=2^{-j/h}\sum_{a\in A\cap[1,2^j]}\delta_{a/2^j}.
```

The masses are uniformly bounded. Indeed, if an interval of length $`D`$ contains $`m`$ elements, its $`h`$-term sums occupy at most $`hD+1`$ integers, so $`m^h\le h!(hD+1)`$. This also implies that every weak limit with $`j\to\infty`$ is atomless, including at the endpoints.

For $`\mathbf x\in[0,1]^h`$ let $`W=\max_i x_i`$. Write $`T=U+z-V`$, where $`U,V`$ are the same fixed signed sum applied to two separate groups of $`r`$ variables and $`z`$ is the last variable. Thus $`T`$ has $`r+1`$ positive and $`r`$ negative entries. Discard tuples having a value on both sides, indicated by a prime on the integral. Then

```math
 \sum_{j=s}^{s+L-1}\int^{\prime}
 \frac{W}{\max(|T|,2^{s-j})}\,d\mu_j^{\otimes h}
 \ \le\ C_h(L+1).
 \qquad (1)
```

In fact, for a fixed integer output $`t`$ there are at most $`(r+1)!\,r!`$ undiscarded ordered integer tuples in the whole set. If $`P-Q=P'-Q'`$ denotes equality of signed sums, then $`P+Q'=P'+Q`$ as multisets by the $`B_h`$ property. Disjointness within each signed tuple gives $`P=P'`$ and $`Q=Q'`$.

For a fixed tuple of maximum $`a_*`$ the contribution at index $`j`$ is precisely

```math
 \frac{a_*}{2^j}\,\frac{1}{\max(|t|,2^s)}
```

when $`2^j\ge a_*`$, and zero otherwise. The geometric weights sum to at most two. Finally $`|t|\le h2^{s+L}`$ and the sum of the reciprocal weights over these integers is $`O_h(L+1)`$. The floor $`2^s`$ in the denominator is what makes the bound independent of the starting exponent.

## 2. Passing to a random scale

Take any sequence of such blocks with $`L\to\infty`$. The set $`A`$ may vary with the block. Choose $`j`$ uniformly in the block. Pass to a weakly convergent subsequence of the laws of $`\mu_j`$, using compactness of the bounded positive measures on $`[0,1]`$ in their weak topology. Denote the limiting random measure by $`\mu`$. Here $`j\to\infty`$ in probability, so the interval bound above gives atomlessness almost surely.

For every fixed positive integer $`m`$, the first $`m`$ exponents have vanishing probability. At every other exponent, $`2^{s-j}\le 2^{-m}`$. The test integral with kernel $`W/\max(|T|,2^{-m})`$ on **all** tuples is a bounded continuous function of the measure. Restoring the discarded tuples changes it by at most $`O_h(2^m 2^{-j/h})`$, since one equality leaves at most $`h-1`$ freely chosen entries. Thus (1), followed by monotone convergence, gives

```math
 \mathbb E \int\frac{W}{|U+z-V|}\,d\mu^{\otimes h}
 \ \le\ C_h.
 \qquad (2)
```

At the all-zero tuple use value zero, as for every truncated kernel. In particular the energy in (2) is almost surely finite.

There is one more constraint on the law. Define $`S\nu`$ by restricting to $`[0,1/2]`$, doubling the positions and multiplying masses by $`2^{1/h}`$. This map is continuous at measures giving no mass to $`1/2`$. Since $`S\mu_j=\mu_{j-1}`$ for $`j\ge1`$, averaging over the block shows that $`S\mu`$ and $`\mu`$ have the same law. The two boundary terms in a bounded continuous test cost $`O(1/L)`$. The zero measure is fixed. Therefore for each $`k\ge1`$,

```math
 \mathbb P(\mu\ne0,\ \mu([0,2^{-k}])=0)
 =\mathbb P(S^k\mu=0)-\mathbb P(\mu=0)=0 .
```

Almost surely every nonzero profile has positive mass arbitrarily close to zero.

## 3. Singularity and the finite cover

Let $`\nu`$ be the distribution of $`U`$ under $`\mu^{\otimes r}`$, without normalization. We show that $`\nu`$ is almost surely singular with respect to Lebesgue measure.

Fix a nonzero profile with the properties just proved. If $`\nu`$ has a nonzero absolutely continuous part, then the same holds after restricting every input to $`[\delta,1]`$ for some $`\delta\gt0`$. Indeed the restrictions for $`\delta=1/n`$ increase to the full distribution, and a countable union of null sets is null. The restricted distribution consequently dominates $`f(u)\,du`$ for some nonzero bounded nonnegative compactly supported $`f`$.

For the two groups restricted this way $`W\ge\delta`$, and the difference $`U-V`$ has a measure dominating the density

```math
 g(t)=\int f(u)f(u-t)\,du .
```

Translation continuity in $`L^2`$ makes $`g`$ continuous and $`g(0)\gt0`$. Hence for every sufficiently small $`z\gt0`$ we have $`\int g(t)/|t+z|\,dt=\infty`$. Such $`z`$ have positive $`\mu`$-mass. Tonelli's theorem contradicts (2), proving singularity.

If the finite theorem failed for some $`\varepsilon`$, we could take blocks with $`L\to\infty`$ in which more than an $`\varepsilon`$ fraction of exponents fail with $`K\to\infty`$. Pass to the limiting law as above. For fixed $`k`$, the property of being coverable up to mass **strictly less** than $`\varepsilon`$ by at most $`k`$ open intervals of total length less than $`\varepsilon`$ is open in the weak topology. For each fixed cover its complement is closed, so mass there is upper semicontinuous. The signed-sum distribution depends continuously on the input measure. Thus by the open-set inequality for weak convergence, the probability of this property in the limit is at most $`1-\varepsilon`$ for each $`k`$. Yet every singular finite measure has the property for some finite $`k`$, by taking a compact subset of a null carrier and a finite open cover. This contradicts continuity of probability from below. Rescale the intervals by $`N`$ to obtain the asserted lengths. The special case $`r=1`$ with a plus sign proves the prefix statement.

## 4. A second restriction at the critical lower density

If $`A(N)\ge cN^{1/h}`$ eventually for one fixed sequence, its random limit satisfies $`\mu([0,t])\ge ct^{1/h}`$ for $`0\lt t\le1`$, first at rational $`t`$ by atomlessness and then everywhere. Restrict the two groups of inputs again to $`[\delta,1]`$, and call their signed-sum measure $`\nu_\delta`$. For $`d=|U-V|\in(0,1]`$, integrating just over $`0\le z\le d`$ gives at least $`\delta c d^{-1+1/h}/2`$ in (2). The signed sums have no atoms by conditioning on one input. Thus almost surely

```math
 \iint |u-v|^{-(1-1/h)}\,d\nu_\delta(u)\,d\nu_\delta(v)
 \lt\infty .
```

For $`h=3`$, a counterexample therefore needs singular measures with finite two-thirds energy away from the origin. These conditions alone do not contradict one another. The argument does not exclude all singular profiles, and the lower-density conjecture remains unresolved here. The [continuous model](CONTINUUM.md) shows that the estimates above admit a singular measure with positive lower growth.
