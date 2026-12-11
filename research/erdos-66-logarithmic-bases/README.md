# Erdős 66 · A uniform upper bound with asymptotic equality off sparse intervals

**Research candidate, partial.** [Erdős's question (4), p. 98](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10) asks for a single sequence with representation function asymptotic to the logarithm. [Problem 66](https://www.erdosproblems.com/66) asks for a positive finite limit after division by the logarithm. We count ordered pairs, including the diagonal, and use natural logarithms.

**Stronger checkpoint.** The [rotation construction](rotation.md) with [nested plane sets](nested.md) removes the divergent lower-bound loss in the statement below. It also gives the exact eventual upper bound by the logarithm. Its ratio still has dips on infinitely many intervals. [Thinning the distant rows](exceptional.md) further bounds the harmonic mass of the exceptional set. These are research drafts.

## Theorem under study

Given **any** positive nondecreasing $`f(x)\to\infty`$, there is one set $`A`$ of positive integers such that for all sufficiently large integers $`n`$,

```math
\frac{\log n}{f(n)}\le r_A(n)\le(1+o(1))\log n.
```

Moreover there is a set $`J`$ of logarithmic density one on which $`r_A(n)\sim\log n`$. In particular $`\limsup r_A(n)/\log n=1`$. The set $`A`$ may depend on $`f`$. There is no claim of a limit over all integers. In fact we locate a sequence of dips for this construction below.

The point of the assertion is the combination. An asymptotic on most integers alone is much easier. The proof separates the logarithmic size of the representation function into a large cyclic factor and a very slowly growing integer factor. The former gives uniformity in the low digits. The latter has enough independent trials to control every sum within a block. A mixed estimate controls all earlier blocks together.

## A short random set of high digits

For $`\lambda\to\infty`$ put $`H=\lfloor\exp(\sqrt\lambda)\rfloor`$. There is a set $`B\subset[1,H]`$ with

1. $`r_B(v)\le(1+o(1))\lambda`$ at every integer,
2. $`r_B(v)\ge 1`$ for $`2\le v\le H`$,
3. $`r_B(v)=(1+o(1))\lambda`$ for $`\lambda^2\le v\le H`$.

All errors here are uniform. Include each integer $`j`$ independently with probability $`\min(1,\sqrt{\lambda/(\pi j)})`$. For $`v\ge 2`$ count each distinct unordered off-diagonal pair once. The resulting random count is a sum of independent indicators since the pairs for a fixed sum are disjoint. Double the count for ordered pairs and allow an error of at most one for the diagonal.

Without clipping the probabilities, deleting the diagonal, or imposing the upper cutoff, the formal sum of probability products is

```math
\frac{\lambda}{\pi}\sum_{j=1}^{v-1}\frac{1}{\sqrt{j(v-j)}}\le\lambda.
```

Indeed on the left half the summand is decreasing, so each value is at most the integral on the preceding unit interval. Reflect for the right half, counting the middle at most once. The full integral is $`\pi`$, and the sum differs from it by $`O(v^{-1/2})`$ before multiplication by $`\lambda/\pi`$, by the reverse comparison omitting the end intervals.

For $`\lambda^2\le v\le H`$ the two clipped ends lose only $`O(\lambda\sqrt{\lambda/v})`$ by summing $`j^{-1/2}`$ up to $`\lambda/\pi`$. The deleted central term is $`O(\lambda/v)`$. This gives mean $`(1+o(1))\lambda`$ for the doubled count in that range. For $`\lfloor\lambda/\pi\rfloor+1\le v\le H`$, the terms with $`v/3\le j\le 2v/3`$ alone give mean $`\gg\lambda`$, since there are $`\gg v`$ off-diagonal terms and each product is at least $`\min(1,\lambda/(\pi v))`$. Smaller sums down to 2 are covered deterministically.

By the additive Chernoff bound the probability of a deviation of the doubled count by more than $`\lambda^{7/8}`$ is at most $`2\exp(-c\lambda^{3/4})`$ for some absolute $`c>0`$. This uses only the upper mean bound. Sum over $`2H`$ targets to obtain all three assertions simultaneously. Also $`|B|^2=\sum_v r_B(v)\le (2+o(1))H\lambda`$.

## One block

Use the [cyclic construction with a mixed bound](mixed.md) for parameters $`p,\lambda,M,g`$ and a set $`P`$ of earlier integers satisfying that lemma. Write $`S`$ for its representatives in $`[0,M)`$. Form

```math
D=S+MB,\qquad Y=MH.
```

Then $`D\subset[M,(H+1)M)`$ and $`|D|\le 2\sqrt{Y\log M}`$ for sufficiently large parameters. At $`n=u+Mv`$ with $`0\le u < M`$, using **ordinary** integer counts on the right gives exactly

```math
r_D(n)=r_S(u)r_B(v)+r_S(u+M)r_B(v-1).
```

The two coefficients add to the cyclic count. Consequently

```math
\begin{aligned}
r_D(n)&\le (1+o(1))\log M &&\text{for every }n,\\[2pt]
r_D(n)&\ge (1-o(1))(\log M)/\lambda &&\text{for }3M\le n\le Y,\\[2pt]
r_D(n)&=(1+o(1))\log M &&\text{for }(\lambda^2+2)M\le n\le Y.
\end{aligned}
```

For $`n/M`$ bounded, $`r_D(n)=O(g)=o(\log M)`$ by the elementary bound $`r_B(v)\le\max(0,v)`$. Finally the count of pairs in $`P\times D`$ summing to $`n`$ is uniformly $`o(\log M)`$. Each pair in the mixed cyclic count allows at most one high digit. This last bound is independent of $`H`$.

## Choosing the scales and checking the whole history

Start with a sufficiently large real number $`Y_0`$. Given $`X=Y_{j-1}`$, take

```math
\lambda_j=\min\left\{\tfrac14 f(X^{1/64}),\ \tfrac12\log\log X\right\},
\qquad m_j=\lfloor(\log\lambda_j)^{1/200}\rfloor,\qquad s_j=m_j^2.
```

Choose a prime $`p_j`$ between $`(X/4)^{1/32}/(2s_j)`$ and twice that quantity by Bertrand's postulate. Then $`M_j=(p_js_j)^{32}`$ satisfies

```math
X/C_0\le M_j\le X/4,\qquad C_0=4\cdot 2^{32}.
```

Also $`p_j\ge X^{1/64}`$ and $`\lambda_j\le 2\log\log p_j`$ for large $`X`$. Set $`H_j=\lfloor\exp(\sqrt{\lambda_j})\rfloor`$ and $`Y_j=M_j H_j`$. Taking $`Y_0`$ large makes $`Y_j/Y_{j-1}\ge 10C_0`$ at every step, and the ratio tends to infinity. Thus all the parameters required to diverge do so.

At step $`j`$ take $`P=\bigcup_{i < j}D_i`$. Each earlier block ends below $`2Y_{j-1}`$. Its size bound and the geometric growth give

```math
|P|\le 2\sum_{i < j}\sqrt{Y_i\log Y_i}
\le 4\sqrt{X\log X}\le C\sqrt{M_j\log M_j}
```

for one fixed $`C`$ large enough also to ensure $`P\subset[0,CM_j)`$. This justifies the use of the mixed lemma inductively. Take $`A=\bigcup_j D_j`$, with ordinary set union even in the overlaps.

For an upper bound classify pairs by the latest block used, allowing overcount if an integer belongs to more than one block. At step $`j`$ the possible new counts are bounded by the self-count and twice the mixed count. They are supported in $`[M_j,4Y_j]`$, since all points through step $`j`$ are positive and below $`2Y_j`$. These intervals meet only their immediate neighbors. In an overlap with the preceding interval, $`n/M_j\le 4C_0`$, so the **later** block contributes only $`o(\log M_j)`$ including mixed pairs. This proves the uniform upper bound since $`\log M_i\le\log n`$ for each contributing block $`i`$.

The intervals $`[3M_j,Y_j]`$ cover a tail. Throughout such an interval $`\log n\sim\log M_j`$, because $`\log H_j=o(\log M_j)`$. Also $`\lambda_j\le f(n)/4`$. The single block lower bound therefore gives $`r_A(n)\ge(\log n)/f(n)`$ eventually. On

```math
J=\bigcup_j [(\lambda_j^2+2)M_j,Y_j]\cap\mathbb N
```

the stronger lower bound and the global upper bound give the asymptotic. To see that $`J`$ has logarithmic density one, partition the tail into $`(Y_{j-1},Y_j]`$. In the coordinate $`\log n`$ each interval has length $`\sqrt{\lambda_j}+O(1)`$ and loses at most $`O(\log\lambda_j)`$ at its start. The same estimates hold for harmonic mass by integral comparison. Thus the ratio lost tends to zero over complete intervals, and the last incomplete interval loses at most $`O(\log\lambda_j)=o(\log Y_{j-1})`$. This proves

```math
\sum_{\substack{n\le x\\ n\notin J}}\frac1n=o(\log x).
```

## The remaining gap

For $`n=5Y_{j-1}`$ with $`j\ge 2`$, no pair from earlier blocks alone suffices and no later block than $`j`$ has started. Since $`n/M_j\le 5C_0`$, both the self-count and the mixed count are $`o(\log n)`$. Thus the liminf of the ratio is **zero**. The same obstruction applies on an entire interval of comparable length, so one cannot just replace logarithmic density by natural density here.

[Sources and status](sources.md) · [Cyclic digit proof](cyclic.md) · [Mixed estimate](mixed.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1382)
