# A cyclic set with control against earlier summands

This is the low-digit part of a [partial result for Erdős 66](README.md). We use [Cilleruelo, Ruzsa and Vinuesa's plane calculation](cyclic.md) and adapt the prefix argument of [Asaka Astronage, *A thin asymptotic basis with sublogarithmic representation function*, v1, Lemmas 3.1–4.3](https://hexagonmath.org/pdf/2612.00888v1#page=3). We need a two-sided self-count, more points in the old set, and a large number of parabolas in the **first** plane. It matters that the last three planes still have few parabolas.

[MathLab, Theorem 4.1](https://hexagonmath.org/pdf/2612.01081v1#page=8) already uses the unequal-plane version of this method for sparse-prefix extension. The argument here includes a proof of the estimates with our parameters and spacer-dependent vertical shifts. See the [comparison](sources.md).

## Parameters and assertion

Let $`p`$ tend to infinity through primes. All logarithms are natural. Suppose $`\lambda\to\infty`$ with $`\lambda\le 2\log\log p`$. Put

```math
m=\lfloor(\log\lambda)^{1/200}\rfloor,\qquad s=m^2,\qquad
M=(ps)^{32},\qquad
K=\left\lfloor\frac{\sqrt{(\log M)/\lambda}}{m^{15}s^{16}}\right\rfloor.
```

We work for sufficiently large parameters. In particular $`K\ge m`$, and $`p`$ satisfies the hypotheses of the plane calculation for both sizes. Put $`k_1=K`$, $`k_i=m`$ for $`2\le i\le 16`$, $`Q=\prod_i k_i`$ and $`g=Q^2s^{32}\sim(\log M)/\lambda`$.

Let $`P`$ be any set of nonnegative integers below $`C M`$, of size at most $`C\sqrt{M\log M}`$, for a fixed constant $`C`$. There is a set $`S\subset[0,M)`$ of integers with

```math
|S|=(1-1/p)^{16}\sqrt{Mg},\qquad
r_{S\bmod M}(n)=(1+o(1))g,\qquad
\#\{(a,b)\in P\times S:a+b\equiv n\pmod M\}=o(\log M)
```

uniformly for all targets. Counts include ordered pairs and diagonals. The last count retains multiplicities of residues of $`P`$.

## Encoding

Write a residue, starting at the units end, with alternating radices $`p,s`$ repeated 32 times. Denote the two words by $`z\in V=\mathbb F_p^{32}`$ and $`c\in[0,s)^{32}`$. Fix a linear bijection $`G`$ of $`V`$ and write $`Gz`$ as sixteen planes $`(x_i,y_i)`$. Let $`\pi_j`$ project to the first $`j`$ planes. For $`i=1,\ldots,16`$ take a plane set $`E_i`$ of size $`k_i(p-1)`$ from [the plane calculation](cyclic.md). Thus its self-count vanishes at zero and is $`k_i^2+O(k_i^{3/2})`$ everywhere else.

Let $`\phi(c_i)=\lfloor c_i/m\rfloor^2`$. With arbitrary functions $`F_i`$ of the preceding transformed planes, include a residue in $`S`$ precisely when

```math
\big(x_i,y_i-F_i(\pi_{i-1}Gz)-\phi(c_i)\big)\in E_i
\qquad(1\le i\le 16).
```

Only the first sixteen spacer digits are used for the translations. Every spacer word is allowed. For each such word the number of choices is $`Q(p-1)^{16}`$, by proceeding in plane order. This proves the size assertion.

## Uniform self-count for every choice of the functions

Fix the output words $`a,h`$ of radices $`p,s`$ respectively. Fix the first spacer word $`c`$ and put $`c'_j=(h_j-c_j)\bmod s`$. The second summand must actually use $`(c'_j-\delta_j)\bmod s`$, where $`\delta_j\in\{0,1\}`$ is the carry out of the preceding radix-$`p`$ digit. Call the word regular when none of the $`c'_j`$ are multiples of $`m`$. At most $`32s^{32}/m`$ words are irregular.

For a regular word, the bucket of each partner digit is unchanged, and the carry out of that spacer is $`(c_j+c'_j-h_j)/s`$ independent of $`\delta_j`$. In particular the required sum of the two transformed vectors is a fixed $`v=G(a-\eta)`$, where the incoming carry vector $`\eta`$ starts with zero and uses the carries out of the first 31 spacers. Discard the outgoing carry at the top. Conversely, a field pair with this sum and the prescribed bucket translations gives exactly one cyclic pair. Recover its actual partner spacers in digit order. Each incoming carry agrees with the one used in the field sum, so the recovery is consistent even when $`G`$ mixes every coordinate.

For a given pair of prefixes, the number of next plane pairs is the self-count of $`E_i`$ at the corresponding plane of $`v`$ less both vertical translations. It is at most $`U_i=k_i^2+O(k_i^{3/2})`$, and at least $`D_i=k_i^2-O(k_i^{3/2})`$ except at the zero target. Here the constants can be fixed common to all planes with $`D_i>0`$. Even for an irregular word, guessing all $`\delta_j`$ fixes the translations from spacer digits and the incoming carries. Dropping consistency with the guess gives an upper bound $`2^{32}\prod_i U_i`$ for that word. These bounds imply the required upper estimate.

For the lower estimate, count all prefixes of pairs over regular words. At step $`i`$ the number of word and prefix choices leading to a zero plane target is at most

```math
2^{32}s^{31}\,4m\prod_{j < i}U_j.
```

Indeed, fix all spacer digits apart from $`c_i`$ and guess the incoming vector $`\eta`$. This fixes $`v`$. The preceding field conditions are now independent of $`c_i`$, so there are at most $`\prod_{j < i}U_j`$ pairs of preceding prefixes. For each pair, a zero target forces $`\phi(c_i)+\phi(c'_i)`$ to take a prescribed value. There are at most $`4m`$ choices by the quadratic argument of [the cyclic note](cyclic.md), since $`m < p`$. We may ignore consistency of the guess in this upper bound.

If $`T_i`$ counts surviving word and prefix pairs through plane $`i`$, then $`T_0\ge (1-32/m)s^{32}`$ and

```math
T_i\ge D_i\left(T_{i-1}-2^{32}s^{31}\,4m\prod_{j < i}U_j\right).
```

Dividing at each step by $`s^{32}\prod_{j\le i} k_j^2`$ proves $`T_{16}\ge (1-O(m^{-1/2}))g`$. This calculation keeps the order of quantifiers explicit. The functions will be chosen only for the mixed bound.

## Choice for the mixed bound

For the rest, drop the spacers from the residues of $`P`$ and let $`D`$ be the **set** of the resulting $`p`$-words. Each word arises from at most $`(\lceil C\rceil+1)s^{32}`$ integers in $`P`$. Fix a target, the new spacer word, and all carries into radix-$`p`$ digits. Then the possible transformed new vectors lie in $`G(v-D)`$ for some $`v\in V`$. An old integer determines at most one new residue. It will therefore suffice to bound the number of vectors in $`G(v-D)`$ satisfying the sixteen conditions, uniformly over all $`p^{32}s^{32}`$ choices of $`v`$ and the new spacer word. To recover the mixed count we multiply this bound by at most

```math
2^{32}(\lceil C\rceil+1)s^{64}.
```

### Prefix sizes

Take $`A=\lceil(C+1)s^{16}\sqrt{\log M}\rceil`$, so $`|D|\le Ap^{16}`$ and $`p>40A+38`$ eventually. Put $`B=40A`$. By Lemma 3.2 of [Astronage](https://hexagonmath.org/pdf/2612.00888v1#page=4) one $`G`$ works for all translates and reflections as follows. In $`G(v-D)`$, any fiber with the first four planes fixed has size at most $`Bp^8`$. A fiber at depth $`l`$ has size at most $`Bp^e`$ when $`e\ge 1`$ is integral and $`4l+3e\ge 48`$. At depth 13 it lies on an affine line.

For clarity, the estimates also follow by choosing a uniform linear endomorphism. The expected sum of squared deviations of depth-four fiber sizes from $`|D|/p^8`$ is at most $`Ap^{16}`$, by the collision probability $`p^{-8}`$ for distinct points. At each depth $`l`$ the expected count of ordered noncollinear triples in a common fiber is at most $`(Ap^{16})^3p^{-4l}`$, by independence on the two differences. The expected kernel size is at most 2. Sum these 19 quantities divided by their respective bounds. Some map satisfies every bound with multiplier 19 and is invertible since $`p>38`$. At depth four take the square root of the deviation bound and add the mean. A fiber of size $`u>2p`$ contributes at least $`u(u-1)(u-p)`$ triples, since a line has $`p`$ points. This implies the asserted size bounds, and at depth 13 the triple bound is below one. Translations and reflection preserve the conclusions.

### Shift choices

For each test (a fixed $`v`$ and spacer word) let $`N_l`$ count surviving points after $`l`$ planes. Take the first four functions identically zero. Since there are at most $`p^4\prod_{i\le 4} k_i`$ accepted prefixes,

```math
N_4\le C_4p^{12},\qquad C_4=B\prod_{i\le 4} k_i.
```

Proceed through the following blocks, as in the cited prefix argument. The third column gives the parent fiber exponent.

| Starting depth | Ending depth | Exponent |
| --- | --- | --- |
| 4 | 7 | 8 |
| 7 | 8 | 7 |
| 8 | 9 | 6 |
| 9 | 11 | 4 |
| 11 | 13 | 2 |

For a row $`l\to l+d`$, choose the next $`d`$ vertical shifts uniformly and independently for each depth-$`l`$ prefix. Use that vector of shifts for all continuations of that prefix. This is an allowed choice of the functions. For a single test the survivor count is a sum of independent nonnegative variables, one per starting prefix, bounded by $`b=Bp^e`$ each. Given $`N_l\le C_l p^{16-l}`$, the mean of this sum is at most

```math
\mu=C_l m^d p^{e+1},
```

because $`16-l-d=e+1`$ and a specified point passes each new condition with probability at most $`m/p`$. The fixed spacer translation does not affect this probability.

For such a sum $`Z`$ and $`u>0`$, convexity on $`[0,b]`$ and independence give

```math
\Pr(Z\ge z)\le \exp\left(\frac{(e^u-1)\mu-uz}{b}\right),
```

where the exponential base in $`e^u`$ is Euler's number. Use $`u=1`$ and $`z=(2C_l m^d+B)p^{e+1}`$. The failure probability is at most $`\exp(-p)`$, so some choice works for all tests at once. Fix it and set $`C_{l+d}=2C_l m^d+B`$. Thus $`C_{13}=O(B K m^{12})`$.

For the last three planes, again use independent vectors of shifts by depth-13 prefix. Each such prefix contributes at most $`2m`$ for **every** choice of its shifts. Indeed, along its affine line, take the first plane where the line varies. That projection is injective onto a line and meets each of the translated parabolas in at most two points. Empty and singleton fibers satisfy the same bound.

The total mean for a test is now at most

```math
C_{13}m^3=O(BQ)=O((\log M)/\sqrt\lambda).
```

Use $`b=2m`$, $`u=(\log\lambda)/4`$ and $`z=400m\log M/\log\lambda`$. The positive term in the exponent is $`O(\lambda^{-1/4}\log M/m)`$ and the negative term is $`-50\log M`$. The union bound over $`M`$ tests again gives a single choice. Restoring the multiplicities and the guesses, the mixed count is

```math
O_C\left(\frac{s^{64}m}{\log\lambda}\log M\right)=o(\log M),
```

since $`s^{64}m=m^{129}`$. This proves the assertion. In particular we have not used a bound with an unspecified dependence on a growing density parameter.
