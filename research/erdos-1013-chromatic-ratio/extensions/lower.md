# A lower bound on the auxiliary order

[Theorem and definitions](README.md) · [Upper bound](construction.md)

We prove that the exponent loss in the order of the auxiliary graph cannot be removed when the number of allowed misses is linear in $`r`$. Use the parameter range of (1), including $`Q\ge2Cr`$. Suppose $`D`$ is triangle-free of order

```math
 m\le kr\, k^{\delta/(1024C)}.
```

For **any** indexed family of $`Q`$ independent tests we construct a proper coloring from $`[k]`$ with fewer than $`r`$ labels missing fewer than $`Cr`$ tests.

We can assume $`m\ge1`$. The graph has a proper coloring with $`b\le 2\sqrt m+2`$ labels. Indeed, while some vertex has degree at least $`\sqrt m`$ remove its independent neighborhood as a color class. Greedily color what remains. In particular $`b=O(k^{1-\delta/2+\delta/(2048C)})`$.

Give a vertex weight $`p`$ equal to the fraction of tests containing it. Split the vertices into those of weight at most

```math
 p_0=\frac{\delta\log k}{64Cr}
```

and those of larger weight. The two parts use disjoint sets of colors.

## Low weights

Use $`\lfloor k/2\rfloor`$ labels, assigning disjoint blocks as evenly as possible to the $`b`$ color classes of the preliminary coloring. Each vertex has at least $`k^{\delta/3}`$ labels in its block for large $`k`$. Independently for each label choose $`Cr`$ distinct uniform test indices to be missed. A label is available at a vertex when none of those tests contains it. At a vertex of weight at most $`p_0`$ this has probability at least

```math
 (1-2p_0)^{Cr}\ge\exp(-4p_0Cr)=k^{-\delta/16}.
```

Indeed at least half the tests remain at every draw without replacement, and $`p_0=o(1)`$. The chance of having no available label in the block is at most $`\exp(-k^{\delta/3-\delta/16})`$. A union bound over $`m`$ vertices suffices. Color each low-weight vertex by a permitted label in its block. These labels all miss the prescribed tests.

## High weights

Make $`a=\lfloor r/4\rfloor`$ independent uniform test choices with replacement. Give the previously uncolored high-weight vertices in each chosen test one fresh label. These classes are independent. The expected number left is at most

```math
 m e^{-ap_0}\le m k^{-\delta/(320C)},
```

using $`a\ge r/5`$. Also the probability of leaving any vertex of weight over $`1/2`$ is at most $`m2^{-a}=o(1)`$. By Markov's inequality we can leave no such vertex and have at most $`2m k^{-\delta/(320C)}`$ vertices left.

Use up to $`a`$ more fresh labels by repeatedly taking a test containing as many still uncolored vertices as possible. The maximum remaining test size cannot increase. Thus at the end every test contains at most $`2m k^{-\delta/(320C)}/a`$ uncolored vertices. By averaging over tests the sum $`P`$ of the remaining weights satisfies

```math
 P\le\frac{2m}{a} k^{-\delta/(320C)}
 \le 10k\,k^{-(1/320-1/1024)\delta/C}=o(k).
```

Here $`(\log k)/C\to\infty`$ holds uniformly in the allowed range.

Within each of the $`b`$ preliminary color classes, split the remaining vertices greedily into groups of total weight at most $`1/2`$, opening a new group only if the next vertex would exceed the limit. Each vertex fits by itself. Consecutive groups have combined weight over $`1/2`$, so this uses at most $`b+4P=o(k)`$ additional labels. The tests containing some vertex of a group constitute at most half of all tests by the sum bound. Each group label therefore misses at least $`Q/2\ge Cr`$ tests.

Altogether we used at most $`\lfloor k/2\rfloor+2a+o(k)\le k`$ labels. The only ones that might miss fewer than $`Cr`$ tests are the at most $`2a\lt r`$ labels given to individual tests. Unused labels miss every test. This proves the claimed lower bound.
