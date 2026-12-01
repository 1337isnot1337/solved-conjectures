# Return gaps near the length of the full list

**Partial theorem.** Let $`2\le T<X/2`$ and consider the factorials from $`0!`$ to $`(p-1)!`$ for primes $`X<p\le2X`$. The mean number of equal pairs at gaps at least $`p-1-T`$, other than the two universal pairs described below, is

```math
O\!\left(\frac{T^3\log(2T)}{X}\right).
```

For each $`\varepsilon>0`$, outside a set of primes of relative density zero the only two equal pairs at gaps at least $`p-1-p^{1/3-\varepsilon}`$ are the pairs of $`0!`$ and $`1!`$ with $`(p-2)!`$. For every individual prime the same exclusion holds for all integers $`T`$ with $`T!+1<p`$ in the specified range.

## Complementary indices

Write the indices as $`a`$ and $`p-1-b`$, with $`a,b\ge0`$ and $`a+b=t\le T`$. The gap is $`p-1-t`$. Wilson's theorem gives the exact criterion

```math
a!\equiv(p-1-b)!\pmod p
\quad\Longleftrightarrow\quad
a!\,b!\equiv(-1)^{b+1}\pmod p.
```

The integer $`M_{a,b}=a!b!-(-1)^{b+1}`$ is zero precisely at $`(a,b)=(0,1),(1,1)`$. Those are the two universal pairs. For all other pairs it is positive, at most $`t!+1`$, and the primes giving that collision divide $`M_{a,b}`$. This proves the individual-prime assertion.

For fixed $`t`$ there are $`t+1`$ ordered choices, each with logarithm at most $`O(t\log(2t))`$ when $`t\ge1`$. The $`t=0`$ term is harmless. Counting divisors in the dyadic prime interval and normalizing by the number of its primes shows that the mean number of nonuniversal pairs at this individual gap is $`O((1+t)^2\log(2+t)/X)`$. Summing and applying Markov gives both assertions. The density-one statement follows on taking $`T`$ large enough to cover the upper endpoint of each dyadic interval.

## Relation to the open limit

A full [first-return count](first-return-means.md) records only the least later recurrence from each start. The pair from $`0!`$ to $`(p-2)!`$ is never a first return for large $`p`$, since $`1!=0!`$. The other universal pair is a first return from index 1 only if none of the intervening factorials equals 1. Counting both as first returns would give an incorrect boundary term.

In a model of $`p`$ independent draws from $`p`$ classes, the expected count of first returns at gap $`h`$ is $`(1-h/p)(1-1/p)^{h-1}`$: there are $`p-h`$ starts, the last value must match, and the $`h-1`$ intervening ones must differ. This predicts the normalized profile $`(1-t)e^{-t}`$ and its integral $`1/e`$ on $`0\le t\le1`$. The short-gap theorem estimates the mean at the left endpoint and Wilson's identity bounds repeats near the right endpoint. Both leave the interior range of proportional gaps open for the factorial sequence.
