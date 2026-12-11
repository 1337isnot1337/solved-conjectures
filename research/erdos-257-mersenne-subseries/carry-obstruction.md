# A sharp limit on using independent divisor counts

**Unconditional partial result for [Erdős 257](https://www.erdosproblems.com/257).** Fix the first $`N`$ support bits $`a_d\in\{0,1\}`$ for $`2\le d\le N`$, including $`a_2=a_3=1`$. In any interval of integers $`[q,e]`$ with
$`q>\max(16,N^2)`$, even the exact ranges of the individual proper-divisor counts do not suffice to pin the incoming carry uniformly. This holds for every terminal cap $`C\ge2`$ and every length. The obstruction permits $`N`$ to grow with $`q`$.

Taking the prefix $`a_2=a_3=1`$ gives the same obstruction for the wider ranges $`[0,\tau(i)-2]`$ without a prefix. Thus **no depth** $`k\ge16`$ is uniformly cap-certified in the sense of [C. M. Hong, `9.4](https://doi.org/10.5281/zenodo.23287959). Proposition 9.4 there gives a necessary prime-pair condition. This rules out uniform certification even in intervals containing such prime pairs. In the half-sum question the two fixed bits are necessary. Omitting the term at 2 leaves at most $`\sum_{n\ge3}2^{-n}/(1-2^{-3})=2/7`$. After taking it, omitting the term at 3 leaves at most $`2/15<1/6`$ for the remaining $`1/6`$.

The qualifier *independent* matters. The certificate of ambiguity can use different continuations of the same prefix at different indices. It gives no stall for the actual algorithm and no resolution of the rationality question.

## The interval calculation

Write $`L_i`$ and $`U_i`$ for the minimum and maximum of

```math
S_i=\sum_{d\mid i,\ 1\lt d\lt i}a_d
```

over continuations. Every integer between them is individually possible. For a particular list $`s_i\in[L_i,U_i]`$, a window of length $`h=e-q+1`$ is saturated precisely when

```math
\sum_{i=q}^e 2^{e-i}s_i+t\equiv0\pmod{2^h}
\quad\text{for some }1\le t\le C.
```

Indeed, adding the unknown carry from zero up to $`C`$ then moves the quotient across an integer. This is Hong's pinning test, Lemma 3.3.

For a suffix starting at $`b`$ of length $`l=e-b+1`$, put

```math
F_b(V)=\sum_{j=1}^l 2^{-j}V_{b+j-1}.
```

There exists a saturated list if and only if for **every** nonempty suffix the interval

```math
[\,F_b(L)+2^{-l},\ F_b(U)+C\,2^{-l}\,]
```

contains an integer. To see this, start with the consecutive integers from 1 through $`C`$. At position $`i`$ replace the current set by all integer values of $`(s_i+t)/2`$ as $`t`$ ranges over this set. This lists all reachable suffix quotients, since evenness is required before proceeding. Until the first empty step the new integers are consecutive, and the endpoints are the ceiling and floor of the displayed bounds. Indeed adding an integer and halving commutes with a nested ceiling followed by a ceiling, and likewise for floors. This proves both implications and extends the zero-lower-bound recursion in Hong's Lemma 3.4.

## A six-position test

For $`i\ge q`$, every selected divisor $`d\le N`$ counted in $`L_i`$ has a distinct free complement $`i/d>N`$. Thus $`U_i\ge2L_i`$. If $`F_b(L)\ge1`$, the suffix interval has length at least one. Otherwise the lower endpoint is at most one, since $`F_b(L)`$ is an integer multiple of $`2^{-l}`$.

It remains to show the upper endpoint is always at least one. The divisors 2 and 3 and their complements can all be used when present. So can the complement of 4, which is distinct from them and exceeds $`N`$ since $`i>\max(16,N^2)`$. Therefore

```math
U_i\ge 2[2\mid i]+2[3\mid i]+[4\mid i].
```

The $`m`$-th multiple of $`d`$ in the suffix occurs no later than position $`md`$, counting from one. Consequently, with $`b_2=b_3=2`$ and $`b_4=1`$,

```math
F_b(U)\ge H_l=\sum_{d=2}^4 b_d\sum_{1\le m\le l/d}2^{-md}.
```

For $`l=1,\ldots,6`$ these lower bounds are $`0,1/2,3/4,15/16,15/16,1`$. The first five reach at least one upon adding $`2^{1-l}`$, and the bound is nondecreasing thereafter. Every suffix passes the test, proving the obstruction.

## Boundary for the maximum possible tail

Put $`\lambda=\sum_{d\ge2}(2^d-1)^{-1}`$ and $`s=\sum_{d=2}^N a_d/(2^d-1)`$. For a fixed prefix write $`E`$ for the set of excluded indices among $`2,\ldots,N`$. The following lower bound on the *upper* endpoint also applies when the prefix is empty.

```math
\liminf_{q\to\infty}\sum_{j\ge1}2^{-j}U_{q+j-1}\ \ge\ 2\lambda-\sum_{d\in E}\frac1{2^d-1}=\lambda+s+\sum_{d>N}\frac1{2^d-1}.
```

For any fixed $`H\ge N`$ and $`q>H^2`$, use all free complements to divisors $`2\le d\le H`$, and separately all the small divisors through $`H`$ outside $`E`$. Summing the same geometric series gives the lower bound with $`\lambda`$ truncated at $`H`$. Let $`H`$ grow. The inequality concerns a maximum, achieved by taking all unfixed bits equal to one. For example a long zero prefix has lower bound tending to $`\lambda<1`$, while the forced half-sum prefix has lower bound at least $`\lambda+1/3+1/7>1`$.

**Rigidity at the lower bound.** If a sequence of starts tends to infinity and the upper tails tend to this lower bound, then for each fixed positive integer $`J`$, eventually all the numbers

```math
1+(q-1)/j,\qquad 1\le j\le J,
```

are integers and prime. To prove this, first fix any $`d\ge2`$. Unless $`q\equiv1\pmod d`$, the first multiple occurs strictly before position $`d`$. The contribution from complements of $`d`$ alone then exceeds the geometric-series minimum by at least $`1/(2^d-1)`$. In the lower bound take $`H\ge d`$ so large that the uncounted tail of the lower bound is less than half this gain. This shows eventual congruence for every fixed $`d`$.

For fixed $`j`$ take $`H>\max(N,j)`$ with the uncounted tail less than $`2^{-j}`$. Eventually $`q-1`$ is divisible by $`j^2`$ and by every number through $`H`$. Thus $`m=1+(q-1)/j`$ is coprime to $`j`$. If composite, it has a prime factor $`p\le\sqrt m`$. This factor exceeds $`H`$, since otherwise $`p\mid q-1`$ and $`p\mid q+j-1`$ would imply $`p\mid j`$. Also $`p`$ is smaller than every complement to a divisor through $`H`$ for sufficiently large $`q`$. It gives an additional contribution $`2^{-j}`$ at the $`j`$-th position, a contradiction. Intersect the finitely many eventual conditions for $`j\le J`$.

A [conditional upper bound](prime-tuples.md#a-conditional-sharpness-statement) attains this limit. The rigidity argument alone gives no bound for the cumulative contribution beyond any fixed list of shifts.

**Checks.** The associated [exact script](check_prime_tuples.py) compares the suffix test with direct enumeration, checks the short bounds, and tests the complementary-divisor counts across prefixes. Codex derived this argument in Cinna Davis's research session. It has not had independent review.
