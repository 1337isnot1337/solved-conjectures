# An infinite convex Sidon sequence with near-cubic growth

[Problem and status](README.md) · [Sources and related bounds](sequence-review.md)

**Theorem.** For each fixed $`\epsilon>0`$ there are strictly increasing positive integers $`a_1,a_2,\ldots`$ with pairwise distinct sums over all nonempty finite intervals of indices, and

```math
a_n\sim 3n^2(\log_2 n)^{2+\epsilon}.
```

Equivalently their partial sums, including zero, form a strictly convex Sidon sequence. The growth estimate holds along the entire sequence. The construction uses free choices of the terms. It gives no upper bound on the sequence that makes the least admissible choice at each step.

## How a collision would look

Fix a real $`c>1`$. For positive integers $`b`$ let

```math
e_b=b+\lceil c\log_2 b\rceil,\qquad M_b=2^{e_b}.
```

An index $`i`$ is in band $`b`$ when $`2^b\le i\lt 2^{b+1}`$. We construct integer marks $`B_i`$ starting at a sufficiently large index. Use a single odd 2-adic integer $`u`$. Only its compatible residues modulo powers of two are needed. Write $`[x]_m`$ for the representative in $`[0,m)`$.

Call a mark at index $`i`$ in band $`b`$ good if

```math
uB_i\equiv i\pmod{M_b},\qquad
[uB_i-i]_{M_t}\notin (0,2^{t+1})\quad\text{for every integer }t\ge b.
```

Zero is allowed. Suppose the marks are good and their gaps are positive and strictly increasing. If two different intervals have equal sum, cancel their intersection. Neither can contain the other. This produces

```math
B_j-B_i=B_l-B_k,\qquad i\lt j\le k\lt l.
```

The earlier interval has more terms, so $`h=(j-i)-(l-k)`$ satisfies $`0\lt h\lt j`$. Take $`t`$ to be the band of $`j`$. The three marks with indices at least $`j`$ satisfy the linear congruence modulo $`M_t`$, by nesting. Rearranging the equality gives

```math
uB_i-i\equiv j+k-l-i=h\pmod{M_t}.
```

For large bands $`M_t>2^{t+1}>h`$, contradicting goodness at $`i`$. This argument also treats adjacent intervals with $`j=k`$.

## Finding good marks

Choose the binary digits of $`u`$ above its last digit independently and uniformly, with last digit one. Choose $`0\lt\rho\lt 1-1/c`$ and a positive integer $`K`$ with $`\rho(K-4)>2`$. Set $`T_b=Kb`$. At each index $`i`$ in band $`b`$, take the first $`T_b`$ integers $`B`$ at or above a prescribed deterministic real number $`F(i)`$ satisfying $`uB\equiv i\pmod{M_b}`$. They are spaced by $`M_b`$ and depend only on the lowest $`e_b`$ bits.

We prove that almost surely every sufficiently large index has a good candidate. There are two difficulties. A single scale could exclude many candidates, and many scales could exclude different candidates. We bound these effects separately.

### Extra exclusions at the same scale

For fixed $`i`$, let $`N_t`$ count the candidates excluded by the open interval at scale $`t\ge b`$. For $`t\lt e_b`$ we have $`N_t=0`$, since the residual is a multiple of $`M_b\ge 2^{t+1}`$. For $`t\ge e_b`$, put $`m=e_t-e_b`$. If two excluded candidates are $`d`$ steps apart, subtraction of their residuals gives

```math
\left\|\frac{du}{2^m}\right\|_{\mathbb R/\mathbb Z}
\lt 2^{t+1-e_t}\le 2t^{-c}.
```

The notation means distance to an integer, using any integer representative of $`u`$ modulo $`2^m`$. Here $`1\le d\lt T_b`$, and $`2^m\ge t^c>T_b`$ for large $`b`$. The distance is therefore nonzero. Taking the smallest excluded candidate and comparing it with all the others produces $`(N_t-1)_+`$ different values of $`d`$.

For each dyadic $`H`$, count pairs of positive integers $`(m,d)`$ with $`d\le 2KH`$ and

```math
0\lt\left\|\frac{du}{2^m}\right\|_{\mathbb R/\mathbb Z}
\lt 2^{c+1}\max(H,m)^{-c}.
```

Call this random count $`Z_H`$. If $`H\le b\lt 2H`$, every pair above from the exclusions is counted, since $`t\ge b`$ and $`m\le e_t\le 2t`$ for large $`t`$. For fixed $`b`$, different $`t`$ give different $`m`$. Thus, simultaneously for every index in these bands,

```math
\sum_{t\ge b}(N_t-1)_+\le Z_H .
```

If $`2^m\mid d`$, the pair is never counted. Otherwise the fractional part of $`du/2^m`$ is uniform on odd numerators over denominator $`2^{m-v_2(d)}`$. The proportion within distance $`\eta`$ of an integer is at most $`4\eta`$, by counting the positive numerators at either end. Consequently

```math
\mathbb E Z_H\ll_{c,K} H\sum_{m\ge1}\max(H,m)^{-c}
\ll_{c,K}H^{2-c}.
```

By Markov's inequality the probabilities of $`Z_H\ge H`$ are summable over powers of two. Almost surely, for all sufficiently large $`b`$ and every index in band $`b`$, fewer than $`b`$ extra exclusions occur over all scales.

### The number of late scales that exclude anything

Fix $`i`$ in band $`b`$ and set $`v=v_2(i)\le b`$. All its candidates have valuation $`v`$ because $`e_b>b`$. For $`t\ge 3b`$ use the interval of bit positions

```math
I_t=[t+1-v,e_t-v)\cap\mathbb Z,\qquad L_t=|I_t|=\lceil c\log_2 t\rceil-1.
```

Position zero denotes the units bit. Given all bits strictly below this interval, the candidates are fixed, since $`t+1-v\ge 2b+1\ge e_b`$ for large $`b`$. For any one candidate $`B`$, varying these $`L_t`$ bits permutes the corresponding top $`L_t`$ bits of $`[uB-i]_{M_t}`$. Indeed the varying part is $`2^{t+1}`$ times an arbitrary residue modulo $`2^{L_t}`$ multiplied by the odd integer $`B/2^v`$. The low part is fixed, including any carry from it. An exclusion requires all those top bits to vanish. Hence the conditional probability of $`N_t>0`$ is at most $`T_b2^{-L_t}`$.

For any fixed finite collection of pairwise disjoint $`I_t`$, exposing bits in increasing order gives the product of these upper bounds as a bound on the probability that all those scales exclude a candidate. No independence across overlapping intervals is assumed.

If at least $`R`$ late scales exclude a candidate, take any $`R`$ of them. Select the interval with greatest right endpoint and discard all intervals meeting it. Repeat until none remain. The selected intervals are pairwise disjoint and their total length is at least $`R`$. Indeed the last occupied bit of every discarded interval belongs to the interval that removed it, and all last bits are distinct.

A union bound over finite disjoint selections, then an enlargement of the sum to all finite selections, gives

```math
\Pr\big(\#\{t\ge 3b:N_t>0\}\ge R\big)
\le 2^{-\rho R}
\prod_{t\ge3b}\big(1+T_b 2^{-(1-\rho)L_t}\big)
\le 2^{-\rho R}
\exp\big(O_{c,K,\rho}(b^{2-c(1-\rho)})\big).
```

Here $`c(1-\rho)>1`$, so the exponent in the exponential is $`o(b)`$. Take $`R=(K-4)b`$. Even after a union bound over the $`2^b`$ indices in this band, the probabilities are summable in $`b`$. Almost surely all sufficiently large bands have fewer than $`R`$ such late scales at every index.

### Combining the bounds

Fix an outcome satisfying both almost-sure conclusions. At any sufficiently large index, fewer than $`3b`$ early scales can each account for one exclusion, fewer than $`(K-4)b`$ late scales can each account for one, and the total excess over those first exclusions is less than $`b`$. Thus $`\sum_{t\ge b}N_t\lt Kb`$. At least one candidate survives. Selecting one at every such index gives

```math
0\le B_i-F(i)\lt T_b M_b=O_{c,K}(i(\log_2 i)^{c+1}).
```

The bound applies to any fixed deterministic target function. The starting index may depend on the chosen outcome.

## Strict convexity and asymptotics

To make the rounding error small compared with the curvature, apply the argument with $`c=1+\epsilon/2`$, and prescribe $`F(x)=x^3(\log_2 x)^{2+\epsilon}`$. The error is $`o(i(\log_2 i)^{2+\epsilon})`$. The first and second forward differences of $`F`$ are respectively asymptotic to $`3i^2(\log_2 i)^{2+\epsilon}`$ and $`6i(\log_2 i)^{2+\epsilon}`$, by integrating the first and second derivatives over unit intervals. Both equivalents persist after rounding. The marks therefore have positive strictly increasing gaps from some index $`i_0`$ onward.

Take $`a_n=B_{i_0+n}-B_{i_0+n-1}`$ for $`n\ge1`$. The initial collision argument gives the theorem. Subtracting $`B_{i_0}`$ from all retained marks puts the first mark at zero and preserves every difference. Distinct positive differences are equivalent to the Sidon property, including sums with a repeated summand.

## Prescribing the beginning

One may start with any finite strictly increasing list already having distinct consecutive sums, in particular the singleton 1. Let $`Q`$ exceed the sum of that list. Use the proof with target $`F/Q`$, take a sufficiently late tail so that its first gap times $`Q`$ exceeds the last prescribed term, and append the gaps multiplied by $`Q`$. Scaling restores the stated asymptotic. Sums lying in the tail have residue zero modulo $`Q`$. Any other interval has residue equal to a nonempty interval sum of the prescribed prefix. That residue uniquely identifies its prefix part. The remaining tail contribution, if any, is a sum starting at the first tail term and strictly increases with its length. This proves distinctness for the entire extension.
