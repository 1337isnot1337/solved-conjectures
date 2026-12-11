# A bound for clustered high counts

This is the probabilistic step of the [short-interval construction](PROOF.md). It is useful when many tests may consult the same random variable but few tests can succeed on that variable at the same time.

## Lemma

Let $`M`$ be sufficiently large, $`u\ge1`$, and let the finite random variables $`Z_q`$ be mutually independent. There are at most $`M^3`$ specified lists of targets, each with at most $`\exp(u)`$ distinct members. For a target $`n`$ the count is

```math
R_n=\sum_q Y_{qn}(Z_q),\qquad 0\le Y_{qn}\le B,
```

where the summands are integers and $`\mathbb E R_n\le B u`$. Suppose for each list, row $`q`$ and value of $`Z_q`$, at most $`B`$ targets in that list have $`Y_{qn}>0`$. The same row variables may be used with different tests on different lists.

For an integer constant $`B\ge1`$ there are $`K,C`$ depending only on $`B`$ such that some single outcome satisfies, on every list $`I`$,

```math
\sum_{\substack{n\in I\\R_n>K u}}R_n\log(R_n/u)\le C\log M.
```

## Proof

Call $`q`$ a success at $`n`$ if $`Y_{qn}>0`$ and put $`p_{qn}=\Pr(Y_{qn}>0)`$. Then $`\sum_q p_{qn}\le B u`$. For any ordered list of distinct targets $`n_1,\ldots,n_j`$ and integers $`s_i\ge1`$, the probability that one can select **pairwise disjoint** sets of $`s_i`$ successful rows at the targets is at most

```math
\prod_{i=1}^j \frac{(B u)^{s_i}}{s_i!}
\le\prod_{i=1}^j (e B u/s_i)^{s_i}.
```

In fact, for any specified disjoint sets the probability factors over all their rows. Sum these products and drop the disjointness restriction only after factoring. The sum over sets of a given size is bounded by the corresponding power sum of probabilities divided by the factorial, by expanding $`(\sum_q p_{qn})^s`$.

Take a fixed $`D`$ so large that for $`s\ge D u`$,

```math
(e B u/s)^s\le \exp(-s\log(s/u)/2),
\qquad
\exp(u)\sum_{s\ge D u}\exp(-s\log(s/u)/4)\le 1/2.
```

For example choose $`D\ge\max((e B)^2,e^8)`$ and compare the sum with a geometric series. For one list the probability of any such disjoint selections with all $`s_i\ge D u`$ and

```math
\sum_i s_i\log(s_i/u)>20\log M
```

is at most $`M^{-5}\sum_{j\ge1}2^{-j}=M^{-5}`$. Half of the exponent pays for the weight threshold. The rest sums over the integers $`s_i`$ and at most $`\exp(u)`$ choices per target. A union bound gives an outcome with no such selection on any list.

Fix this outcome and a list. Give all successful incidences at a given row different colors from $`1,\ldots,B`$. This can be done afresh for each list. For each target with $`R_n>K u`$, retain one most frequent color there and take all its $`s_n`$ rows. Since a row contributes at most $`B`$ to the count, we have $`s_n\ge R_n/B^2`$. Choose $`K\ge\max(B^2 D,B^4)`$. Then $`s_n\ge D u`$ and $`\log(s_n/u)\ge\frac12\log(R_n/u)`$.

The retained sets for targets of any one color are disjoint. The outcome thus bounds their combined $`s_n\log(s_n/u)`$ by $`20\log M`$. Summing over the colors proves the lemma with $`C=40 B^3`$.

The color assignment uses the realized outcomes. There is no conditioning on that assignment in the probability bound, which already excludes **all** heavy disjoint selections.
