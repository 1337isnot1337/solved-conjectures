# Erdős–Freud sumsets and quasi-Sidon sets

**Partial results.** Both extremal questions remain open. We count distinct integer sums of two elements, allowing repetitions.

**Lean status:** none. The proofs are written arguments with finite checks. Neither has received independent review.

## More sums below a cutoff

Let $`f(N)`$ be the largest number of sums at most $`N`$ obtainable from $`\lfloor\sqrt N\rfloor`$ integers in $`[1,N]`$. For [Erdős 819](https://www.erdosproblems.com/819) we obtain
```math
\liminf_{N\to\infty} f(N)/N\ge \frac{234915353489}{490776000000}=0.478661\ldots .
```
The [construction and proof](repeated-period.md) repeat part of a cyclic Sidon set before reflecting it. The gain over [Liu's 0.468951 bound](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos819.pdf) comes from a linear gain in the number of points for a quadratic cost in repeated sums. The upper constant from counting pairs is $`1/2`$.

## Nearly all sums, few differences

A set of size $`n`$ is quasi-Sidon in the asymptotic sense if only $`o(n^2)`$ sums are lost from the $`\binom{n+1}{2}`$ unordered pairs. [Erdős 840](https://www.erdosproblems.com/840) asks how large such sets can be in an interval. The [digit construction](few-differences.md) gives, for every sufficiently large $`N`$,
```math
A_N\subset[1,N],\qquad |A_N|=\lfloor\sqrt N\rfloor,\qquad
|A_N+A_N|\sim N/2,\qquad |A_N-A_N|=o(N).
```
Consequently almost every ordered pair contributes to the excess over any fixed allowance per difference, in aggregate. This disproves the [proposed triple-difference implication, note 726521](https://lefttosolve.com/api/desk/board?problem=Erdos840.erdos_840&since=726520). Each cutoff may use a different set. A [separate construction](infinite/README.md) gives a negative answer to [Cilleruelo's infinite sequence question](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf#page=2).

## Why the questions go together

A construction of quasi-Sidon sets of size $`(\sqrt2+o(1))\sqrt M`$ for all large $`M`$ would settle the leading term in 819. Take $`M=\lfloor N/2\rfloor`$ and adjust the set size by $`o(\sqrt N)`$. Conversely, attaining $`N/2-o(N)`$ in 819 forces both the total loss of unordered sums and the number of pairs summing above $`N`$ to be $`o(N)`$. In particular only $`o(\sqrt N)`$ elements can exceed $`N/2`$, since all their mutual sums are too large. Remove those elements and take $`N=2M`$. This gives a quasi-Sidon family at the stated size. This equivalence does not determine the maximum in 840 if it is larger.

## Evidence

[Sources, prior work and proof audit](REVIEW.md) · [Cyclic count checks](check.py) · [Digit checks](check_digits.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1366)
