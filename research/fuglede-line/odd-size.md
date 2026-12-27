# When the order has only one partly occupied odd prime

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037#issuecomment-8109495844>

Suppose a cyclic group has order

```math
N=2^a p^n s R,
```

where $`p`$ is an odd prime, $`s,R`$ are odd positive integers and $`p,s,R`$ are pairwise coprime. Let $`A,B`$ be a complex spectral pair of **odd** size $`m`$. Suppose $`s\mid m`$ and $`\gcd(R,m)=1`$. Neither $`m\mid N`$ nor any size comparison between the primes is assumed.

**Consequences.** Put $`v=v_p(m)`$. Then $`0\le v\le n`$, $`m=p^v s`$, and projection onto the group of order $`p^n s`$ is injective on both sides and preserves complex spectrality. All partners of $`B`$ have a common tiling complement in the original group. In addition, when $`R`$ is a power of a single prime, the projection that removes only the $`2`$-part preserves complex spectrality as well.

In particular the tiling assertion applies to every odd spectral size in order $`2^a p^n t`$ with $`t`$ odd, square-free and coprime to $`p`$. Indeed take $`s=\gcd(t,m)`$ and $`R=t/s`$. The assertion about removing only the $`2`$-part requires its separate hypothesis on $`R`$.

## Cardinality and complement

First project away $`R`$. Removal of absent odd primary factors is known, for instance from the reductions described at <https://doi.org/10.5281/zenodo.22096733> and <https://arxiv.org/abs/2610.02218>. It also follows from the odd-prime determinant bound in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/dyadic.md>. At a prime $`r`$ not dividing $`m`$ the bound forces every active multiplicity to be zero. The scalar sectors then allow removal of every phase at that prime. Explicitly, in each layer replace the local Fourier matrix by the all-ones matrix and cancel the remaining prefix phases, as in the determinant construction. Each operator on the commuting sectors is multiplication by a unit phase, so their product preserves unitarity. Equal rows or columns after projection are impossible.

In the reduced order $`2^a p^n s`$, sections 1 and 2 of the dyadic note and the first two inequalities in its leaf count give

```math
m\log_p(m/s) \ \le\ \sum_{x\in A} b(x)
\ \le\ p\sum_g d_g\ \le\ m v.
```

These bounds do not use $`m=p^v s`$. We obtain $`m\le p^v s`$. The opposite inequality holds since $`s\mid m`$ and $`\gcd(p,s)=1`$. Reduction in characteristic two gives injectivity into the group of order $`p^n s`$, so $`v\le n`$. Now the dyadic projection theorem applies and gives the claimed complex spectral pair and common complement. The inverse image of the latter complement under the quotient by the removed factor works in the original group. For every target element first represent its projection uniquely, lift the summand from $`A`$ uniquely, then take the difference.

## Keeping one omitted odd prime power

Take $`R=r^e`$, $`e>0`$, with $`r`$ an odd prime. Use the preceding projection to $`p^n s`$ to index the original sets. In particular the $`r`$ coordinates are functions of these indices. For $`1\le j\le e`$, color rows by their residues modulo $`r^{e-j+1}`$ and partition columns into their residues modulo $`r^j`$.

For two rows of different colors their original restricted inner product vanishes on each such column class. Indeed the row difference in the $`r`$-coordinate has order $`r^k`$ for $`k\ge j`$. At the layer comparing row depth $`e-k+1`$ and column depth $`k`$, zero active multiplicity gives commutation of these two partitions. To see the global commutation, restrict to the common parent of the two rows and each column parent of depth $`k-1`$. The off-diagonal block between their two distinct row children is zero for each column child. Sum over classes to return to depth $`j`$.

In particular, on every column class of depth $`k`$ the $`r`$-phase of the row ratio is constant and may be removed. Summing the resulting zeros back to depth $`j`$ shows that the same restricted inner products vanish in the matrix with $`R`$ removed. All these assertions survive the independent primitive substitutions on the $`p`$-factor, by Galois conjugacy. Reduction modulo two now removes the $`2`$-phase. We have precisely the hypotheses of the selector lemma at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/lifting.md>, applied to each row color indicator and each column class. Thus these restricted zeros hold **over the complex numbers** after deleting both factors.

For two rows with distinct $`r`$ coordinates, choose $`j=k`$ again. On each column class of depth $`k`$ reinserting the $`r`$ coordinate multiplies the inner product by a constant, so the sum is zero. For rows with identical $`r`$ coordinates there is no change. The projected matrix has orthogonal rows, proving the final assertion.

This leaves open the general cyclic problem, including cases with two odd primes whose exponents are both positive and smaller in the size than in the order.
