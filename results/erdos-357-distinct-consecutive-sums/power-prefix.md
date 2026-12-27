# Appending the construction after any finite prefix

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1349>

The [power lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/c4a56f7c150c7a3f3c3d67314a3d5106be860de2/research/erdos-357-distinct-consecutive-sums/power-bound.md) holds even if any fixed valid beginning is prescribed.

**Proposition.** Suppose a finite strictly increasing list of positive integers has all nonempty consecutive sums distinct. For some absolute $`c>0`$ and every sufficiently large $`N`$ depending on the list, one can append at least $`cN^{2/3}`$ new terms at most $`N`$, preserving both properties. In particular, there is an infinite extension with $`a_n=O(n^{3/2})`$ at infinitely many indices.

**Proof.** The old marks are the partial sums, including zero. Let $`H`$ be the largest one. Choose the primes $`d,p`$ as in the power lower bound, with $`p>100(H+1)`$. Use exactly the same rows and joins, except that the last row now ends in column $`\lfloor p/2\rfloor`$. Every row still retains all the columns between $`p/10`$ and $`p/4`$, and every retained column index satisfies $`0\le j\lt3p/5`$. Add $`b=\lfloor 7p/10\rfloor`$ to all retained marks and put them after the old marks.

The first new mark is $`b`$. Thus the gap $`b-H`$ exceeds all old gaps and is smaller than the first gap within the new block. Every difference between new marks exceeds $`H`$. This proves the required increase and preserves the bound $`N`$ on gaps.

For distinct positive differences it suffices to have unique unordered sums of two marks, allowing repetitions. This equivalence follows by moving one mark from each side of an equality to the other side. Within each part it holds by hypothesis or construction. Two old marks have sum at most $`2H\lt b`$, and equal sums with one old and one new mark on each side must be identical since every nonzero difference in the new block has magnitude greater than $`H`$.

It remains to exclude a sum of two new marks equal to a sum of one new mark and one old mark $`x`$. Each new mark is congruent to $`b+j`$ modulo $`2p`$. Hence
```math
 x\equiv b+j_1+j_2-j_3\pmod{2p}.
```
The right side lies strictly between $`p/10-1`$ and $`19p/10`$, whereas $`0\le x\le H\lt p/100`$. This is impossible.

There are still at least $`dp/10`$ new gaps. The prime choices in the power lower bound therefore yield the stated constant. Repeat at arbitrarily large scales, each time using the list so far as the prescribed beginning. At the last index $`n`$ of each extension, $`n\ge c N^{2/3}`$ and $`a_n\le N`$, as required.

There is no uniform estimate here for the intermediate indices of the infinite list. The [density and reciprocal-sum questions](https://www.erdosproblems.com/357) remain open.
