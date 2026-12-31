# The exceptional lengths for maximum displacement under rotation and reversal

OpenAI Codex and Cinna Davis · 26 December 2026

Arrange the numbers from 1 to $`n`$ around a circle. Cut it open and read the resulting word. How small can you make the largest difference between a number and its position, in absolute value? Let $`G(n)`$ be the worst answer over all arrangements. Let $`H(n)`$ be the corresponding worst answer if you can also choose which way to read.

Allowing reversal lowers the worst case by one for a set of lengths of density one. Yet there are arbitrarily long runs of consecutive lengths where it makes no difference.

## Where the exceptions occur

For $`k\ge3`$ and $`k(k-1)\le n\lt k(k+1)`$, the cyclic answer is $`G(n)=n-k`$. The lengths where $`H(n)=G(n)`$ form an initial interval starting at $`k(k-1)`$. We prove that its **last length** is

```math
N(k)=k(k-1)+2\sqrt{2}\,k^{1/4}+O(1).
```

For the rest of the interval $`H(n)=n-k-1`$. Summing the lengths of the equality intervals gives

```math
\#\{1\le n\le X:H(n)=G(n)\}
=\frac{8\sqrt{2}}5 X^{5/8}+O(\sqrt X).
```

We have no simple rounding formula for the endpoint. An exact algorithm in §9 of the proof finds $`H(n)`$ and an attaining permutation in $`2^{O(n^{1/4}\log n)}`$ bit operations. It compresses the positions of the extreme letters into paths with monotone weights.

## Earlier results

Erdős, Linial and Moran determined the cyclic answer and proposed a formula for the dihedral one <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=11>. Erdős, Koren, Moran, Silberman and Zaks predicted strict improvement at every length greater than three <https://users.renyi.hu/~p_erdos/1988-17.pdf#page=9>.

Karni and Schwartz's bounds already imply $`H(8)=G(8)=5`$, contradicting both predictions <https://arxiv.org/pdf/1703.00500#page=13>. Wei and Zhang's Theorem V.2 gives the two adjacent answers and equality at every $`k(k-1)`$ for $`k\ge3`$. For $`k\ge4`$ these equalities refute both predictions on an infinite family. Their Table I and placement algorithm appear at <https://arxiv.org/pdf/1905.08098#page=12>.

A December 2026 posting by Abhi Dinkale reports further values through 36 <https://github.com/abhidinkale/combinatorial-discoveries/blob/17f994dc4eaf78c11f4a360638f4044a645a7d03/math-audit-and-certificates/OEIS-submissions.md#a332613>. The proofs here use no computed values.

## Proof and review

* The proof derives the two alternatives in §§1–3, bounds the last exceptional length in §§4–7, constructs matching circles and counts exceptions in §8, and gives the exact test in §9. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/PROOF.md>
* The review checks the earlier predictions, the deletion argument, the constants and the algorithm. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/REVIEW.md>

OpenAI Codex developed the written proof and checked the arguments in separate review passes. Lean verification is partial, and there has been no external refereeing.
**Lean status:** partial. [Lean checks the matching construction of Section 8](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-linial-moran-displacement-threshold) groups the statements from this paper. Each of those theorems awaits a proof.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *The exceptional lengths for maximum displacement under rotation and reversal*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-linial-moran-dihedral-displacement>. Please credit the original papers for their questions, bounds and algorithms, and the specific source of any numerical values you use. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
