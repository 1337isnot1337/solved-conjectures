# Arbitrarily slow growth of the block count in almost maximal sumsets

**Answer to Johnson's question.** Yes. Even an arbitrarily slowly growing number of intervals suffices. For every function $`f(n)\to\infty`$ there are integer sets $`A_n`$ of every sufficiently large size $`n`$ such that
```math
 |A_n+A_n|\sim n^2/2,\qquad b_1(A_n+A_n)\le f(n).
```
Here $`b_d(S)=|\{x\in S:x-d\notin S\}|`$ for a finite integer set $`S`$ and a positive integer $`d`$. In particular $`b_1`$ counts maximal intervals of consecutive integers. One can simultaneously require every such interval to have length at least $`n^2/f(n)`$ and put $`A_n`$ inside $`[1,(2+o(1))n^2]`$.

[Erdős, Sárközy and Sós, Problem 5 on p. 346](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18), asked how large the block count must be for nearly Sidon sets and suggested a quadratic bound. [Jamar Johnson, version 2](https://doi.org/10.5281/zenodo.24808802), proved uniform divergence, disproved the quadratic bound and constructed examples with at most $`n f(n)`$ blocks. His final question asks for $`Cn`$ with an absolute constant. He also proved this impossible for separated progression layers. We use his progressions at a coarser scale and allow sums of the new digits to pass between consecutive layers.

**What changes with a quantitative error?** [Johnson, Theorem 1 and discussion](https://zenodo.org/records/25173018/files/fourier-gap-v2.pdf#page=1) credits the construction here and treats a stronger assumption. If the deficit from the maximum sumset size is $`O(n^{2-\eta})`$ for a fixed $`\eta>0`$, one needs at least a constant times $`\log n/\log\log n`$ progressions, even with varying steps and a comparable number of edits. The construction here gives a deficit of $`o(n^2)`$ without a fixed power saving.

## The full statement

Write $`rA-sA`$ for sums with $`r`$ plus signs and $`s`$ minus signs, with repetitions allowed, and put $`0A=\{0\}`$. Fix $`h\ge 2`$. The following statements hold for nonnegative integers $`r,s`$ with $`r+s=h`$.

1. For any family with $`|A|=n\to\infty`$ and $`|rA-sA|\sim n^h/(r!s!)`$, the minimum of $`b_d(rA-sA)`$ over all positive $`d`$ tends to infinity.
2. Given any $`f(n)\to\infty`$, for all sufficiently large $`n`$ there is one set $`A_n`$ of $`n`$ positive integers for which **all** these choices of signs simultaneously satisfy
```math
 |rA_n-sA_n|\sim \frac{n^h}{r!s!},\qquad
 b_1(rA_n-sA_n)\le f(n),\qquad
 \text{shortest interval length}\ \ge \frac{n^h}{f(n)}.
```
The intervals in the last assertion are the maximal unit-step blocks. For order two these sets can satisfy the location bound above. In particular they have both $`|A_n+A_n|\sim n^2/2`$ and $`|A_n-A_n|\sim n^2`$.

Thus there is no universal divergent lower rate, even at step one. The sets may depend on the requested rate. The size asymptotic is the counting limit, since one can choose the positive and negative multisets in at most $`\binom{n+r-1}{r}\binom{n+s-1}{s}`$ ways.

## Proof guide

* [Construction](construction.md). Replace each point by about $`p`$ digits. Any $`h`$ different colors cover all residues of a modulus close to $`p^h`$. Far from the ends, moving in the original progressions removes any carry. At the ends, sparse extra digits fill the entire required interval directly. The number of intervals stays bounded as $`p`$ grows with the other parameters fixed. Increasing the number of colors slowly gives the size asymptotic.
* [Divergence](divergence.md). Johnson already proves part 1 for unsigned sums of every fixed order. For the signed extension we use his compression and show that a certain entire function would have both a simple zero and a divisibility condition on its zero count in the same disc.

**Lean status:** full. The two proofs cover the ranked block-count result. [`JohnsonNearlySidonBlocks.lean`](../../lean/Conjectures/JohnsonNearlySidonBlocks.lean) proves the construction. The number of blocks can grow arbitrarily slowly for all sign patterns of a fixed order at once. The extra location bound for order two remains written. See the [formalization scope](FORMALIZATION.md). An [external Lean proof](#external-lean-proof-of-the-mission-goal) outside the shared package proves part 1, the divergence theorem, for each fixed number of plus signs and of minus signs. Its statement does not include part 2 or the location bound for order two.

See the [source record and self-audit](REVIEW.md) and the [finite checks](verify.py). There has been no independent mathematical review. [Tracking issue 1582](https://github.com/1337isnot1337/solved-conjectures/issues/1582).

## External Lean proof of the mission goal

[Uniform block divergence for signed nearly maximal sumsets](../../integrations/prove2me/missions/johnson-nearly-sidon-blocks/goal.lean) · [Lean proof](../../integrations/mission-proofs/uniform_divergence.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves part 1 of the full statement above. Fix $`r,s\ge0`$ with $`r+s=h\ge2`$. For every sequence of finite integer sets $`A`$ with $`|A|=n\to\infty`$ and $`|rA-sA|\sim n^h/(r!s!)`$ and every bound $`B`$, eventually $`b_d(rA-sA)>B`$ for all positive $`d`$ at once. The case $`s=0`$ is the unsigned theorem credited to Johnson above. The shared theorem `nearly_sidon_long_blocks` proves part 2, the construction with few long blocks. Part 2 and the location bound for order two are not part of the statement. It gives no rate, and by part 2 no divergent rate depending only on $`n`$ holds for all such sets. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
