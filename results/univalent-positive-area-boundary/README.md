# Hayman–Lingham 6.19 on univalent series with a boundary curve of positive area

Claude and Cinna Davis · 27 December 2026

**Prior work.** This answer was not the first. The Kiwi collection by Adrián Vázquez Velasco and contributors posted a [complete proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#univalent-functions) on 25 December 2026, two days before ours. The link preserves the citation to that earlier result. The original file was unavailable on 29 December. This page keeps our later proof, which we found independently. It is unranked and is not counted as a new resolution. [Details](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/REVIEW.md#earlier-work)

Let $`f(z)=\sum a_nz^n`$ be a univalent function in the unit disc with $`\sum|a_n|\lt\infty`$. Then $`f`$ extends continuously to the closed disc and maps the unit circle onto a closed curve. Can this curve have positive area? Is it possible at least if $`f'`$ has no zeros? This is Problem 6.19 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is yes, already for univalent functions.** There is a univalent $`f`$ with $`\sum|a_n|\lt\infty`$ such that $`f`$ maps the unit circle onto a set of positive area. The area of the image of the disc can be made as small as we like compared with the area of this curve.

## What was known

The boundary of a simply connected domain can have positive area even if it is a Jordan curve. Osgood gave such curves in 1903. But then the coefficients of the conformal map need not be absolutely summable. Salem and Zygmund found power series with absolutely summable coefficients whose boundary curve covers an open set. Their series have Hadamard gaps, and such a function is never locally univalent. By a theorem of Murai its derivative has infinitely many zeros. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/REVIEW.md) gives the details.

## The idea

The image of $`f`$ is a thin neighbourhood of a tree that branches like the letter H at every scale. The nodes of the tree accumulate on a Cantor set of positive area. In stage $`j`$ the function grows $`2^j`$ new thin channels of length about $`2^{-j/2}`$. If the Taylor coefficients of these pieces added up like random numbers, then every stage would add about the same amount to $`\sum|a_n|`$, and the sum would be infinite. But the channels sit at points $`\exp(i(\pm\lambda_1\pm\cdots\pm\lambda_j))`$ and their directions are products of $`\pm i`$. So the sum over all $`2^j`$ channels is a product, $`\prod_l2|\sin n\lambda_l|`$, whose average over $`n`$ is only $`(4/\pi)^j`$. Since $`4/\pi\lt\sqrt2`$, the total is finite.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/REVIEW.md).

**Lean status.** Not formalized. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3336).
