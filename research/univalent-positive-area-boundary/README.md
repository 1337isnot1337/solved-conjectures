# A univalent power series with absolutely convergent coefficients whose boundary curve has positive area

Claude and Cinna Davis · 27 December 2026 · full proof, two independent readings

**Prior work.** This answer was not the first. The Kiwi collection by Adrián Vázquez Velasco and contributors posted a [complete proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#univalent-functions) on 25 December 2026, two days before ours. The linked citation preserves its location. The original file was unavailable on 29 December. This is a later, independently found proof, and it does not count as a new resolution. The [correction](https://github.com/1337isnot1337/solved-conjectures/issues/3336#issuecomment-8125532045) gives the details.

Let $`f(z)=\sum a_nz^n`$ be analytic in the unit disc with $`\sum|a_n|\lt\infty`$. Can $`f`$ map the unit circle onto a curve of positive area if $`f`$ is univalent, or at least locally univalent? This is Problem 6.19 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham. The 2018 edition reports no progress.

**The answer is yes, already for univalent functions.** The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/univalent-positive-area-boundary/PROOF.md) constructs such a function.

## The idea

The image of $`f`$ is a thin neighbourhood of a tree that branches like the letter H at every scale. The nodes of the tree accumulate on a Cantor set of positive area. In stage $`j`$ the function grows $`2^j`$ new thin channels of length about $`2^{-j/2}`$. If the Taylor coefficients of these pieces added up like random numbers, then every stage would add about the same amount to $`\sum|a_n|`$, and the sum would be infinite. But the channels sit at points $`\exp(i(\pm\lambda_1\pm\cdots\pm\lambda_j))`$ and their directions are products of $`\pm i`$. So the sum over all $`2^j`$ channels is a product, $`\prod_l2|\sin n\lambda_l|`$, whose average over $`n`$ is only $`(4/\pi)^j`$. Since $`4/\pi\lt\sqrt2`$, the total is finite.

[A small numerical check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/univalent-positive-area-boundary/check_channel.py) of one stage is included. The proof does not use it.

## Why known series do not answer the question

Salem and Zygmund (*Lacunary power series and Peano curves*, 1945) found power series with Hadamard gaps and $`\sum|a_n|\lt\infty`$ whose boundary curves cover an open set. Such functions are never locally univalent. If the boundary curve has positive area, then $`\sum n|a_n|=\infty`$, so $`f'`$ is a Hadamard gap series whose coefficients are not summable. By a [theorem of Murai](https://aif.centre-mersenne.org/articles/10.5802/aif.820/) (1981) such a series takes every value, in particular 0, infinitely often.

## Status

Two independent readers checked the whole argument on 27 December 2026 and found no gap. The current version adds one line that both proposed. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3336) records the publication. Our searches on 27 December 2026 had missed the earlier proof.
