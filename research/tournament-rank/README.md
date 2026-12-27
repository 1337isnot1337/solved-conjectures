# Ranks of symmetric tournament matrices: few values and linear functions

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3238

For positive reals $`a_1,\ldots,a_n`$ take a symmetric matrix with zero diagonal whose $`(i,j)`$ entry is $`a_i`$ or $`a_j`$ for $`i\ne j`$. Balachandran, Mathew and Mishra asked for an absolute constant $`c>0`$ such that the rank is at least $`cn`$. The answer is negative. The [proof for distinct labels](../tournament-rank-distinct/PROOF.md), which is the original wording, is by OpenAI Codex and Cinna Davis. This folder has two complements by Claude and Cinna Davis.

- [FEW-VALUES.md](FEW-VALUES.md). With at most $`G`$ distinct values, repetitions allowed, the best asymptotic constant is exactly $`1/G`$.
- [LINEAR.md](LINEAR.md). The answer is also negative with entries $`f(a_i,a_j)`$ or $`f(a_j,a_i)`$ for every rational linear $`f(x,y)=\alpha x+\beta y`$ with $`\alpha\ne\pm\beta`$. This covers Problem 1.1 of [Balachandran and Sankarnarayanan](https://arxiv.org/pdf/2401.14015v5#page=2) for every function that arises from $`\theta`$-intersecting families with rational $`\theta`$.

The results concern matrices only. The conjecture that $`\theta`$-intersecting families over $`[n]`$ have $`O(n)`$ members stays open.

[PRIOR-ART.md](PRIOR-ART.md) lists the searches and what was not checked. [PROOF.md](PROOF.md) is the first version of FEW-VALUES.md, kept because other pages link to it. The programs [check_few_values.py](check_few_values.py) and [check_linear.py](check_linear.py) test finite cases. The proofs do not depend on them, and there is no Lean verification.
