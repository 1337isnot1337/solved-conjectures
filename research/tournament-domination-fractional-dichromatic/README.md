# Domination in tournaments and the fractional dichromatic number

For a tournament $`T`$ let $`\gamma^+(T)`$ be the least size of a dominating set and $`\vec\chi_f(T)`$ the fractional dichromatic number. Paul Colinot and Alantha Newman ([arXiv 2609.35186v2](https://arxiv.org/abs/2609.35186v2), 16 November 2026) conjectured:

- **Conjecture 4.** $`\gamma^+(T)\le\lfloor\vec\chi_f(T)\rfloor+1`$ for every tournament $`T`$.
- **Conjecture 5.** $`\gamma^+(T)\le\lceil\vec\chi_f(T)\rceil`$ for every tournament $`T`$.

**Both are false.** There is a tournament on 114 vertices with $`\gamma^+=4`$ and $`\vec\chi_f\le3`$, and one with $`\gamma^+=5`$ and $`\vec\chi_f\le\frac{23}6`$. For all $`t\ge1`$ and $`m\ge3`$ there is one with $`\gamma^+=3t`$ and $`\vec\chi_f\le t(2+\frac1m)`$. So the difference is unbounded, and a linear bound for tournaments needs a factor of at least $`\frac32`$. Two sessions that did not develop the proof have read it and found no gap. Tracked in [issue 3466](https://github.com/1337isnot1337/solved-conjectures/issues/3466).

**Idea.** Colinot and Newman add both parameters of two digraphs by joining them with arcs in both directions. We replace every vertex by many copies and every pair of opposite arcs by random arcs between the copies. This gives a tournament with the same domination number and no larger fractional dichromatic number. Kim and Oum ([arXiv 2610.29043](https://arxiv.org/abs/2610.29043)) used random arcs in this way between transitive tournaments.

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tournament-domination-fractional-dichromatic/PROOF.md)
* [Program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tournament-domination-fractional-dichromatic/check.py) that builds two explicit examples and confirms by exhaustive search that the first has no dominating set of size 3. The proof does not depend on it. Run `python3 check.py`; it takes about 10 seconds.

The best factor for tournaments is still unknown. There is no Lean verification.
