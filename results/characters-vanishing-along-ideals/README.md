# Characters that vanish along an ideal at every point

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Let $`G`$ be a compact abelian group and let $`u_1,u_2,\ldots`$ be continuous characters of $`G`$, that is, continuous homomorphisms from $`G`$ to the circle. If $`u_n(x)\to0`$ for every $`x\in G`$, then all but finitely many of the $`u_n`$ are the zero character. This is a classical fact.

Now weaken the convergence. An ideal $`\mathcal I`$ on the positive integers says which sets of indices count as small. We say that $`u_n(x)`$ tends to $`0`$ *along* $`\mathcal I`$ if for every $`\varepsilon>0`$ the set of all $`n`$ with $`\|u_n(x)\|\ge\varepsilon`$ belongs to $`\mathcal I`$. Zhong, Tang and Zhao proved in December 2026 that the fact survives for the ideal of sets of asymptotic density zero. If $`u_n(x)\to0`$ along this ideal for every $`x`$, then the set of all $`n`$ with $`u_n\ne0`$ has density zero. They [asked](https://arxiv.org/pdf/2612.37061#page=11) whether the same holds for every analytic P-ideal, a class that contains most ideals used in analysis (Question 4.3).

**The answer is no, for every infinite compact abelian group.** We construct one analytic P-ideal $`\mathcal I`$ such that every infinite compact abelian group has a sequence of nonzero characters that tends to $`0`$ along $`\mathcal I`$ at every point.

**There is also a positive answer for a large class.** Every analytic P-ideal comes from a lower semicontinuous submeasure, by a theorem of Solecki. If this submeasure is a supremum of measures on finite sets, then the answer is yes for every compact abelian group. This covers the density ideal and the summable ideals.

## Idea

The indices are the edges of complete graphs on $`2,4,8,\ldots`$ vertices. A set of edges is small if its chromatic number on the $`k`$-th graph is $`2^{o(k)}`$. Label the vertices of each graph with different characters, and give every edge the difference of the characters at its two ends. This is never the zero character.

Fix a point $`x`$ and cut the circle into $`m`$ short arcs. Colour every vertex by the arc that contains the value of its character at $`x`$. An edge with both ends in one arc has a small value at $`x`$. So the edges with large values form a graph with at most $`m`$ colours, and such a set of edges is small.

For the positive result we average over the group. Each nonzero character is at least $`\frac14`$ in absolute value on at least a third of the group. If the submeasure is a supremum of measures, these averages can be exchanged with it.

## What is not decided

We do not characterize the ideals for which the answer is yes. For the circle group this is a [question](https://arxiv.org/pdf/2607.12192#page=8) of Filipów, Kwela, Leonetti and Tryba (Question 2.19), who had an $`F_\sigma`$ ideal for which the answer is no.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/characters-vanishing-along-ideals/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/characters-vanishing-along-ideals/REVIEW.md)

The proof uses no computation. Two independent AI sessions read it. It has not been refereed.

**Lean status.** Not formalized. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3566).
