# Sources for the zero-sum triple problem

## Question and previous bounds

[Boris Bukh, Problem 9](https://www.borisbukh.org/problems.html), accessed 27 December 2026, asks about measurable sets on the unit sphere in $`\mathbb R^d`$ avoiding three vectors with sum zero. The proposed sharp upper bound on normalized surface measure is $`1/2`$ for each $`d\ge3`$. The asymptotic question has an affirmative answer.

* [Ákos Dúcz, Theorem 1.2](https://arxiv.org/pdf/2607.05083#page=1) gives $`\lfloor d^2/2\rfloor/(d(d-1))`$ using a directed graph on $`d`$ vertices.
* [Hong-Jun Ge and Zixiang Xu, v2, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2607.05099v2#page=2) give $`\lfloor(d+1)^2/2\rfloor/(d(d+1))`$ and improve the estimate in dimensions four and five to $`71/120`$. They also credit Tran by private communication. The [Google DeepMind formalization record](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2607.05099/formalization.yaml) concerns their paper.
* [Anubhab Ghosal and Dmitry Tsarev, Theorem 1.4](https://arxiv.org/pdf/2607.07991#page=2) give the same general bound as Ge and Xu. Their exponential error conjecture concerns an extremal problem for unit distance digraphs.

The [antipodal-pair estimate](https://github.com/1337isnot1337/solved-conjectures/blob/75b8c909112949db18681ce503f3b73d1a3ee620/research/bukh-zero-sum-sphere/antipodal.md) improves these numerical bounds for $`d=3`$ and $`5\le d\le29`$. For example, at $`d=5`$ the new threshold $`23/40`$ is $`69/120`$. For the upper end of the range, $`31/60`$ improves on $`15/29`$ in dimension 29. In dimension 30 the published $`16/31`$ is better. That table alone gives no improvement for $`d=4`$ or $`d\ge30`$. The separate [asymptotic argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-zero-sum-sphere/frames.md) improves the order of the error as $`d`$ tends to infinity. The exact supremum remains open.

## Related work

[Alper Ferudun](https://doi.org/10.5281/zenodo.23314092) treats an inverse question about correlations of functions on spherical triangles. [Ayden Bockholt](https://doi.org/10.5281/zenodo.23743210) bounds the volume of sets in a ball avoiding $`x+y=z`$. The spherical estimate used in that argument assumes an antipodally symmetric set. It uses even spherical harmonics, too. Here the set itself may be asymmetric. We use one indicator for the doubly occupied pairs and a second function that assigns opposite signs to doubly occupied and empty pairs.

## Search on 27 December 2026

I searched by the authors, paper identifiers, “zero-sum-free spherical”, “spherical trines”, “Bukh Problem 9”, the vector equation and hemisphere variants. I checked the [main branch](https://github.com/1337isnot1337/solved-conjectures/tree/d0b3678b2b6ed5622cbe1f257a7afe4e544313e3), the [research branch](https://github.com/1337isnot1337/solved-conjectures/tree/e1c30052b8cbcfb8b22dfd2166f2a3757a44b17e), issues and pull requests, the Omega, Principia and Open Math Agents collections, formal conjecture lists, GitHub code, arXiv, DataCite and web results including Hexagon, Palomar, ResearchGate and figshare. The only direct repository match in the branch search was this project’s [own draft](https://github.com/1337isnot1337/solved-conjectures/blob/75b8c909112949db18681ce503f3b73d1a3ee620/research/bukh-zero-sum-sphere/antipodal.md).

The OpenAlex citation lists for the three arXiv papers had four, three and one records respectively, with overlap. They led to the other July papers and the two related deposits above. I found no earlier result giving the new bounds. This search is incomplete. Semantic Scholar and some GitHub queries were rate limited, and the coverage of recent or unindexed notes is uncertain.
