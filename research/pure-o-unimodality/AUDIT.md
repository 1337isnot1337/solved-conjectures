# Sources and verification for unimodal pure O-sequences

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statements checked

[Migliore, Nagel and Zanello, Section 5, page 16](https://arxiv.org/pdf/1204.5247#page=16), published in [Commutative Algebra, Springer 2013, 527–550](https://doi.org/10.1007/978-1-4614-5292-8_16):

> 3. For a fixed codimension r, what is the largest socle degree e for which all pure O-sequences are unimodal?
> 4. What is the smallest codimension r for which there exists a nonunimodal pure O-sequence of socle degree 4?

Codimension is the number $`h_1`$ of variables that occur. For Problem 3 one can ask for the largest $`e`$ such that unimodality holds in socle degree $`e`$, or such that it holds in all socle degrees up to $`e`$. The answer is the same, because in each codimension the good socle degrees are exactly those up to $`e(r)`$.

| Part | Basis |
| --- | --- |
| Problem 4, and $`e(r)`$ for $`r\ge6`$ | [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/PROOF.md), with Boyle’s theorem for socle degrees at least seven |
| $`e(5)=5`$ | [complete computer search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/CODIMENSION.md) for socle degree five, the written proof for four, an explicit example for six |
| $`e(3)=11`$ and $`e(4)=6`$ | known before, by computations of others that were not repeated in full here |

## Mathematical readings

The SHA-256 digests identify the exact files that were read. The reader was an OpenAI Codex session that took no part in finding the proof.

* **Problem 4.** The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/PROOF.md) · `ff432b50fd0826a9e9d34d1fa89f174216436a6ae5c4220db00e2e5e4a3b1d4d`. A full reading that rederived the steps and the tables, with Hibi’s inequalities as input. It found no gap and asked for one clearer sentence in Section 7.3. That sentence was changed, and one displayed formula was put on a single line for GitHub. The reader confirmed the resulting file by comparing the two, `7f4338802b0fd86f6c8e02dab8c3e2ac4a024b2ac3610ff9e868a9fb35646723`.
* **Problem 3.** The [second note as it was read](https://github.com/1337isnot1337/solved-conjectures/blob/40a50ccee6ef2704d21c9118073aea4c2fa9e828/research/pure-o-unimodality/CODIMENSION.md) · `16094f73e4b34875e91c2917b2e6a7a8e2da74804089c5174688edf77ee566b7`, together with the [search program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/five_variables.cpp) · `ad3bf36bd2e962e506c8e288135a0cc722ae920d61581ae818cd6810841f51dd`. The [copy on the main branch](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/CODIMENSION.md) · `39c1209cc1152803a2dfae48545aaa4caac7890b54e371385a6b682eb420496a` differs only in the targets of three links. The same reader checked the source statement, the examples, the argument that the search is complete, the symmetry classes (counted again by Burnside’s lemma), the bounds and the ranges of the integer types, by reading only. The reading passed on condition that one shared variable, which stops the search once an example is found, is written atomically. This was changed, and the program gave the same output again. The reader confirmed the changed file, `d53e5beb6fb2edaf4d54c70c240a323049ae78100544695d1960a3c23b4d97dd`.

These are internal readings.

## Calculations

The [checking program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/check_codim13.py) verifies the three examples from their definitions. It recomputes both tables of the written proof, all cases of inequality (3), the loads in Lemma 2, the statements of Lemma 6 on four, five and six vertices by listing all admissible edge sets, and the numerical estimates of Sections 6 and 7. It also confirms Proposition 4 for all $`32767`$ nonempty sets of quartics in three variables. The written proof does not depend on it.

The [search program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/five_variables.cpp) is part of the proof for $`e(5)=5`$. Its method is explained in the [second note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pure-o-unimodality/CODIMENSION.md), which also lists the tests.

Other runs looked for counterexamples to the written proof while it was being found. All sets $`C`$ of at most $`29`$ cubics in five variables were examined, up to symmetry, each with the set of all quartics whose cubic divisors lie in $`C`$. The largest value of $`\omega`$ was $`-2`$, both among robust sets and among sets with $`h_4>h_3`$. Simulated annealing over sets with $`h_4>h_3`$ that satisfy (H1) and (H2), in $`6`$, $`7`$, $`8`$ and $`10`$ variables, also ended at $`-2`$ and never above it. Annealing against inequality (1) of Lemma 2 reached equality and never a violation.

## Search for earlier answers

The search ran on 27 December 2026 UTC. For Problem 4 the best bounds it found are $`6\le r\le19`$. For Problem 3, among $`r\ge3`$, it found answers for $`r=3`$ and $`r=4`$ only. The reader named above checked this section against the sources, searched separately, and found no earlier answer to Problem 4 or to Problem 3 for $`r\ge5`$.

* **Problem 4, upper bound.** [Jakeybakeypants](https://github.com/Okidoki9903/unsolved-science/pull/483) gave $`(1,19,33,32,33)`$, merged on 30 November 2026. The submission does not claim that $`19`$ is smallest.
* **Problem 4, lower bound.** [Chuang](https://doi.org/10.5281/zenodo.24052129) showed by computer that there is no example in five variables and concluded $`r\ge6`$. This is a preprint of 8 November 2026. It also settles $`e(4)=6`$, as does a second [preprint](https://doi.org/10.5281/zenodo.24088677) by the same author.
* **Problem 3, three variables.** [alinamuliak](https://github.com/Okidoki9903/unsolved-science/pull/4880) settled socle degrees $`10`$ and $`11`$ by computer on 10 December 2026. The submission is open and was not yet reviewed there.
* **Citing papers.** [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1204.5247/citations?fields=title,publicationDate&limit=1000) lists eight entries citing the survey and [70](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1003.3825/citations?fields=title,publicationDate&limit=1000) citing the memoir [On the shape of a pure O-sequence](https://arxiv.org/abs/1003.3825), where the example in codimension $`49`$ comes from. Going by titles and the abstracts of the closest ones, none treats these questions.
* **Preprint and data indexes.** All arXiv papers whose record contains “pure O-sequence” and all ten Zenodo records found with that phrase were checked by title. Apart from the preprints above, the Zenodo records concern Stanley’s matroid conjecture or codimension three.
* **Public proof collections.** GitHub issues, pull requests and code were searched for the paper’s number and for the phrases “pure O-sequence” and “nonunimodal”. The other submissions on this paper answer different questions of Section 5. So do the results on pure $`O`$-sequences in [one large collection](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r229-pure-o-type-two/SHARP-THRESHOLD.md), one of which settles Problem 1.
