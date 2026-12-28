# Review and sources for the chromatic number of square-complementary graphs

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3259)

## Exact target

[Open problems for the 2024 Barbados Graph Theory Workshop, Problem 30](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf), in the section by Vaidy Sivaraman. The list is maintained by Tung Nguyen and dated 22 March 2024. It records no progress on this problem.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/squco-chromatic-number/PROOF.md) shows that neither the chromatic number nor the clique number of squco graphs is bounded. It does not address Problem 29 in the same section, on induced paths.

## Proof review

An OpenAI Codex session that did not take part in developing the proof read it in full on 27 December 2026, at [research commit e924a670](https://github.com/1337isnot1337/solved-conjectures/blob/e924a670170c95fc3e0e5fe7cbf07412cfd97a74/research/squco-chromatic-number/PROOF.md), Git blob `707e77bc2fc92515e978b3e7f58d9bdd6218a9dc`. It found no gap in the theorem for $`q\ge191`$ and confirmed the logic of the checker and the 16 table rows by reading them. It did not run the checker and did not search for earlier work.

After the review two sentences of Section 4 changed. The link to the checker points to the main branch, and the text now says what the checker tests, that every point outside the conic lies on a secant of the chosen half. The reviewer had suggested making this clear. The argument is unchanged.

The checker was also changed after that reading. Failed conditions now raise explicit errors, so they are not skipped when Python runs with `-O`, and the program itself lists the prime powers that the table must contain. The tests and the table are the same. Altered copies with a bad half for $`q=43`$, with a missing row and with an extra row were all rejected, with and without `-O`.

There was no Lean proof at the time of these reviews; one was [added later](FORMALIZATION.md). There is no external refereeing.

## Computation

For $`q\ge191`$ the proof does not depend on computation. For the 16 primes from 43 to 179 it uses explicit sets.

- The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/squco-chromatic-number/check.py) rebuilds each set, marks every point on every secant and confirms that the remaining points are the required linear image. It uses only the Python standard library and runs in about three seconds.
- A separate program that uses the involutions of Lemma 2 agreed with the checker on 137 random halves for $`q=43,47,59,83`$, of which 78 are good and 59 are not.
- For $`q=43`$ the checker also works with the vectors themselves. Each vertex has 924 neighbors and 924 vertices at distance at least three, and the linear map exchanges the two sets of differences as required.
- A separate program compared the counting lemma with a full enumeration of the halves for $`q=19,23,31`$, and with a sample of points for $`q=43`$. The bound held in every case.
- For $`q=3,7,11,19,23,31`$ an enumeration found no half of this form that works. Other squco graphs may exist for these orders.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite, Crossref, GitHub, the web, both branches and the issues of this repository, and local indexes of other public proof collections. OpenAlex refused the requests because of its rate limit, so citing papers were not listed there.

- [idyllic47, Chromatic Number Bounds for Square-Complementary Graphs](https://github.com/idyllic47/squco-chromatic-lean4), 29 November 2026. This is the closest work. It contains the criterion of Lemma 1, one squco graph with chromatic number 67, and smaller examples. It says that the criterion extends conditionally to larger primes and does not claim that the chromatic number is unbounded. We read the paper source and the README and did not rebuild the Lean files.
- [Darda, Milanič and Pizaña](https://arxiv.org/abs/1808.01313), [the paper on girth six](https://arxiv.org/abs/1403.7670) and [the paper on chordal graphs](https://arxiv.org/abs/2609.28702) study the structure of squco graphs. A search of their full text found no mention of coloring or chromatic number.
- [Abudayah, The Modular Structure of Square-Complementary Graphs](https://doi.org/10.5281/zenodo.20746833). The record holds code but no paper. Its README does not mention coloring.

A result that uses other words for the same graphs could have been missed.
