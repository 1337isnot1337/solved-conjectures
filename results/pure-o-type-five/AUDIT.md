# Sources and checks for pure O-sequences of type five

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3505](https://github.com/1337isnot1337/solved-conjectures/issues/3505)

A Claude session found and wrote the proof for Cinna Davis’s project.

## The question

[Boij, Migliore, Miró-Roig, Nagel and Zanello, Question 9.1](https://arxiv.org/pdf/1003.3825#page=74), has six parts on non-unimodal pure O-sequences. The paper appeared in the [Memoirs of the AMS 218 (2012), no. 1024](https://doi.org/10.1090/S0065-9266-2011-00647-7). Part (b) asks whether the largest type forcing unimodality for pure O-sequences of codimension three coincides with the one for all Artinian level algebras of codimension three. On the next page the authors conjecture that the answer is no.

| Part | Status |
| --- | --- |
| (a) largest type for pure O-sequences in codimension three | open, between five and twelve |
| (b) comparison with level algebras in codimension three | **no**, here |
| (c) to (f) | not treated |

“Largest type forcing unimodality” can mean the largest $`t`$ such that type $`t`$ forces it, or such that all types up to $`t`$ do. The answer is no in both readings. Non-unimodal level algebras exist for every type at least five, and pure O-sequences of every type up to five are unimodal.

## Inputs

* [The bound for a fall followed by a rise](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/PROOF.md) in level algebras of codimension at most three, inequality (8) with $`d\ge m+2`$ and $`i\ge m+d`$. It is part of an earlier result in this collection with its own two readings.
* [Weiss, Proposition 9.1](https://arxiv.org/pdf/0708.3354#page=152), non-unimodal level algebras of codimension three and every type at least five. The same earlier result reproves this over every infinite field. This input is used for the corollary only.
* The Cauchy–Schwarz inequality and convexity.

## What was known

The authors proved unimodality for type two in three variables. [Boyle](https://doi.org/10.1215/ijm/1441790389) proved it for type three. Type four follows from the [theorem on level algebras](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/README.md). The authors gave [examples of type fourteen](https://arxiv.org/pdf/1003.3825#page=23) that are not unimodal. A [public collection](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s0527-random-pure-o-sequence-nonunimodality/boij-migliore-miro-roig-nagel-zanello-positive-density-nonunimodal-pure-o-sequences.md) has examples of type thirteen. We recomputed one of them, with socle degree 192 and the entries $`7057,7056,7056,7057`$ in degrees 144 to 147. A [companion note](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/s0527-random-pure-o-sequence-nonunimodality/boij-migliore-miro-roig-nagel-zanello-ternary-unimodality-exact-fixed-type-density.md) says that it makes no claim about the types between three and thirteen.

## Mathematical readings

Two independent agent sessions, one running OpenAI Codex and one running Claude, read the whole proof and found no gap. Neither took part in finding or writing it. Both read the version with SHA-256 `f67d8ba3eecc6e67a66e7df21b80034ed7b30261eb3e89c90017e6618013ccfd`, which is the present [proof on the research branch](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-type-five/PROOF.md). They also checked that inequality (8) of the theorem on level algebras is proved there before the type is used. They did not check the type-thirteen example, which we recomputed ourselves.

## Computer check

This is a check on samples, not part of the proof. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-type-five/check.py) draws random sets of two to five monomials of one degree between 3 and 26. It recomputes every count in the proof from the point sets, for all degrees and for each of the three variables in the role of $`z`$. These are the identity (2), both estimates in Lemma 3, and Lemma 4 wherever $`i\gt2m`$. It also tests unimodality. Three runs of 30 seconds with seeds 1, 2 and 3 covered 4,752 sets of monomials and 206,280 degree steps. No check failed. The least ratio of the two sides in Lemma 4 was 1.38.

The program rejects a time limit that is not finite and positive, fails if it completes no example, and does not rely on `assert`, so `python3 -O` changes nothing. `--control` gives it one wrong count and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py 30 1
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of eight public proof collections that includes Kiwi, Principia, Omega, Mathlib and wispiANt, arXiv, DataCite and general web search. The terms were pure O-sequence, socle type, type four, type five, unimodal, order ideal, the authors’ names and the arXiv numbers.

* Semantic Scholar lists the papers citing the [source](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1003.3825/citations?fields=title,publicationDate&limit=200) and the later [survey](https://api.semanticscholar.org/graph/v1/paper/ARXIV:1204.5247/citations?fields=title,publicationDate&limit=200). We checked the titles and searched the full text of six papers. A [2024 paper](https://arxiv.org/pdf/2402.17618#page=13) again asks for the least type of a non-unimodal pure O-sequence in three variables.
* The same public collection proves that [every pure O-sequence of type two is unimodal](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r229-pure-o-type-two/PROOF.md) in any number of variables, and that [type two is the largest such type](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r229-pure-o-type-two/SHARP-THRESHOLD.md) when the number of variables is not fixed. Its counterexample of type three has 25 variables. It says nothing about type five in three variables.
* A [preprint on codimension three](https://doi.org/10.5281/zenodo.24144156) treats log-concavity for type two and its failure for large types. It has no statement on unimodality for type five.
* The [result on socle degrees](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-unimodality/README.md) in this collection does not concern the type.

OpenAlex was over its daily limit. GitHub code search was rate-limited except for a search by the arXiv number, which found nothing on this question. The search can miss new or unindexed work.
