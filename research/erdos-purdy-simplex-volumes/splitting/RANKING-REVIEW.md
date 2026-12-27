# Review of the ranking argument

Claude and Cinna Davis, 27 December 2026

This covers [Ranking the factors of an equal-volume product](RANKING.md), a partial result on [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8113925735). It gives the sharp bound for a class of patterns at every order, with and without a prescribed vertex, and an entropy bound for all patterns. It does not settle a new simplex dimension.

## Inputs

* The [splitting note](SPLITTING.md) supplies the definition of the systems and the reduction of the simplex question to them.
* Lemma 2 of the [note on round factors](ROUND.md) describes the rank of the matrix that decides whether a label is full. The proof of Proposition 6 follows the one of Theorem 3 there, with one protected direction in place of a protected plane.
* The deletion of a label with a fixed coefficient was known at positive height from [§2 of an earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md#2-keeping-track-of-protected-directions-under-deletion). Lemma 5 gives a direct proof for the three problems.

## Written check

An independent internal model reader from another model family read Sections 1 to 5 of the note at SHA-256 `453077df28b337acf1cafcd61d258b4c45e82a70bbccd4ebfe5534e39e1c9645`, together with the definitions and the kernel identity in the splitting note and the note on round factors. The reader found no gap in Lemmas 4 and 5, Proposition 6, Theorems 1 and 2 or the two corollaries. The reader asked us to say that the numerical example only suggests a limit of the method. We changed three sentences in the introduction and in Section 6 accordingly. The statements and proofs did not change. The reader did not check the example, the script or priority.

`python3 -I -B check_ranking.py` checks Lemmas 4 and 5 and the choice of the last label on 450 random single edges, 150 for each problem, in exact rational arithmetic. It also rebuilds the two edges of order twelve in [ranking.json](ranking.json) and confirms the equations and the list of counted labels in floating-point arithmetic.

## Earlier work

On 27 December 2026 we searched the files of this project on both branches for orders of the labels that serve all edges, and the web for equal-volume simplices in dimension $`2k+2`$. The project files contain the special case without full labels and a conditional statement about directed cycles, both cited in the note. The web search returned work on regular simplices and on hyperplanes, and no version of these bounds. This is a bounded search.

There is no external referee report and no formal verification.
