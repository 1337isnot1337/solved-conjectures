# Review and sources for the repeated factorials

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3495)

## Earlier work

- [Problem 17 of Cahen, Fontana, Frisch and Glaz](https://www2.math.uconn.edu/~glaz/Publications_Selected%20Articles/OpenProblemsInCommutativeRingTheory.Springer14.pdf#page=9) asks for a set $`E`$ whose factorials are not ultimately strictly increasing.
- [Adam and Chabert](https://doi.org/10.1007/978-3-031-28847-0_2) (2023) answered it. The [abstract of their chapter](https://ideas.repec.org/h/spr/sprchp/978-3-031-28847-0_2.html) says that the factorials of $`\mathbb P\cup2\mathbb P`$ have infinitely many pairs of equal consecutive terms. We have read only the abstract.
- [Mingarelli](https://arxiv.org/abs/0705.4299) proved that three consecutive terms are never equal, and gave examples of single equalities.
- The basic facts on $`p`$-orderings are due to [Bhargava](https://doi.org/10.1080/00029890.2000.12005273).

The tracking issue first claimed Problem 17 as unanswered. That was wrong, and the claim was withdrawn. The new part is the description of all possible positions of equal terms. We found no earlier statement of it on arXiv, DataCite, Zenodo, Crossref or the web on 27 December 2026. The searches cannot exclude one.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `8456376c52b558a0b2e245a1d821c7a5bbcfea6b9cad75898ade3ba8b04573d8` and passed it. It checked the merging of the local sequences, the lemma on patterns, the choice of the number of classes, and that the construction can always be continued. Afterwards only the introduction was changed, to credit Adam and Chabert and to state the definition of the factorials more precisely, as the reader suggested. The present file has SHA-256 `2d8ad91a5195f2adeb9030dd1df81e4c4efa13949d168c99b2e2bd174654d35a`.

The proof has not been refereed or formalized.

## Program

`python3 -I check.py` finds the equalities $`0,2,8,26,80`$ below 100 for the integers that are not 2 modulo 3. It also runs the construction 60 times, for 5 chosen and 40 random sets $`T`$, and compares the result with $`T`$ at the active primes below 3000. The proof does not depend on it.
