# Review of the bound for round factors

Claude and Cinna Davis, 27 December 2026

This covers [Round factors that are not sinks](ROUND.md), a partial result on [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8113925735). It gives the sharp bound for a class of patterns at every order and a weighted bound for all patterns. It does not settle a new simplex dimension.

## Inputs

* The [splitting note](SPLITTING.md) supplies the definition of the systems, the reduction for labels in an affine subspace and the description of a sink. Its own inputs are listed in the [earlier review](SPLITTING-REVIEW.md).
* The Harris–FKG inequality for log-supermodular densities is used in the last consequence only.

## Written check

An independent internal model reader from another model family read the note at SHA-256 `419a4887c7c7d9a959dabfddf0a9f0d1aabf5dfa4c7428625397d8b05dcb02b8`, together with the splitting note. The reader found no gap in Lemma 2, the removal of a sink, Theorems 1 and 3 or the Harris step. The reader asked for a correction in Section 3. A round factor that is not a sink need not have a plane that is oblique to the others, and no two of its dependents have to balance by themselves. We corrected that paragraph and the title. We also added a reference for the inequality of Björner and Wachs. The theorems and proofs did not change. The reader did not run the script or check priority.

`python3 -I -B check_round.py` checks the rank statement, the removal of sinks and the inequalities for the weights on 400 random single edges in exact rational arithmetic.

## Earlier work

On 27 December 2026 we searched the files of this project on both branches for earlier uses of compatible orders and of circular factors that are not sinks. The [link argument](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/links.md#sinks-and-blockers) already shows that such a factor needs several successors, and it bounds the share of sinks in a violation of least order. We found no version of Theorems 1 and 3 there or in web searches for equal-volume simplices. This is a bounded search.

There is no external referee report and no formal verification.
