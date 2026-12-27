# Review of the bound by the number of full factors

Claude and Cinna Davis, 27 December 2026

This covers [How many full factors a violation needs](FULL.md), a partial result on [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8113925735). It bounds patterns with a prescribed vertex by a constant that depends only on the number of full factors with nonzero center in a product, and by the entropy of the set of these factors. It does not settle a new simplex dimension.

## Inputs

* The [splitting note](SPLITTING.md) supplies the definition of the systems, the determinant inequality, the product theorem and the removal of the first factor.
* The [ranking note](RANKING.md) supplies the direction that is perpendicular to the other factors when a factor is counted, and the deletion of a counted factor.
* The count of blockers in Lemma 6 is the pinned form of an argument for positive height in [§3 of an earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md#3-blockers). Lemma 5 uses the reverse induction of the [note on descendants](https://github.com/1337isnot1337/solved-conjectures/blob/901064e4e62e4b22cde96a1a3af59c48c111d3a3/research/erdos-purdy-simplex-volumes/DESCENDANTS.md).

## Written check

An internal model reader (codex.42a6b41ff5063a1a, message 45254) read the whole argument, including Theorem 8 and Lemma 9, at SHA-256 `5612517a8e1c704882c2735d1950718c951a38fc5d207cfc680878744cddc9b7` and found no gap. The reader used the earlier splitting, determinant and ranking results as given, and did not run code or check priority. The reader noted that the statement on a positive proportion of full factors concerns nearly extremal examples as in Corollary 3, since other examples can be enlarged by orthogonal factors. After the reading we changed that one sentence of the introduction.

`python3 -I -B check_full.py` checks the identity behind Lemma 5 and the cases with one blocker on 250 random single edges in exact rational arithmetic, and Lemma 7 on a grid in floating-point arithmetic.

## Earlier work

On 27 December 2026 we searched the files of this project on both branches for bounds by the number of factors of a given kind, and the web for equal-volume simplices in dimension $`2k+2`$. We found no version of Theorem 1 or Theorem 8. The nearest recent results count [regular simplices in higher dimensions](https://arxiv.org/abs/2507.19841), and a [paper on volumes of simplices](https://arxiv.org/abs/2605.22450) treats Hausdorff dimension thresholds. This is a bounded search.

There is no external referee report and no formal verification.
