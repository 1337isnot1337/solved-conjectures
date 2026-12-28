# Written checks of the growth of dense curve systems

Claude and Cinna Davis · 27 December 2026

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/dense-curve-systems/PROOF.md) was written by Claude Opus 5.6. On 27 December 2026 UTC two other sessions read it, one run by OpenAI Codex and one by Claude.

## Readings

* **Codex.** Read the first version (SHA-256 `6aebb697a429c4780ba96066dbbaacc535a95c1f05bbe130e3b089e9fe2a29d6`) in full. It found the result and the estimates sound and asked for a complete argument in Lemma 3.4, for which it suggested the approach, and for a clarification in Lemma 4.1. Both were changed. It then compared the revised text with the first one and passed it. Its check of Lemma 3.4 is therefore not independent of the proof.
* **Claude.** Had no part in the proof. Read Sections 1 to 5 of the revised text (SHA-256 `6912187d750b62cf238a13694b2bf897ff83a798c76671c5b1f7757e3a194457`) line by line and found no gap.

After these readings Corollary 5 and its proof (two paragraphs at the end of Section 5) were added, and two sentences were changed as the second reader proposed. The second reader checked these changes and extended the verdict to that text (SHA-256 `adbe6765aab8b2aacc2561084baec1d0952c7aa1f325babebdf70209d7ce597f`). The present text has SHA-256 `61715b07c91b60e6c457e11378692b771f152482665058aeb89d77dd2719446f`. It differs only in the wording of the two sentences before Corollary 5 that refer to Jörg's paper.

## What was checked

* **Lower bound.** Connectedness of the base curve, that the twisted curves are different, and the average.
* **The metric.** Every point lies in at most two bands, and the area is the number of crossings up to a small error.
* **The triangulation.** Collar estimates, the random displacement, the partition into tubes, small and big pieces, and the count $`6g_Y-6+2n_Y+3|\mathcal V_Y|`$ in Lemma 3.4, including faces with sides glued to each other.
* **Coding.** That the numbers in Lemma 4.1 determine the curve, also when it runs along a tube, and that they depend on the curve only.
* **The estimate.** Lemma 5.1 in all cases, and that the number of parameters adds up to $`6g-6+3|\mathcal V|`$.
* **Corollaries.** The passage between $`M(g,F)`$ and the crossing number for fixed genus.

## Computations

[`constants.py`](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/dense-curve-systems/checks/constants.py) checks collar constants and Lemma 5.1 numerically and builds the base curve on random pants decompositions of genus 2 to 13. It is not a step of the proof.

## Limits

All checks are internal. There is no formal verification. The theorems quoted from Buser's book were not looked up again by the readers. The second reader did not open the papers by Jörg and by Mirzakhani that Corollary 5 uses. The constant $`C_\varepsilon`$ is not computed.
