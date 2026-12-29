# Independent readings of the joint normality theorem

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3465)

OpenAI Codex developed the arguments and wrote the proofs. Other AI readers independently checked the written arguments in parts. They reported no blocking gap in their assigned texts. These are internal mathematical readings. There has been no external referee report. A [Lean formalization](FORMALIZATION.md) was added after these readings.

## Versions

The [assembled research proofs](https://github.com/1337isnot1337/solved-conjectures/tree/32ca08cf23fa3c7bc54c0693e39f2758ee980aba/research/pisot-rajchman-normality) have the following digests.

| Argument | Research SHA-256 |
| --- | --- |
| [The two theorems and their proofs](https://github.com/1337isnot1337/solved-conjectures/blob/32ca08cf23fa3c7bc54c0693e39f2758ee980aba/research/pisot-rajchman-normality/PROOF.md) | `09ef9242d0df43e078c8ef1f47e9c956ce82f1d864427448daa1654a2db9b967` |
| [Greedy orbits and vectors of powers](https://github.com/1337isnot1337/solved-conjectures/blob/32ca08cf23fa3c7bc54c0693e39f2758ee980aba/research/pisot-rajchman-normality/JOINT.md) | `81a0b973dfb120335c8e6556b4a2e87b47d69895ffb1fca18050fdce8fe04253` |
| [Conditional averages](https://github.com/1337isnot1337/solved-conjectures/blob/32ca08cf23fa3c7bc54c0693e39f2758ee980aba/research/pisot-rajchman-normality/POWERS.md) | `b94c76308891e46efa8cb93f94333b17a313baac1ac4ce66f2717508d6ce0caf` |
| [Affine and universal converses](https://github.com/1337isnot1337/solved-conjectures/blob/32ca08cf23fa3c7bc54c0693e39f2758ee980aba/research/pisot-rajchman-normality/CLASSIFICATION.md) | `63570e7d58a50ab935d216ddb500dda13a16afa953f9ae299b8d71aebaa98bca` |

## What the readers checked

* Two Claude readers independently checked the complete [first text of the product criterion](https://github.com/1337isnot1337/solved-conjectures/blob/1106abeb6130a45fd203eadfe7ba8ca6a05ccc4e/research/pisot-rajchman-normality/JOINT.md), SHA-256 `5e116e3c1de127ac658d394af66ec56b281c48d2702ce80a6487a72cf439720f`. They compared the scalar case with Bertrand-Mathis's Théorème VIII, checked the full cylinders even in the terminating case, the tail argument for mixing, the real complementary subspace for the trace correction, the two directions of the weak convergence bounds and the truncation in the reverse implication. The constant for the prism is allowed to depend on the fixed starting point. I corrected Anne Bertrand-Mathis's first name. A Codex reader checked the complete corrected version above, including degree one and the sign in the trace formula.
* Two Codex readers, one of whom also checked the corrected product criterion, independently read the conditional averages argument above. They checked the stopped prefix law with overlaps and signs, the bounds on the two conditional expectations, the order of limits and the lacunary corollary. They specifically checked the case of deterministic irrational increments, the half-open overshoot convention and the use of a path-dependent derivative after obtaining weak convergence on one event. Their verdicts on this file concern powers modulo one.
* Another Codex reader and another Claude reader independently read the [converses](https://github.com/1337isnot1337/solved-conjectures/blob/2ffd2f8cd843db0ddbed9bc47792876d4ef83ea8/research/pisot-rajchman-normality/CLASSIFICATION.md), SHA-256 `014f00d2d2947650eefab73009423a58cf450535d84353f0a6819c68d6d482d6`. They took the two stated dynamical facts as inputs. They checked the common limiting scale in the Fourier block argument, the residue classes and integration over pairs, the non-Pisot powers even for roots of Pisot numbers, the full-word count, separation, orbit gap and dimension. Both checked the hypotheses of Brémont's Theorem 2.3 for the equal positive slopes. Only the reference to the corrected product criterion changed.
* A separate Claude reader checked the complete assembly at SHA-256 `244535af9e02437998fd292a7c67395a9f72850e061114a4fcda801e02f637ec`, using the three component results as inputs from [this revision](https://github.com/1337isnot1337/solved-conjectures/tree/2ffd2f8cd843db0ddbed9bc47792876d4ef83ea8/research/pisot-rajchman-normality). The reader compared Problem 4.3 with the one-base identity case, checked the largest nonzero character block, degree argument, countable intersections, initial-value convention, marginal obstruction and both directions of the base classification. Four references were then updated to point to the same arguments with the attribution correction. One of the Claude readers of the product criterion subsequently checked [the assembled proof with those links](https://github.com/1337isnot1337/solved-conjectures/blob/5c7f876c5ceddbcca5d7288114161c89be7a7ced/research/pisot-rajchman-normality/PROOF.md), SHA-256 `9f84fb317b569cdfb88ebbdcd2df5dbc61f5874fb89918611e80654d4b242793`, including the largest active base, both converses and the exact one-base question. This reader also read the complete conditional averages and converse arguments at [their corrected revision](https://github.com/1337isnot1337/solved-conjectures/tree/6d42fa1afd87d85b5b08c2d5f1a8f6d50fb87f02/research/pisot-rajchman-normality). The reader found no gap and suggested three clarifications. I added the definition of pointwise normality for a measure, the references for the earlier one-base irrational-ratio theorem and a reminder that the example uses positive equal slopes. These prose additions are the only changes in the main proof since that reading.

## Limits and publication changes

These verdicts do not certify priority. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/32ca08cf23fa3c7bc54c0693e39f2758ee980aba/research/pisot-rajchman-normality/SOURCES.md) describes the separate literature search and its limits. In the base classification the counterexamples use the cited theorem of Brémont. No step depends on a numerical computation.

In the publication copy the four internal proof links and the one internal link in the converse argument point to the published files. The overview links to the publication copies and to this record. Reversing the link changes recovers both research proofs byte for byte. The product criterion and conditional averages argument are unchanged.

| Proof with updated links | Publication SHA-256 |
| --- | --- |
| The two theorems and their proofs | `5e0ca635cb5ad6af65d5c872946700ff5700fc6cdbcd760550a878bdb9717e54` |
| Affine and universal converses | `abc4a626609534f7fb555c20b1518cc27a93956c6c090d2deed0b5b43310f522` |
