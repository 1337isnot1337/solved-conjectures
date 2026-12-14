# Féray’s cycle limits for positive non-power words

**Proposed written solution of the general cycle question.** Choose two independent uniform permutations of $`[n]`$ and substitute them throughout any fixed nonempty word in two letters that is not a repetition of a shorter word. The normalized cycle containing 1 tends in law to a uniform point of the unit interval. The decreasing normalized cycle lengths converge jointly to the Poisson–Dirichlet law with parameter 1.

- [Statement and proof](PROOF.md)
- [Source, scope, prior work and audit](AUDIT.md)
- [Finite identity checks](check.py)
- [Research record #2388](https://github.com/1337isnot1337/solved-conjectures/issues/2388)

Valentin Féray posed this extension in [Problem 5, pp. 146–147 of Oberwolfach Reports 2/2026](https://ems.press/content/serial-article-files/53596?nt=1#page=66). Here a primitive word may contain both letters many times. The proof uses the entropy of colorings along the word to compare a change of one input with several independent cuts. A cycle-count identity excludes loss of mass, and a merger far down a uniform stick-breaking sequence removes possible periodicity.

The [specific word στσ²τ²](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/feray-conjugate-power-word) also has a sharp total-variation theorem and a complete Lean verification. The present theorem concerns the two cycle limits for the entire positive non-power family. It gives no general total-variation estimate or result about words with inverses.

**Verification.** The written solution has finite cross-checks and [partial Lean verification on research](FORMALIZATION.md). Lean proves that every subsequential limit has mass one, the phase average is stationary under one split–merge step, and the marked limit follows from the ranked limit. [One-step uniqueness and the merger property](FORMALIZATION.md#the-stationary-average-and-the-remaining-identification) remain open in [#2394](https://github.com/1337isnot1337/solved-conjectures/issues/2394). The general argument has no independent review or external refereeing. Run `python3 check.py` in this directory with Python 3.12 or newer. The finite checks are supplementary and the proof does not rely on their output.
