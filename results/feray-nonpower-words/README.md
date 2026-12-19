# Féray’s cycle limits for positive non-power words

**Both cycle limits have complete Lean proofs.** Choose two independent uniform permutations of $`[n]`$ and substitute them throughout any fixed nonempty word in two letters that is not a repetition of a shorter word. The normalized cycle containing 1 tends in law to a uniform point of the unit interval. The decreasing normalized cycle lengths converge jointly to the Poisson–Dirichlet law with parameter 1.

- [Statement and proof](PROOF.md)
- [Source, scope, prior work and audit](AUDIT.md)
- [Finite identity checks](check.py)
- [Research record #2388](https://github.com/1337isnot1337/solved-conjectures/issues/2388)

Valentin Féray posed this extension in [Problem 5, pp. 146–147 of Oberwolfach Reports 2/2026](https://ems.press/content/serial-article-files/53596?nt=1#page=66). Here a primitive word may contain both letters many times. The proof uses the entropy of colorings along the word to compare a change of one input with several independent cuts. A cycle-count identity excludes loss of mass, and a merger far down a uniform stick-breaking sequence removes possible periodicity.

The [specific word στσ²τ²](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/feray-conjugate-power-word) also has a sharp total-variation theorem and a complete Lean verification. The present theorem concerns the two cycle limits for the entire positive non-power family. No general total-variation estimate is claimed.

**Verification.** The [Lean guide](FORMALIZATION.md) explains the [two general conclusions](../../lean/Conjectures/NonpowerWordConclusions.lean) and [convergence in the sum norm](../../lean/Conjectures/NonpowerWordNormLimit.lean). The proof handles all letter counts. It establishes uniqueness of the stationary split–merge law by a direct comparison. Run `python3 scripts/verify_feray_nonpower_candidate.py` from the repository root with the pinned Lean environment. Run `python3 check.py` here with Python 3.12 or newer for the separate finite checks. No independent mathematical review or external refereeing has been performed.

## Joint cycles of free-group words

The [written supplement](JOINT-CYCLES.md) treats a fixed finite family of nonidentity words in any finite number of generators, including inverses and powers. The same random permutations are used in all the words. Distinct root classes have independent limiting partitions. Powers of the same root share a partition and its length residues. The proof also separates the long cycles from fixed short-cycle counts.

The [Lean theorem `joint_cycles`](../../lean/Conjectures/JointWordFreeGroup.lean) constructs the roots directly from the words. It proves joint convergence in the sum norm, a covariance bound uniform over all events on fixed short-cycle counts, and the limiting distribution seen by a prescribed label in each word. The [proof guide](JOINT-LEAN.md) includes [reproduction instructions](JOINT-LEAN.md#scope-and-reproduction). Run `python3 -I -B check_joint.py` in this directory for the separate [finite checks](check_joint.py).

See the [scope and audit](JOINT-AUDIT.md), [written research record #2428](https://github.com/1337isnot1337/solved-conjectures/issues/2428) and [formalization #2433](https://github.com/1337isnot1337/solved-conjectures/issues/2433). Wade Davis (@WadeDavis) coordinates the project and handles publication. OpenAI Codex assisted with the Lean development. There has been no independent mathematical review or external refereeing.
