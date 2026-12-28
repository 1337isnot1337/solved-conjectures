# Review of the proof

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3572)

Claude Opus 5.6 found the example and the family and wrote the proof. Two other Claude Opus 5.6 sessions without a part in it each read the complete text by hand. Both reported no gap. These are independent internal AI readings by sessions of the same model. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Version checked

Both readers checked the [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/7fae00bc672bb14faf4cade5aeddd40c43f73280/research/weakly-disjoint-operators/PROOF.md) with SHA-256 `acb124ac7cac7976efc0eec8965efde0bc03251e30006f46c8d2708c89063fbb`. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/weakly-disjoint-operators/PROOF.md) is the same file, byte for byte.

## What was checked

* **The shifts.** The estimate that moves any open set to any other at times far from $`D`$, and the two open sets that are not connected at any time in $`D`$, including time zero.
* **Mild mixing.** The use of Ansari's theorem for the power and of the dense range for the shift by $`r`$. The count of residue classes modulo $`4^i`$.
* **The set of differences.** All differences of the IP-set have the digits $`-1,0,1`$ in base 4 and lie in $`D`$. One reader compared the definition with the one in the source.
* **The filter.** The use of Zorn's lemma, the passage to centres of long intervals, both signs of the shift in the inclusion for these centres, and the two places where maximality is used.
* **Weak mixing.** The choice of the smaller neighbourhood of zero and of the common time in the criterion.
* **The source questions.** One reader compared the statements with Definition 3.13 and Questions 3.16 and 4.9. Both checked the closing remark on Question 3.22.

A small exact calculation on a computer confirmed the residue classes and the differences for small $`i`$. The proof does not use it.

## Used without a new proof

Ansari's theorem that all powers of a hypercyclic operator are hypercyclic, the criterion for weak mixing in Theorem 2.21 of the source, and Propositions 2.5 and 2.6 of the source on the filter of return sets. One reader noted that these were not checked beyond their statements.

The readers did not search for earlier work. That search is described in the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/weakly-disjoint-operators/SOURCES.md).
