# Cyclic triangles on both sides of a vertex in a tournament

[Problem 24 of the 2024 Barbados Graph Theory Workshop](https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=6), posed by Nguyen, Scott and Seymour, asks whether every tournament of chromatic number four has a vertex whose out-neighbors include a cyclic triangle and whose in-neighbors include a cyclic triangle. The authors note that the answer is yes from chromatic number five on and no up to three.

**Candidate answer, not yet independently reviewed.** Yes. The written argument shows that a tournament without such a vertex can be partitioned into three transitive sets. Tracked in [issue 3248](https://github.com/1337isnot1337/solved-conjectures/issues/3248).

* [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tournament-triangles-both-sides/PROOF.md)
* [Checks on small tournaments](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tournament-triangles-both-sides/check.py), Python standard library only. They illustrate the proof and do not replace it.

There is no Lean verification.
