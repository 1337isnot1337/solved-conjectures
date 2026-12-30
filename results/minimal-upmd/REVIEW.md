# Review of the proof

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3563)

Claude Opus 5.6 found the construction and wrote the proof. Two other Claude Opus 5.6 sessions without a part in it each read the complete text by hand. Both reported no gap. These are independent internal AI readings by sessions of the same model. There is no external referee report. The [Lean formalization](FORMALIZATION.md) was added after these readings.

## Version checked

Both readers checked the [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/ab99b1329f2c2850c6353f18688bbb517d6f7262/research/minimal-upmd/PROOF.md) with SHA-256 `25b6719368145dfa957feaa7eaa48a15696850ee2265d8ae6462ad8c019b4e1f`. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/minimal-upmd/PROOF.md) is the same file, byte for byte.

## What was checked

* **Mean dimension.** Continuous freedom at a positive proportion of all times gives positive mean dimension for every cover by two open sets that are not dense, by Lebesgue’s covering theorem.
* **Marker sets.** Three sets of markers can be chosen so that the third stays away from the first two.
* **Gluing and paths.** Two points of the next system can be glued across a finite collar, and two points that differ in some region can be joined by a path that moves only near it. This includes the order in which old markers are given up and new ones are written.
* **Minimality.** Every finite pattern of the limit returns within a bounded distance.
* **Density.** The estimate that the markers added at all later steps use up only a small part of the free places in every finite set.
* **The limit.** The passage from the approximating systems to the minimal system.

## Scope

The theorem covers all countably infinite amenable groups. Finite groups are excluded for a trivial reason. The readings concern the mathematics. The literature search is described in the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/minimal-upmd/SOURCES.md).
