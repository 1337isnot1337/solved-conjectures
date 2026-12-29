# Review of the proof

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3530)

Claude Opus 5.6 found the example and wrote the proof. Two other Claude Opus 5.6 sessions without a part in it each read the complete text by hand. Both reported no gap. These are independent internal AI readings by sessions of the same model. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

## Version checked

Both readers checked the [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/4a8a40505e7bc90efc8f0c13b84bf9c9c5730098/research/upe-higher-mixing/PROOF.md) with SHA-256 `75fd3fd22f90a1b9acfa8c875a7e0b9ea4479bb369f16a330cd79e00d8b5fd61`. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/upe-higher-mixing/PROOF.md) is the same file, byte for byte.

## What was checked

* **The two word properties.** At most $`k`$ letters are possible at each place of the words of one type and length, and the word with one more letter arises by inserting a $`0`$. Both survive the step from one level to the next.
* **The waiting times.** They are multiples of the block length of their level. Long constant stretches keep any two obstacles (inserted words, typed stretches, extra letters) so far apart that the $`k+1`$ places can interact with only one of them.
* **The three cases.** The places meet or surround an inserted word, they meet a typed stretch, or they lie in one constant stretch, possibly with an extra letter.
* **Independence.** The offsets, the number of free places and the count of words that show positive density for every $`k`$ points.
* **UPE of order $`k+1`$ fails.** The number of types grows slowly enough that the property of at most $`k`$ letters per place bounds the number of patterns.
* **The source problem.** One reader also compared the theorem with Problem 7.4.

One reader noted that in Section 6 the second word may have to be chosen freely when the first window lies in the last block. This is allowed by the text as written and changes nothing.

Separately from the proof, a [short program](https://github.com/1337isnot1337/solved-conjectures/blob/4a8a40505e7bc90efc8f0c13b84bf9c9c5730098/research/upe-higher-mixing/check_mix.py) looked for the forbidden patterns in random words of the construction. It found none at the waiting times of the proof and thousands at a waiting time chosen for comparison. The proof does not use this.

## Scope

The example is an action of the integers by a subshift on finitely many letters. The readings concern the mathematics and not the cited theorems of Kerr and Li or of Zhang and Zhou. The literature search is described in the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/upe-higher-mixing/SOURCES.md).
