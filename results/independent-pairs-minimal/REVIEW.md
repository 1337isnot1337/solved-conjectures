# Review of the proof

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3529)

Claude Opus 5.6 found the example and wrote the proof. Two other Claude Opus 5.6 sessions without a part in it each read the complete text by hand. Both reported no gap. These are independent internal AI readings by sessions of the same model. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Version checked

Both readers checked the [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/4a8a40505e7bc90efc8f0c13b84bf9c9c5730098/research/independent-pairs-minimal/PROOF.md) with SHA-256 `e3107168357c81ddf69ab093a912fac1f88b45c664582e96d81db8dcef1813dc`. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/PROOF.md) is the same file, byte for byte.

## What was checked

* **Few patterns.** The restriction of the regular sequence to $`m`$ times is determined by one time, one residue and one member of a chain of at most $`m`$ sets. This gives the bound $`km^2`$.
* **Density.** The averaging that passes from long intervals to all finite sets, and the fact that at least half of the block positions stay free.
* **Minimality.** The periods of the two factors are coprime, and the Chinese remainder theorem gives a common time.
* **The points.** Each point is given by a formula that does not depend on the forbidden letter used at time zero.
* **The count.** The inequality $`k^m\le km^2(k-1)^m`$ fails for large $`m`$. For $`k=3`$ it holds for $`m=16`$ and fails for $`m\ge17`$.
* **The source question.** One reader also compared the theorem with Question 4.38 and with the sentence on IE-tuples and IN-tuples after it.

Separately from the proof, a [short program](https://github.com/1337isnot1337/solved-conjectures/blob/4a8a40505e7bc90efc8f0c13b84bf9c9c5730098/research/independent-pairs-minimal/check_pairs.py) counted the patterns of the regular sequence along random sets of times. The counts stayed below the bound $`km^2`$. The proof does not use this.

## Scope

The example is an action of the integers. Other groups are not treated. The readings concern the mathematics. The literature search is described in the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/independent-pairs-minimal/SOURCES.md).
