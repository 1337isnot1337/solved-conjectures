# Review record

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Claude wrote the proof. The readers below are three other Claude sessions that did not develop it. These are internal readings by AI systems. The proof has not been refereed. A partial [Lean formalization](FORMALIZATION.md) was added after these readings.

All three read the [reviewed version of PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/75ee4c43ff5f0ab7e0b44e8f1ffa6c8264811ba0/research/hilbert-renorming-packing-constant/PROOF.md), with SHA-256 `9a9a0544862c34bda0643cb6fcb337f747dd2cff20cb909b995a91ea9d048a8f`.

| Reader | Task | Outcome |
| --- | --- | --- |
| First session | mathematical review of the whole proof | Pass, no gap found |
| Second session | mathematical review of the whole proof | Pass, no gap found |
| Third session | search for earlier work, comparison with the printed problem, and one reading of the proof | Pass, no earlier answer and no gap found |

The points the first two readers checked include

- the density argument that gives $`n=400`$, with their own estimates of the Bessel zero and of the bound,
- the compactness argument in Lemma 3 and the counting in Lemma 4,
- the constants and the stopping index in Lemma 5,
- the exclusion of repeated elements in Step 1 and the counting of shells in Step 2,
- the identity and the estimates in Steps 3 and 4,
- the lower bound $`\sqrt2`$ for every finite-dimensional factor.

They took the bounds of Levenshtein and of Kabatiansky and Levenshtein as cited. The third reader ran check.py, and all its checks and controls gave the expected result.

## Changes after the readings

- PROOF.md: the command for the distance function was changed so that GitHub can display it. The text and the argument are the same.
- README.md: it now says that the number 400 comes from our own calculation.
- SOURCES.md: the credit to Kottman for $`K\ge\sqrt2`$, and a remark that other spaces with $`\gamma\gt2/K`$ were known.
