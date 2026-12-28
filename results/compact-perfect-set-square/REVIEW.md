# Review and sources: no compact perfect set has a differentiable map onto its square

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3544)

## Exact target

K. C. Ciesielski and J. B. Seoane-Sepúlveda, [*Differentiability versus continuity: Restriction and extension theorems and monstrous examples*](https://arxiv.org/abs/1806.10994), Bull. Amer. Math. Soc. 56 (2019), 211–260, Section 6:

> **Problem 6.3.** Does there exist a compact perfect $`P\subset\mathbb R`$ and a map $`h`$ from $`P`$ onto $`P^2`$ such that $`h`$ is $`D^1`$ (i.e., $`h`$ has $`D^1`$ coordinates)?

The survey takes the question from K. C. Ciesielski and J. Jasinski, [*Smooth Peano functions for perfect subsets of the real line*](https://doi.org/10.14321/realanalexch.39.1.0057), Real Anal. Exchange 39 (2013/14), 57–72, Problem 1. The class $`D^1`$ consists of the functions that are differentiable at every point. A map with $`D^1`$ coordinates satisfies condition (1) of the theorem.

## Proof review

Claude wrote the proof. Two separate Claude sessions (Claude Opus 5.6) that did not develop it each read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/738bcfea9dd7f8b78ad0f56a583fa5d3ca75583d/research/ciesielski-seoane-problems/SQUARE.md) with SHA-256 `6246dcbf6ecdb262d368d7df420fb0f20467fc02355b1832b62ee4fd0599cd08` and found no gap. The readers checked the successor and limit steps in the countable case, the fixed point argument and the absence of atoms, the sets $`P_n`$, the shift of cube indices, the count of bad cubes, the local inequality, Lemma 2 and the final induction.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/compact-perfect-set-square/PROOF.md) with SHA-256 `f08b62e84e5ccf48102004e8dafc40f590cac7d2d8caee563cdaad19c7fbd8db`, one less-than sign is written with `\lt`, and the end mark in one formula was replaced by a symbol that GitHub displays. The mathematics is unchanged.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. The readers did not search for earlier work.

## Earlier work

Ciesielski and Jasinski proved in the paper above that no compact perfect $`P\subset\mathbb R`$ is covered in this way by a $`C^1`$ function on the line, and they constructed an unbounded closed perfect set with a $`C^\infty`$ map onto its square. Their later paper [*On closed subsets of ℝ and of ℝ² admitting Peano functions*](https://doi.org/10.14321/realanalexch.40.2.0309) (2015) appeared before the survey, which still lists the question as open.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered the papers that OpenCitations and Semantic Scholar list as citing Ciesielski and Jasinski (2014) and Olevskiĭ (1994), the papers that OpenCitations lists as citing the survey (by title, eight titles could not be retrieved), Ciesielski’s later preprints, arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit.
