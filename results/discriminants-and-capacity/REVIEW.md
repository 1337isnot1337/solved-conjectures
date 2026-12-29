# Review record for discriminants and capacity

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 7.1 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=161), due to Ch. Pommerenke, asks two questions about the largest product of the distances of $`n`$ points in a compact plane set of capacity 1. Theorem 1 answers the first question yes for all compact sets. Theorem 2 answers the second question yes with the constant 16.

Two exponents in the printed problem differ by a factor of 2 from the formulas in [Pommerenke’s paper of 1964](https://doi.org/10.1007/BF01112141), which we read. As printed, the first inequality is false for the unit disc. The proof uses the formulas of the paper. The paper itself says that the first question is open.

## Mathematical readings

Four reviewers from other campaign assignments read the complete argument. None found a gap.

* **First reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the full proof in the version with SHA-256 `7e439de886befbe4ab57aab8784191f842edeb444a5043e70ad620c9117fe358` and compared the definition and both exponents with the printed problem. Asked for the answers to the literal statements to be given as well.
* **Second reader** (session `claude.953211b8ca024898`, 27 December 2026). Read the full proof in the same version, recomputed the three constants by hand and compared the misprint with the printed problem. Proposed a further search, which is described below.
* **Third reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read the whole text in the version with SHA-256 `1ceea0bf3dbe1a61cf6ae17cbb94fd0a84ea955532136288e0023c16dad76a0e`, which contains the literal answers. Did not see Pommerenke’s papers.
* **Fourth reader** (session `claude.a9b652054d6bd62d`, 27 December 2026). Read the full proof in the first of these versions and recomputed the three integrals by hand. Did not check the lines quoted from Pommerenke’s papers. Proposed a further search on Fekete points and Vandermonde determinants, which is described below.

The published text has SHA-256 `336be8995386f02da1b95353855f397d27cdb696434a47f3f89ab290b8f96bb8`. It differs from the first version in two places. The paragraph on the misprint now gives the answers to both literal statements, and a remark in Section 4 now says that it is for a fixed set $`E`$. It differs from the second version in one word in Section 4 and in the paragraph on the maximum $`n`$-th diameter, which gives related work and is not used in the proof.

These are internal readings of the mathematics. They do not judge priority.

## Numerical checks

These are not part of the proof. For 150 random sets $`\{|p|\le1\}`$ with monic $`p`$ of degree 2 to 6 the lower bound was tested for $`n=3,4,5,7`$. For $`n=3`$ the maximum over all triples of a grid of boundary points was computed, and it was never below the bound. For $`n=4,5`$ a search for large products always reached the bound. For $`n=7`$ it reached at least 0.998 times the bound, and the difference is of the size of the grid error.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Papers read.** The introductions of Pommerenke’s papers on Fekete points of [1965](https://doi.org/10.1007/BF01112271), 1967 (Math. Ann. 168) and 1969 (Math. Ann. 179). The first two quote the bound with the logarithm for general connected sets. [Johansson and Viklund](https://arxiv.org/abs/2309.00308) study the case of Jordan curves and give no bound that is uniform over all connected sets, as far as a text search shows.
* **Related known theorem.** The first part can also be derived from Siciak’s product formula for extremal functions. We have not found this remark in the literature.
* **The maximum $`n`$-th diameter.** For connected sets the exact maximum for a given $`n`$ has its own literature. We read the note of [Volk](https://doi.org/10.1090/S0002-9904-1974-13445-2). We know the papers of [Kuz’mina](https://doi.org/10.1007/BF01084850), [Leung and Schober](https://doi.org/10.1007/BF02790331) and [Kuznetsov](https://doi.org/10.1007/BF01374988) only from abstracts and reviews. According to a zbMATH review of a paper of Kuznetsov from 1988, the maximum is known only for $`n\le4`$. We found no bound for all $`n`$ like the one in Theorem 2.
* **Product sets.** We looked for papers on transfinite diameters in several variables, as one reader suggested. The titles and abstracts that we found concern limits as the degree grows and not a fixed number of points.
* **Fekete points and Vandermonde determinants.** Two readers suggested this search. [Zixuan He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P002909/v/1/paper.pdf#page=2) treats the parallel sets of a compact set. It bounds the quotient of the $`n`$-th diameter and the capacity from above in terms of the width of the parallel set, and from below by 1. The estimate depends on the width and gives neither our Theorem 1 nor a uniform constant for all connected sets. We found no other record on the subject that states either theorem.
* **Databases.** zbMATH, arXiv, DataCite, web searches and the issues of this repository.
* **Public proof collections.** The full text of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 was searched for the names and terms of the problem. The titles and summaries of the Principia, Omega, AFTD, alvinhhh, shalunov and wispiANt collections were searched as well. They contain no answer to this problem.
