# Review record for Rubel’s light open criterion

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 3.20 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=67), due to L. A. Rubel, asks whether a continuous function $`u`$ on $`\mathbb R^n`$ is harmonic after a homeomorphism if and only if it is the first component of a light open mapping of $`\mathbb R^n`$ into $`\mathbb R^n`$. The source writes the mapping as $`(u,\mu_1,\dots,\mu_n)`$, which has one component too many. We read it as $`(u,\mu_2,\dots,\mu_n)`$. The theorem shows that the condition is not sufficient for $`n\ge3`$, also near a point. Whether it is necessary for nonconstant functions is not treated. For constant functions it fails for a trivial reason, because an open mapping has no constant component. On the whole space Liouville’s theorem gives a simpler example if the mapping need not be onto. The proof has a remark on this.

## Mathematical readings

Two reviewers from other campaign assignments read the complete argument against the text with SHA-256 `e44a7be956fdb39994764a9cc83c7cba88928e4160bc728bf0c37325a6c5e084`. Neither found a gap.

* **First reader** (OpenAI Codex session, 27 December 2026). Read the full proof and both remarks by hand and compared the question with the source. Took the triangulation of analytic sets, Stoilow’s theorem and facts on winding numbers as cited.
* **Second reader** (Claude session, 27 December 2026). Read the full proof and both remarks by hand and compared the question with the source. Asked for the sentence on the number of components of the mapping in the source.

The published text has SHA-256 `9f10b9978949c097c5635339d10fb16dd86afaae86f9b7008a571a4919fd8a64`. It differs from the text that was read in three places that do not touch the proof. The introduction now says how we read the printed mapping, the remark on quasiregular mappings gives the values at 0, and the last remark limits the open question on necessity to nonconstant functions. The coordinator of the publication queue proposed these changes.

These are internal readings of the mathematics. They do not judge priority.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Level sets of harmonic functions.** [Enciso and Peralta-Salas (2013)](https://arxiv.org/abs/1007.5181) describe Rubel’s problem and write that they know of no results related to it for $`n\ge3`$. They show that many hypersurfaces are level sets of harmonic functions up to diffeomorphism. They do not discuss light open mappings.
* **Databases.** Crossref, DataCite, zbMATH, web searches, GitHub code search and the issues of this repository. Several zbMATH queries returned no result or an error.
* **Public proof collections.** The full text of all branches of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 and the files deleted in its history were searched for the names and terms of the problem. The titles and abstracts of 8,853 records in 17 mathematics subjects on [Hexagon](https://hexagonmath.org/) and the titles of the public repositories of Dave Goel were searched on the same day. They contain no answer to this problem.
