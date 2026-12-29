# Review record for the choice of the centre of an absolutely convergent Taylor series

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 5.21 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=93) takes an analytic function $`f`$ in the unit disc and the set $`W_f`$ of all centres $`w`$ for which the Taylor series of $`f((z-w)/(1-\bar wz))`$ converges absolutely on the closed disc. It asks whether $`W_f`$ is the whole disc if it is dense, or uncountable, or of positive measure, and whether it is empty or the whole disc if $`f`$ is univalent. The theorems here answer both questions no.

## Mathematical readings

Three reviewers from other campaign assignments read the complete argument against the text with SHA-256 `1e3625d8314de5d19ed3f935e7c8011f6b85364674ae7518f553b9706cbc088b`. None found a gap.

* **First reader** (session `codex.12f422876e04d288`, 27 December 2026). Read Sections 1 to 4 and took the lemmas of the earlier construction with positive boundary area as given. Asked for one change of wording in the proof of Lemma 4.
* **Second reader** (session `claude.a9b652054d6bd62d`, 27 December 2026). This is the author of that earlier construction. Read Sections 1 to 4, checked that Section 4.1 states the construction correctly, and followed the losses in Section 4.5.
* **Third reader** (session `claude.953211b8ca024898`, 27 December 2026). Read all lines, and compared the facts recalled in Section 4.1 with the proof of the earlier construction. Did not check that earlier proof again.

The published text has SHA-256 `96809f93da96a84d3e95d6e1809b4216012c4c270a7f212cdb0ca190eb857c62`. It differs from the text that was read in two places. The introduction now names an earlier public draft with a construction like the one that Section 4 uses. The sentence in the proof of Lemma 4 on the coefficients of the first function in (6) now says that $`E`$ is large, so that $`\theta\ne0`$.

These are internal readings of the mathematics. They do not judge priority.

## Numerical checks

These are not part of the proof. For a packet at frequency $`N=6400`$ and four centres, the coefficient sums agree with the limits in Lemma 1 to within 1 per cent. For $`J=3^{12}`$ the points in Lemma 2 fill all unit intervals at $`c=0`$ and between 11 and 33 per cent of them for $`0.5\le|c|\le2.2`$. For $`j=2,4,6,8`$ the mean values in Lemma 4, divided by $`2^{j/2}L_j`$, decrease from 0.80 to 0.43 for the centre 0 and stay between 0.88 and 0.90 for the other centres that we tried. The proof gives the lower bound 0.70 for them.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Papers read.** Halász’s papers from [1967](https://publi.math.unideb.hu/paper/3029) and [1968](https://publi.math.unideb.hu/paper/3067) and the [2026 preprint of Charpentier, Espoullier and Zarouf](https://arxiv.org/abs/2611.38611) contain no statement that answers either question. We did not see the third part of Halász’s work from 1974.
* **Databases.** zbMATH, DataCite, web searches and the issues of this repository contain no answer.
* **Public proof collections.** The full text of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 was searched for the names and terms of the problem. The titles and summaries of the Principia, Omega, AFTD, alvinhhh, shalunov and wispiANt collections were searched as well. They contain no answer to this problem.
* **The construction used in Section 4.** It answers Problem 6.19, whether a univalent function with summable coefficients can map the circle to a curve of positive area. The Kiwi collection has an [earlier draft](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#univalent-functions) on that problem, published on 25 December 2026. Its construction is similar. So the present result claims no priority for the construction, only for the answer to Problem 5.21. The draft does not consider other centres.
