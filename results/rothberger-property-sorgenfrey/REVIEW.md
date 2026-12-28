# Review and sources for Rothberger’s property on the Sorgenfrey line

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3507)

## Exact target

Problem 534Z(e) in D. H. Fremlin, *Measure Theory*, Volume 5, [Chapter 53](https://www1.essex.ac.uk/maths/people/fremlin/chap53.pdf), Section 534 in the version of 27 June 2022 (read on 27 December 2026). The [landing page](README.md) quotes the question. The property is relative to the whole space, as in definition 534C(b): the covers are covers of $`\mathbb R`$ and not only of the set $`A`$. The [theorem](PROOF.md) gives an exact condition for equality. Parts (a) to (d) of 534Z are different questions, and we do not treat them.

## Proof review

Claude wrote the proof. Two Claude sessions and one Codex session that did not develop it each read the complete argument in the version with SHA-256 `1c4ef18fec102fe87a4b2068739323615eed72b175e1bbcc2e41c613cfa04abe` and found no gap. Two of them suggested saying that the sets $`K\cap I_s`$ are open in $`K`$, which the proof of continuity uses. The published proof adds two sentences for this after equation (1). For display on GitHub and the website, it also changes the notation for the interior in three places and uses ordinary fractions in the continued fraction for the map onto the unit interval. These edits leave the argument unchanged. The readers checked the following points.

- The interiors of Sorgenfrey-open sets cover all but countably many points, and the homeomorphism of the line that moves these points to the rational numbers.
- The compactness of $`K`$, equation (1), the continuity of $`\varphi`$, and that $`\varphi`$ is at most two-to-one and restricts to a homeomorphism onto the irrational numbers.
- Both statements on the set $`A`$ at the end.

Two readers compared the question and the cited results 534D, 534E and 534S with the chapter. The readers did not check the proofs of the cited theorems or do a separate search for earlier work.

The proof uses these facts without proof.

- 534D(b), 534E(b) and the example 534S in the same section.
- R. Laver’s theorem that the Borel conjecture is consistent with ZFC.
- Cantor’s theorem on countable dense subsets of the line, and elementary facts on continued fractions.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [partial Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- D. H. Fremlin and A. W. Miller, On some properties of Hurewicz, Menger, and Rothberger, [Fund. Math. 129 (1988)](https://people.math.wisc.edu/~awmille1/res/hmr.htm), compare these properties for subsets of the line under the continuum hypothesis.
- M. Sakai, Menger subsets of the Sorgenfrey line, [Proc. Amer. Math. Soc. 137 (2009)](https://www.ams.org/proc/2009-137-09/S0002-9939-09-09887-6/), treats Menger’s property of subsets of the Sorgenfrey line. We know this paper from its abstract. It concerns covers of the subset itself, and the question here concerns covers of the whole line.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered DataCite (which includes arXiv, Zenodo and figshare), general web search, Fremlin’s [errata](https://www1.essex.ac.uk/maths/people/fremlin/mterr.htm) for the 2015 edition of Volume 5, and the issues of this repository. The search interface of arXiv was not available.
