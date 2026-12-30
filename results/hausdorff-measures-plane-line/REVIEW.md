# Review and sources for Fremlin’s question on Hausdorff measures

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3407)

## Exact target

Problem 471Z(a) in D. H. Fremlin, *Measure Theory*, Volume 4, [Chapter 47](https://www1.essex.ac.uk/maths/people/fremlin/chap47.pdf), and Problem GU in his [list of problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025. The [landing page](README.md) quotes the question. Fremlin defines the measures by Carathéodory’s method from the sums of $`\mathrm{diam}(A_l)^r`$ without a further constant. So the domains contain all measurable sets, not only the Borel sets. The [theorem](PROOF.md) uses these definitions.

The theorem shows that ZFC does not decide the question. It gives a positive answer under the continuum hypothesis and a negative answer if $`\mathrm{non}(\mathcal N)<\mathrm{cov}(\mathcal N)`$. It does not say what happens under other hypotheses, for example Martin’s axiom without the continuum hypothesis. Problem 471Z(b), on the 2-dimensional Hausdorff measure of other metrics on the plane, is not treated.

## Proof review

Claude wrote the proof. Three separate Claude sessions that did not develop it each read the complete argument in the version with SHA-256 `edb9634d754fd2b5be4f4a4382e4d34c2d43fbbffada8a581bf092c4c836a397`, repeated the steps and constants by hand and found no gap in the three parts of the theorem. The published proof is this version without changes. They checked these points in particular.

- The choice of one sequence for all points in Lemma 3, the measurability in Lemma 4, and the order of the choices in Lemma 7.
- The independence of the labels and the exceptional probabilities in Lemma 6, and the union bound over the sets of rows.
- The order in which the constants of Section 4 are chosen, and the concentration estimate.
- The area and mean estimates in Proposition 9, and the three ranges of the diameter in Proposition 11.
- The numerical constants in the last step with three discs.

The readers remarked that in Proposition 11 the removal of centres whose disc has a large part outside $`X_1`$ is not used later. This does no harm, and the text was left unchanged. The readers did not check Remarks 1 and 3, the sources or priority.

The readers used the cited theorems without checking them: the theorem of Besicovitch and Davies on subsets of finite measure, the isomorphism theorem for Borel measures, and the values of the two cardinals in the random real model. This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) of the theorem was added later. It proves the isomorphism theorem in the form needed and does not use the theorem of Besicovitch and Davies.

## Earlier work

- M. Elekes, [*Hausdorff measures of different dimensions are isomorphic under the Continuum Hypothesis*](https://arxiv.org/abs/1109.5310), Real Anal. Exchange 30 (2004/05). The first part of the theorem uses the same method for two spaces.
- A. Máthé, [*Hausdorff measures of different dimensions are not Borel isomorphic*](https://doi.org/10.1007/s11856-008-0030-5), Israel J. Math. 164 (2008), and his [doctoral thesis](https://teo.elte.hu/minosites/ertekezes2009/mathe_a.pdf) (2009). The thesis treats measures of different dimensions on the same $`\mathbb R^n`$ and Borel bijections of $`\mathbb R^n`$ that preserve one Hausdorff measure. It does not compare the plane with the line. We read the thesis and not the journal version.
- M. Elekes and J. Steprāns, [*Set-theoretical problems concerning Hausdorff measures*](https://arxiv.org/abs/1508.02053), and S. Shelah and J. Steprāns, [*Comparing the uniformity invariants of null sets for different measures*](https://doi.org/10.1016/j.aim.2004.04.010), Adv. Math. 192 (2005), compare cardinal invariants of the null ideals. These invariants agree for the two measures of the question by 471Yj in Fremlin’s chapter.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, OpenAlex, the papers that Semantic Scholar lists as citing Máthé’s paper, DataCite (which includes Zenodo and figshare), the campaign’s local indexes of other proof collections, general web search, GitHub code search, and both branches and the issues of this repository.
