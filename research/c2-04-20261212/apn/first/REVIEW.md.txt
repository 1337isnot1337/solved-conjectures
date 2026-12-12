# Scope and checks for the APN mask bound

## Precise target and prior results

[Question #1761](https://github.com/1337isnot1337/solved-conjectures/issues/1761) asks whether $`|N_F|/2^m`$ tends to infinity uniformly over quadratic APN maps on $`2m`$ bits. The [written argument](PROOF.md) gives a factor of order at least $`\sqrt{m/\log(2m)}`$. It gives no practical crossover dimension or explicit optimal constant.

* [Bénéteau, Goluboff, Kölsch and Vaghasiya, IEEE Transactions on Information Theory 72 (2026), 5207–5216](https://doi.org/10.1109/TIT.2026.3695003), [preprint v3, 17 May 2026](https://arxiv.org/abs/2510.12008v3). The paper connects component radicals and partitions in Section II and bounds the count in Theorem III.9. Its Open Problem VI.2 asks for any improvement or matching examples.
* [Maxime Deryck, Chapter 5, Corollary 5.4.17](https://maximederyck.be/assets/Cryptography%20meets%20Finite%20Geometry.pdf) gives $`3\cdot2^{m-1}-1`$. [Rowen, Studio Quire, Theorems 5 and 6](https://github.com/studio-quire/findings/blob/e56267363312834281aa6634d2108c622455086d/bent-components-rm.md) gives in particular $`5\cdot2^{m-1}-7`$ for $`m\ge5`$, using the classification of low weights. Credit for the earlier improvements belongs to those sources. The present result is a further theorem about the growth rate.
* The indicator degree and the radical partition are prior ingredients. See also [Carlet and Thornburgh, Lemma 5.3 and Corollary 5.13](https://arxiv.org/abs/2608.23888), [He on affine spanning](https://doi.org/10.5281/zenodo.24776338), [He on partition exclusions](https://doi.org/10.5281/zenodo.24776529), [the Omega Institute on dimension eight](https://the-omega-institute.github.io/trureturing-mdbook/Problems/beneteau-et-al-2026-apn-radical-partition.html) and [Julsgaard on component radicals](https://aixiv.online/abs/2612.03215). The three-radical dimension inequality behind the normalizing form also follows from Julsgaard's Theorem A.
* The two quantitative additive results used here are [Reiher and Schoen, Theorem 1.2](https://doi.org/10.1007/s00493-024-00092-5) and [Gowers, Green, Manners and Tao, Theorem 1.2](https://arxiv.org/abs/2311.05762). The proof needs polynomial dependence in both steps. The entropy argument in the matrix lemma is the large spectrum argument of Chang followed by Fourier inversion.

The intended new steps are the odd-dependence estimate on a subset of a sparse polynomial support and the density obstruction for linear families of alternating forms with disjoint kernels. Neither the proof nor the claim requires a conjectural classification of low-weight codewords.

## Bounded search on 12 December 2026

I searched the preprint and journal identifiers, the authors and later citations, and variants of the number of bent and non-bent components, quadratic APN spectra, component radicals, partitions, rank distributions, square-root bounds and Reed–Muller codes. I also checked the [linearity bounds](https://arxiv.org/abs/2609.35689), [CCZ projection tests](https://arxiv.org/abs/2611.10269) and [distance bounds](https://arxiv.org/abs/2509.02280). Those address other quantities. Dimensions and quantifiers matter here. Excluding particular radical partitions or lower-bounding the number of semi-bent components by a linear function of the dimension alone does not imply the growth assertion.

The search included arXiv, the journal metadata and Semantic Scholar, Crossref, DataCite including Zenodo, author materials, GitHub repositories and discussions, Studio Quire, the Omega Institute's problem records and PRs, Principia, Mathlib, Formal Conjectures, Lean4Human, Lee Marshall's releases and results, the Sun Prize, OpenAI's collection and the other project-listed registries and web venues. Some OpenAlex requests were rate limited, some tree indexes were truncated and web searches have limited coverage. No unbounded-factor result or bounded-ratio infinite family was located. This is a bounded novelty check.

I compared the catalogues on both branches, including `8b9b4119d` on main and `c8ad9dba4` on research, issues, PRs and active claims. [#1618](https://github.com/1337isnot1337/solved-conjectures/issues/1618) concerns periods of the differential support, [#1722](https://github.com/1337isnot1337/solved-conjectures/issues/1722) the Dobbertin family and [#1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753) a weighted count in every hyperplane. The total count here leaves the hyperplane minimum open.

## Direct mathematical audit

* The zero mask belongs to the sparse support and is excluded from the radical partition. The choice of the large-radical set uses only nonzero masks. The lower bound follows by excluding a sequence with the normalized ratio tending to zero.
* A minimal odd dependence is a circuit, so its rank is exactly its length minus one. Only the ordered count is enlarged to arbitrary tuples. The factorial in the bound retains the loss $`\exp(O(C))`$.
* The normalizing difference need only have nullity $`O(h)`$. Both the change to a symplectic form and the removal of a degenerate part of the first kernel cost $`O(h)`$ in rank.
* In [Sections 3–5](MATRICES.md) each parameter has its own subspace of good partners. The greedy construction bounds the number of approximations. The final comparisons use indices with the same translate, same approximating matrix and same coset. A relation checked on a dense set is never extended to every direction by linearity of the square.
* For (7) the number of matrices is fixed. In the first application the dimension gap is $`(201/100-2)m`$. In the second it is $`(6/5-1-12/100)m`$ up to $`o(m)`$. The class counts and graph losses have base-two logarithm $`O(C^2+C\log(2m))=o(m)`$.
* In the final comparison the subspace used for a fixed parameter may depend on it. Intersecting all such subspaces would lose control. The two estimates average over the same independent uniform pair.

## Finite checks and attribution

Run [check.py](check.py) with Python 3.12 and assertions enabled. It uses the standard library.

* For every four-by-four binary second matrix against the canonical maximum-rank pivot of each rank zero through four, the admissible case counts are 1, 30, 1,576, 31,424 and 65,536. The checker verifies the halving estimate for the restriction to the kernels.
* For a fixed four-dimensional symplectic form there are 20 ordered complementary rank-two pairs. The checker tests 8,000 normalized triples, including 5,120 with the required fourth projection. It checks the block diagonal identity, commutation on closed shifts and vanishing of the pairing under commutation.
* Gold maps in dimensions 4, 6 and 8 give respectively 5, 21 and 85 nonzero non-bent masks. The checker verifies APN directly, the disjoint radical cover, indicator degrees 2, 3 and 4 and the parity constraints.

These checks exercise finite identities. The asymptotic proof is written. Cinna Davis directed the research. Codex developed the proof and ran the checks on homelab. This is a same-author audit without independent review, external refereeing or Lean verification. The [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) allows publication with that disclosure.
