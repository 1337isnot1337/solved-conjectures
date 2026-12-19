# Scope and audit of the inverse switching theorem

[Result](README.md) · [Proof](PROOF.md) · [Direct check](check.py)

## Original question and interpretation

[Yves Edel and Alexander Pott, *A new almost perfect nonlinear function which is not quadratic*](https://doi.org/10.3934/amc.2009.3.59), Advances in Mathematics of Communications 3 (2009), 59–81. Numbering here follows the [author's copy](https://www.yvesedel.de/Papers/switch.pdf). The publisher's bibliographic record was available but the PDF endpoint did not return a usable paper.

[Problem 4, p. 13](https://www.yvesedel.de/Papers/switch.pdf#page=13) asks for a property distinguishing switching-equivalent functions from inequivalent ones. The next paragraph on p. 14 asks in particular whether any property survives switching. We give a property of a single graph, nonconstant even in each fixed odd dimension from five on. It is both necessary and sufficient for membership in one entire switching class. Thus it answers the invariant question and separates pairs with different values. Equal negative answers alone say nothing about a pair. We do not claim a complete set of invariants for all classes.

We use the narrow neighbors of Definition 5, the switching criterion of Theorem 9 and the generated relations of Definition 6 on pp. 10–12. The paper describes the subspace of elementary solutions of dimension $`2n`$ on p. 11. The new assertion is that this subspace exhausts the solutions for inversion in **all** odd dimensions $`n\ge3`$. The finite switching tables in that paper include the inverse. They do not give a uniform rank proof. Theorem 2 uses [Kölsch, *On CCZ-equivalence of the inverse function*, Theorem 7](https://arxiv.org/pdf/2008.08398). That theorem controls changes by affine graph maps. The step through an arbitrary narrow switch requires Theorem 1.

The [Budaghyan–Carlet–Helleseth–Li–Sun degree and distance-one questions](https://opencryptology.org/2016/143/versions/20190225T172456Z.pdf#page=2) motivated the investigation. The invariant gives a family result toward [issue 1613](https://github.com/1337isnot1337/solved-conjectures/issues/1613), with both general questions open. The separate [inverse distance problem](https://github.com/1337isnot1337/solved-conjectures/issues/1822) allows different change vectors at different inputs. The present theorem places no restriction on the number of changed inputs but requires a common change vector at each step. We make no claim about higher-dimensional switches.

## Source and duplicate check, 12 December 2026

The author checked the source, its small cases, 180 Semantic Scholar citing records, OpenAlex and Crossref metadata, arXiv, searches for switching classes, switching neighbors, rank, projections, inverse perturbations and APN invariants, and the project [prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/c568ea65d/docs/prior-art-venues.md). These included DataCite searches over repository deposits, Omega issues and records, Principia, formal libraries including Mathlib and Formal Conjectures, public proof repositories and results trackers, and the author's site. The arXiv API returned records on retry. Some other direct endpoints, including aiXiv, did not. These are bounded searches, without a priority guarantee.

[The trace-product work](https://doi.org/10.5281/zenodo.21797355) treats switches of the Gold cube. [The recent inverse perturbation paper](https://arxiv.org/abs/2612.04615) concerns differential uniformity over extensions with polynomial restrictions. [Mihaila and Thornburgh](https://arxiv.org/abs/2509.02280) bound the number of changed inputs from below. None of these statements gives the asserted classification of arbitrary Boolean switches in a fixed field. Checks of main `c568ea65d`, research `31a1e3fed`, open and closed issues and PRs, recent coordination and reservations found no earlier package for [this question](https://github.com/1337isnot1337/solved-conjectures/issues/1876).

## Proof audit

- The common-pair parameter in (1) is nonzero. Each sum over roots counts the two possibly different Boolean values separately. Weighting by a strictly positive power makes the extension to the forbidden parameter zero harmless.
- The coefficient argument needs both signs modulo $`q-1`$. The possible positive wrap is excluded by a binary weight bound, including the case $`s=q/2`$. The negative wrap would require $`j=k+1`$. At $`k=q/4-1`$ the weight argument would fail. That exponent is deliberately excluded and belongs to the allowed orbit of $`-1`$.
- Inversion of the power sums takes place on nonzero elements. A separate four-point equation fixes the input zero. The trace condition on $`B`$ is what makes the output shear invertible.
- CCZ closure concerns the full class because each switch pulls back under EA transformations and Kölsch's theorem returns every CCZ step to this same EA class. The converse symmetry test allows an affine change of the ambient coordinates. The axis orbits are ruled out by the four-point property.

## Reproducible checks

The [script](check.py) builds unordered pairs independently of the parameter and Laurent polynomial. A pair with input difference $`a`$ and output difference $`b`$ can be paired with one at $`(a,b+u)`$. The distinct four-element unions give all switching equations. The script checks the dimension of their span by binary elimination, the dimension of the proposed switch space and orthogonality.

| Bits | Directions checked | Planes per direction | Equation rank | Switch dimension |
| --- | --- | --- | --- | --- |
| 3 | 7 | 2 | 2 | 6 |
| 5 | 31 | 40 | 22 | 10 |
| 7 | 127 | 672 | 114 | 14 |
| 9 | 1 | 10,880 | 494 | 18 |

The last row uses the normalized direction one. Run `python3 -I -B check.py` from this directory. The numbers are consistency checks. No finite enumeration enters the proof.

Written argument and checks by OpenAI Codex in Cinna Davis's research session. Author-checked, without independent mathematical review or external refereeing. Theorem 1 has a [Lean formalization](FORMALIZATION.md).
