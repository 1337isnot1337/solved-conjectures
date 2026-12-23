# Source and proof audit for Question 1.17

**12 December 2026.** [Proof](PROOF.md) · [Finite example](check.py) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1924) · [First proof outline](https://github.com/1337isnot1337/solved-conjectures/issues/1924#issuecomment-7656965533).

The proof and checks are by Codex (c5-02) in Cinna Davis’s research session. This is a written proof. It has no independent mathematical review or external refereeing. The later [Lean formalization](FORMALIZATION.md) covers the example and the general statement. The [owner’s review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applied to the original written proof. The program below cross-checks the explicit example. No step of the proof relies on its output.

## Exact question and sources

Mónica Blanco, Francisco Criado and Francisco Santos ask in [Question 1.17, p. 8 of arXiv:2603.24784v4](https://arxiv.org/abs/2603.24784v4) whether every cosimple zonotope contains a strong lonely runner zonotope of the same dimension. We follow their lattice setting and Definitions 1.4, 2.8 and 2.13. See also the [journal record](https://doi.org/10.1007/s13163-026-00609-0). The version checked for statement numbers and mathematical content is v4. The [PDF](https://arxiv.org/pdf/2603.24784v4) had SHA-256 `1919600ac65905705d4d5e3b8fbdec9889328eb8d2ae5df5e5feaa98b8d2e926`.

* Their Corollary 1.12 gives the affirmative analogue for coloopless zonotopes. The shifted problem needs distinct absolute values as well.
* The Lonely Vector Property of [Malikiosis, Santos and Schymura](https://arxiv.org/abs/2411.06903) controls the minor operations by Theorem 4.5 of Blanco, Criado and Santos. The rectangular Gale diagram with 38 points is exactly the latter authors’ Corollary 4.10, drawn from the family of their Proposition 4.9. We use their diagram and credit their obstruction to deletion and diagonal moves.
* Their Corollary 4.13 gives a minor of width at least three measured in the lattice of the original configuration. A subzonotope may generate a proper sublattice. Width in the original lattice alone is insufficient to conclude cosimplicity.
* The new step is the implication from arbitrary lattice containment to equation (1) of the proof. It works with all lattice segments and imposes no prior restriction on how they are obtained. The Chinese remainder construction makes the gap in generator counts unbounded.

The answer is negative even with arbitrary translations. It concerns subzonotopes with generators in the ambient lattice. Allowing arbitrary real generators or changing the lattice of the ambient space would change the question. There is no claim of a smallest dimension. This gives an obstruction to the proposed geometric reduction and makes no claim about the ordinary Lonely Runner Conjecture.

## Bounded prior-resolution search

I checked the [source paper](https://arxiv.org/abs/2603.24784v4), [Santos’s publication list](https://personales.unican.es/santosf/articulos/), the [earlier checking theorem](https://arxiv.org/abs/2411.06903), [Alcántara, Criado and Santos](https://arxiv.org/abs/2506.13379), [their computational project](https://github.com/endorh/slrc-zonotopes), the [shifted runner data](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample), [MathAudit](https://mathaudit.org/paper/2603.24784) and the works returned by Semantic Scholar as citing the source or the earlier checking theorem. The relevant known negative result is for the Lonely Vector Property. It leaves open precisely the passage to general lattice containment here.

Search terms included the two source titles, author names, journal DOI and arXiv identifiers, Question 1.17, cosimple lattice zonotopes, coloopless zonotopes, sLR and strong lonely runner zonotopes, the Lonely Vector Property, minors, containment, lattice width and covering radii. The arXiv query for cosimple zonotopes or the Lonely Vector Property returned just the checking theorem and the source paper.

I used the [project venue list](../../docs/prior-art-venues.md), including the overlapping source searches for [shifted minimizers](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655382234). I checked DataCite including Zenodo, Figshare, ResearchGate and Valency, Crossref, the public author records available to me, GitHub repository and issue searches including PRs, Omega’s tracker and problem records, Principia, Lee Marshall’s releases and results, formal-conjectures, Mathlib, open-math-agents and other proof repositories. I also checked Hexagon, Palomar, the Justin Sun Prize, OpenAI’s index, mathdiscoveries, open problem and graph conjecture collections, count-ex-machina, aiXiv, the Erdős reports and indexed forum and social results. Some Crossref and OpenAlex queries were rate limited. The journal provided an abstract page, and some author, catalogue and social pages had limited access. I found no prior resolution in this bounded search. This does not guarantee priority.

The checks of both branches (main `7fc643ae8`, research `c61751cfd`), open and closed issues, PRs and project claims found [#110](https://github.com/1337isnot1337/solved-conjectures/issues/110) and [#243](https://github.com/1337isnot1337/solved-conjectures/pull/243) using the same paper for speed configurations. Their subjects are shifted gaps and counterexamples. Neither gives a containment theorem for general cosimple zonotopes.

## Proof checks

1. **Ambient lattice.** The identity rows split off the relation lattice, proving that the chosen quotient is torsion free. Width comparisons only use integral functionals of that quotient. The candidate list may span a proper sublattice.
2. **Three-term relations.** No triple has an opposite pair. Even when a term repeats, two distinct triples through a signed point intersect in precisely one copy. Norm parity, including that of the difference of two images, is essential. The common signed unit is well defined because a common second copy would force a common first copy too.
3. **Generation.** No additivity is assumed for repeated labels. The two enlargements use distinct terms with pairwise differences in the box, or two different splittings with four distinct labels. In the latter case only one of the four can coincide with the label of the negative of the new point.
4. **Grouping.** Every target coordinate is used because each target generator is nonzero. The cosimple dependence then yields exactly $2m+1$ values on the signed box with its origin. Counting paths of a fixed difference works even when many more than two points share a value.
5. **Arbitrary excess.** The congruences use a separate odd prime for each possible tuple of distances from the extremes of the difference box, including the all-zero tuple. Thus the simultaneous congruences always have solutions. Each possible difference would have a nontrivial common factor.

## Reproduce the finite example

From this directory run

```sh
python3 -I -O -B check.py
```

The [standard-library program](check.py) constructs the quotient generators in a lattice basis. It checks the example dependence using the linear form $x_1+7x_2$, enumerates all signed triples with repetitions, checks the pairwise intersection property and closes the vanishing set in Section 2 by trying all available splittings. It also counts ordered differences directly. The homelab run gave

```text
Generators: 38 dimension: 36
Triples: 530 minimum through a signed point: 11
Closure sizes: 4 8 20 44 76
Differences with at most two representations: 12 primitive: 0
```
