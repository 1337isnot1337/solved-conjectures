# Scope, sources and checks

## Target

[Mihaila and Thornburgh, *On lower bounds for the distances between APN functions*, version 3](https://arxiv.org/abs/2509.02280v3), Open Problem 8.5, asks about the sharpness of three distance bounds. I checked the [journal version](https://doi.org/10.1007/s12095-026-00908-9) and the [preprint statement](https://arxiv.org/pdf/2509.02280v3#page=2). For the inverse map in Theorem 1.3 both prescribe all odd dimensions at least three, zero mapped to zero, and **any** other APN map on the same field. Our [proof](PROOF.md) rules out equality at every such dimension. The exact minimum and questions about the other two bounds are outside this result.

## Proof audit

- The source already proves the triple lower bound in Theorem 6.3. Its Kloosterman sum includes the zero argument. The sum defining $`M`$ here omits it. The finite verifier evaluates the latter directly. With integral $`M`$, the ceiling in the proof equals $`\lfloor(Q-M)/6\rfloor`$.
- At a changed coordinate, old triples are disjoint by the APN property of the old map. They must all meet the changed set by the APN property of the new map. No condition that new outputs be distinct is used.
- For the rational incidence signs, the two exceptional derivative inputs give $`aw=1`$. The character calculation separates those inputs, the evaluation at zero and the union of the pole sets. A common pole can cancel in a sum, so both original pole sets are excluded when comparing signs. A pole in the symmetric difference remains simple.
- [Carmon, Theorem 3.1](https://arxiv.org/pdf/1409.3694#page=5) applies to the simple poles without reduction. The bound used for $`M`$ has the extra unit for passing to a finite sum. For the numerical cutoff, $`u^2-38u-228`$ is 87 at $`u=45`$ and increasing thereafter. The counting inequality is squared only under the equality assumption when $`d\ge Q/7`$.
- At a nonzero changed input $`z`$ the normalized output is $`zG(z)`$. The finite certificate uses precisely this value in the membership test for input one. The two small obstruction triples are tested in the original normalized row.

## Reproduction

Run the [finite verifier](check.py) with Python 3.12 and assertions enabled. It has no third-party dependencies. It checks modular arithmetic, all nonzero Kloosterman parameters, pair uniqueness, triple counts in every normalized row, Frobenius orbits and both forced-pair certificates. The homelab run with Python 3.12.3 gave

```text
3 5 0 1 1 []
5 11 3 5 3 [3, 5, 12, 17, 26]
Forced (z, zG(z)): (24, 17) misses (3, 21, 23)
7 21 17 21 18 []
9 45 77 85 77 [28, 332, 336]
Forced (z, zG(z)): (98, 336) misses (12, 194, 207)
```

A separate author-side calculation used logarithm tables and direct input triples in the same four fields. It reproduced the minima and both obstructions, and checked the character formula for all normalized rows off the exceptional inputs. The finite calculations are essential to the small cases of strict inequality. The asymptotic inequality is proved without computation.

## Bounded prior search, 12 December 2026

I searched the title, authors, article and preprint identifiers, problem and theorem numbers, APN-distance, Hamming distance to inversion, inverse monomials, switching, point changes, exclude multiplicities, Sidon graphs and related character sums. I checked the authors' available material, [the APN-distance tables](https://boolean.wiki.uib.no/Lower_bounds_on_APN-distance_for_all_known_APN_functions), cited results and subsequent indexed citations. These led to one-row distance bounds and small-dimensional data. I did not find a proof of universal nonattainment or of the factor-two improvement for inversion. The [network-fault result](https://doi.org/10.5281/zenodo.24734167) concerns deletion in Cayley graphs. The [Dobbertin computations](https://doi.org/10.5281/zenodo.24987657) concern a different function.

The scan included arXiv, published metadata, IACR search results, Semantic Scholar, Crossref, DataCite and Zenodo, Valency, Hexagon, Palomar, GitHub and indexed discussions. I checked Omega, Principia, Lee Marshall's collection, Mathlib, Formal Conjectures, Open Math Agents, Justin Sun Prize submissions, OpenAI's manuscripts, MathDiscoveries, the graph and open-problem catalogues, Count Ex Machina, aiXiv and indexed forum and social material. This is a bounded search. OpenAlex rate-limited the citation lookup, two direct IACR PDF requests were denied, and forum and social indexing is incomplete.

The branch and issue comparison for [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1822) included main `8b9b4119d` and research `29272b12b`. [Problem 8.1](https://github.com/1337isnot1337/solved-conjectures/issues/1722) addresses Dobbertin and power functions, [8.2](https://github.com/1337isnot1337/solved-conjectures/issues/1753) the general plateaued exclude minimum. The [single-point question](https://github.com/1337isnot1337/solved-conjectures/issues/1613) and [differential-support periods](https://github.com/1337isnot1337/solved-conjectures/issues/1618) have different quantifiers and targets.

Cinna Davis directed the research. Codex developed and checked this proof. This is a same-author audit without independent mathematical review, external refereeing or Lean verification. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with that disclosure.
