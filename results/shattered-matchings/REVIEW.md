# Review of the shattered matching theorem

## Exact question

P. Frankl and J. Pach, *Shattered matchings in intersecting hypergraphs*, Moscow J. Comb. Number Theory 10(1) (2021), 49–59, [doi:10.2140/moscow.2021.10.49](https://doi.org/10.2140/moscow.2021.10.49). The page numbers below refer to the [arXiv version](https://arxiv.org/pdf/2005.04880v1).

- [Definition 1, page 2](https://arxiv.org/pdf/2005.04880v1#page=2): shattered matchings.
- [Problem 15, page 10](https://arxiv.org/pdf/2005.04880v1#page=10): "Determine or estimate" the largest $`k^*(n)`$ such that every maximal intersecting family of subsets of an $`n`$-element set shatters a matching of size $`k^*(n)`$.
- Section 4.2, same page: shattered systems of $`r`$-element sets. Problem 16 concerns families of $`n/2`$-element sets, and the paper says that this restriction can be relaxed as in Problem 15.

| Question in the paper | Status here |
| --- | --- |
| Problem 15 | Answered asymptotically, $`k^*(n)=(1/3+o(1))n`$, and for all fixed $`r\ge2`$. The exact value for each $`n`$ is not determined |
| Gap in Theorem 2, between $`n/4`$ and about $`n/2`$ | Partial. The upper bound is now $`(2/7+o(1))n`$ |
| Problem 16 | Partial, bounds only |
| Gap in Theorem 6 | Closed with an exact formula |
| Problem 17 | Already answered by Füredi and Quinn (1983) |
| Problem 4 | Not treated |

## Mathematical readings

Three sessions that had no part in the argument read the three written files completely. One was an OpenAI Codex session and two were Claude sessions. None found a gap. They read these versions, which are the published ones.

| File | SHA-256 |
| --- | --- |
| [PROOF.md](PROOF.md) | `0bcbc7401dbcfa84ad7740653e505568911dc4e9de255c1b84aa05a5c80686bf` |
| [SLICE.md](SLICE.md) | `83b51ec52556814e71de32519bcee58f365e5514b7f7a44c6c91672372c358c2` |
| [SEPARABLE.md](SEPARABLE.md) | `9912fc7f12b5d720368fdc1c2570875dc967cde03ddd2de4f8915ac44c37e09e` |

The readings covered:

- the match with the paper's definitions and with Problems 15 and 17 and Theorem 6,
- the two conditional estimates in Lemma 3, for either column given,
- the forest union bound over all systems,
- the constants in Section 4 of the main proof,
- the choice of a column by the tournament, and both cases of Lemma 5,
- Lemma 8, Lemma 9 and the averaging step in SLICE.md,
- the quotient order and Dilworth step in SEPARABLE.md.

An earlier version of the main argument had a gap. One order can be bad for a matching in combination with every other order, so a plain union bound over pairs of orders fails. The set $`Z_M`$ in Section 5 handles this case.

These are internal readings. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Finite check

[check_small.py](check_small.py), SHA-256 `515db997fc6aa4d9d6e5e3aaa370fa99c72db902a58afb1554c4cea0ae5ffe8d`, passed on 27 December 2026.

- It lists all maximal intersecting families for $`n=2`$ through $`6`$, up to 2,646 of them, and compares their number with the known values. For pairs and triples it compares the definition of shattering with the criterion used in the proof, and it confirms the lower bound $`\lfloor n/(2r-1)\rfloor`$.
- It confirms both formulas in [SEPARABLE.md](SEPARABLE.md) on all families of subsets for $`n=2`$ through $`4`$.
- Every check raises an exception when it fails, also under `python3 -O`. Changed copies with a wrong count, a wrong criterion, a wrong lower bound and a wrong formula each exit with a nonzero status in both modes.

The upper bounds in [PROOF.md](PROOF.md) and [SLICE.md](SLICE.md) hold for large $`n`$ and are not tested. They rest on the proofs alone.

## Search for earlier results, 27 December 2026

No earlier answer to Problem 15 was found, and no earlier improvement of the bounds in Theorems 2 and 6.

- **Citing papers.** Crossref, Semantic Scholar, OpenAlex and OpenCitations list none.
- **The source.** The arXiv record has one version. The authors' copy of July 2020 has the same open questions. The typeset journal version was not read.
- **Preprints and deposits.** arXiv and DataCite, including Zenodo, by title, authors and the terms *shattered matching* and *maximal intersecting*. One recent deposit, [Sharp Poisson Approximation for Shattered Matchings](https://doi.org/10.5281/zenodo.25659184), concerns random perfect matchings according to its abstract.
- **Catalogues.** Palomar, Hexagon, the OpenAI manuscript index and GitHub issues and repositories.
- **This repository.** Both branches, issues and pull requests.
- **Not checked.** GitHub code search was rate limited.

These searches cannot show that every relevant source was indexed.
