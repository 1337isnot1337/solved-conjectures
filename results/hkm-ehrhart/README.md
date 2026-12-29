# Higashitani–Kummer–Michałek conjecture

**Prior work.** The conjecture was already disproved, with the same six-part graph, by Aran S. Ziegler, *Off-line Ehrhart roots for complete multipartite symmetric edge polytopes*, Zenodo, registered 8 October 2026, [doi:10.5281/zenodo.23236860](https://doi.org/10.5281/zenodo.23236860). Cite that note for the disproof. This page records a later derivation dated 24 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**Later classification.** [Ziegler, 7 December, Theorem 1.1](https://zenodo.org/records/24918249/files/HKM-exact-failure-dimensions.pdf#page=2) identifies the dimensions admitting an off-line example as 11, 13, 15 and every dimension from 17 on. Some largest-part deletion fails interlacing in every dimension from 11 on. The paper credits Davis for the dimension-13 example with both lists on the line. [Ziegler’s 14 December note](https://zenodo.org/records/25190766/files/multipartite-ehrhart-interlacing.pdf#page=1) also gives tests for individual complete multipartite graphs.

**A family with strict interlacing.** [Mingon Kim, Theorem 1.1](https://hexagonmath.org/pdf/2612.01632v1#page=1) proves strict interlacing when one adds a singleton part to a complete multipartite graph with $`k`$ singleton parts and one further part of size $`n`$, for $`1\le k\le64`$ and $`n\ge k`$. Kim [cites both Ziegler and this project](https://hexagonmath.org/pdf/2612.01632v1#page=4). The counterexamples use at least two nonsingleton parts. This citation does not change the priority of Ziegler’s disproof.

Complete internally audited disproof of both clauses of [Conjecture 4.10](https://arxiv.org/html/1612.07538v1). The complete multipartite graph with six parts of size two yields an Ehrhart polynomial with four roots off the canonical line. Its comparison graph, with one largest part decreased from two to one, fails the interlacing Wronskian inequality. The proof derives an exact lattice-point characterization, counts the polynomials and gives rational root certificates.

- [Complete proof](PROOF.md)
- [Exact standard-library verifier](verify.py)
- [Internal mathematical and source audit](AUDIT.md)
- [Discovery and attribution: issue #316](https://github.com/1337isnot1337/solved-conjectures/issues/316)

Run `python3 verify.py` in this directory. The exact checks passed. Lean [verifies the full disproof of the published conjecture](FORMALIZATION.md) via an off-line root; the independent Wronskian certificate remains written. The result passed internal review. No priority is claimed. Both clauses count as one result.

## Further results, not separate conjecture resolutions

The six-part witness already appeared in issue #316. The newer noninterlacing pair remains on the canonical line on both sides, strengthening the earlier result.

[Stronger interlacing witness](INTERLACING-CL.md) · [Alternative Sturm certificate](STURM-CERTIFICATE.md) · [Supplement audit](SUPPLEMENT-AUDIT.md)
