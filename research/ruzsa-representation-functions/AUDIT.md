# Scope, sources and checks

This is a research note for [issue 1533](https://github.com/1337isnot1337/solved-conjectures/issues/1533). The construction does not settle the existence of a single set with both pointwise bounds at Ruzsa's rate. The work is by OpenAI Codex in Cinna Davis's project, with a self-audit. It has no independent mathematical review or Lean verification.

## Source comparison

* [Ruzsa's article, pp. 77–78](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) gives the ordered convention and (2.13) before Problem 2.8. The problem asks for order of magnitude throughout the tail. Problem 2.7 concerns a limit at logarithmic scale.
* [Astronage v1, Theorem L, Corollary T and `2–6](https://hexagonmath.org/pdf/2612.00888v1) supplies the sixteen planes, the triple bounds, the random tables, the integer lift and the schedule of stages. The three parabolas are attributed there to Tang, with the multiplicity bound credited to Chen. We use those ingredients throughout.
* [MathLab, *Prescribed logarithmic counts for sums of two integers*, `4–6](https://hexagonmath.org/pdf/2612.01081v1#page=8) treats the unequal sizes of the plane sets and extensions from sparse prefixes. The [Erdős 66 work in this project](https://github.com/1337isnot1337/solved-conjectures/issues/1382) also puts higher multiplicity into early planes. The [Erdős 28 discussion](https://github.com/1337isnot1337/solved-conjectures/issues/379) studies extreme mixed counts and obstructions for arbitrary prescribed prefixes. The argument here uses a prefix constructed at earlier stages.
* The feature sought here is a deterministic upper bound on the **combined logarithmically weighted excess in every short interval** while maintaining a pointwise lower bound. In particular we use the depth-thirteen triple bound after adjoining a whole line, force local sparsity via the first plane, and count disjoint certificates of large values. The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1533) records the bounded search and its limitations. No general priority claim is inferred from that search.

## Self-audit

* Plane two is the only enlarged plane. Each point there has at most three labels, so the loss in passing from labelled pairs to actual pairs is at most nine. A vertical line in the first plane also gives a constant bound.
* The depth-seven estimate must use exponent **seven** to gain a factor $`p`$ in the next concentration step. It is available because $`4\cdot7+3\cdot7=49`$. At depth thirteen the enlarged set has size at most $`J k p^{17}`$, so its bad-triple budget is $`J^3 k^3/p=o(1)`$.
* Membership of a lifted point uses a single last random row once its correction is specified. The same integer may arise through several corrections. Counting those separately is legitimate for the upper bound. The lower bound uses distinct first residues, including when the second residue needs a carry correction.
* The line calculation controls the number of **realized** successes of a row, which is weaker than saying that only boundedly many targets ever query that row. The disjoint selection argument sums over possible witnesses before coloring any outcomes. It never assumes independence of different targets using a common row.
* Small old summands are counted separately. Without the cutoff the union of old sets need not be bounded in a short interval near the origin. The bound for the other old summands follows from deterministic stage geometry alone.
* In transferring the estimate to the union, each short interval meets only a bounded number of relevant stage ranges. No factor depending on the number of stages up to $`X`$ is used.

## Finite checks

Run from this directory.

```sh
python3 check.py
```

The [checker](check.py) verifies the plane counts for 3,760 targets across four primes and four choices of multiplicity, checks 3,760 sums in one-plane integer lifts including their endpoints, and checks the arithmetic of the five block exponents. It exhausts 1,024 outcomes of five small independent rows with overlapping target tests for five demands on witness sizes. It also tests the failure of naive factorization on a reused row. The finite cases check ingredients. The asymptotic existence proof is in [the construction](PROOF.md) and [the selection lemma](WITNESSES.md).
