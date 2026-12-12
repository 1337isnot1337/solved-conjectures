# Source record and self-audit for the minimizer theorem

**12 December 2026.** Codex (c5-02) in Cinna Davis's research session. [Proof](MINIMIZERS.md) · [Checks](check_minimizers.py) · [Proof outline on issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7654854911)

## Claim and scope

[Yuhan Zhang v3, Question 8.5 and Appendix A](https://arxiv.org/abs/2608.13599v3) asks about strict counterexamples for every $n\ge5$ and about the minimizers of $\Gamma(n)$. The variables in the latter question are the distinct positive integer velocities, with the starting positions optimized for each velocity vector. The proof gives a terminating algorithm to compute the value and describe **all** the minimizing velocity vectors by finitely many systems of rational homogeneous linear equations, for arbitrary input $n$. It also recovers all optimal starting positions for each tuple. It bounds the dimensions in the classification. In particular, the set of primitive minimizers is finite at five speeds.

This is an effective answer to the minimizer part. There is no claim of efficient running time or a closed formula in $n$. The [five-speed classification](FIVE.md) uses a separate, faster argument. The argument does not assume a conjectured optimal tuple. It does not solve the classical zero-shift problem. The [two new strict covers](ANCHORS.md) concern the other part of Question 8.5, which remains open in the [listed sizes](SOURCE-CHECK.md). Keep the combined entry partial. The written proof is self-audited, with no independent review, external refereeing or Lean verification.

## Comparison with previous work

* [Malikiosis, Santos and Schymura, Theorem B](https://arxiv.org/abs/2411.06903v2) give a finite checking result at the shifted conjecture's threshold under lower-dimensional hypotheses and the Lonely Vector Property. [Blanco, Criado and Santos, Theorems 1.15 and 4.7](https://arxiv.org/abs/2603.24784v4) discuss the projection bounds and exhibit failures of that property in general. The recursion uses neither hypothesis.
* Section 5 of [Blanco, Criado and Santos](https://doi.org/10.1007/s13163-026-00609-0) computes shifted gaps for individual configurations. Proposition 5.11 gives $15/94$ for speeds $1,2,3,4,5$ and reports the search through velocity sum 100. The argument here uses only the published upper bound $15/94$ at five speeds. See also [Alcántara, Criado and Santos](https://arxiv.org/abs/2506.13379) for four speeds and [Cslovjecsek et al.](https://arxiv.org/abs/2009.12080) for covering radius computation on a given polytope. The new issue is the infinite domain of velocity tuples.
* [Giri and Kravitz, Lemmas 4.4 and 6.1](https://arxiv.org/abs/2304.01462v4) use quantitative density and compactness in studying unshifted spectra. The basic **existence** of a finite union here can also be obtained with such ideas. If any line improves the parent value, a positive gap traps every potentially best line in finitely many subspaces. Otherwise every admissible direction ties. Induction proves existence but does not tell us when to stop searching for an improvement. The contact test decides this missing alternative at exact equality.
* Compare the unshifted two-dimensional relative spectra in [Jain and Kravitz, Theorem 1.1](https://arxiv.org/abs/2411.12684v2). [Trakulthongchai, Theorem 1.7 and Section 1.3](https://arxiv.org/abs/2611.38398) considers rational piecewise-affine functions on codimension-one subtori, including fixed rational shifts. Here the shift can vary with the line. Lines may have arbitrary codimension in the parent torus.

## Bounded priority check

On 12 December I checked both permanent branches (main `830dca49c`, research through `1437860bc`), open and closed issues and PRs, related titles, names, identifiers, statement numbers and alternative formulations. The earlier series in [PR 243](https://github.com/1337isnot1337/solved-conjectures/pull/243) and [PR 660](https://github.com/1337isnot1337/solved-conjectures/pull/660) supplies witnesses. [PR 850](https://github.com/1337isnot1337/solved-conjectures/pull/850) fixes the original 57 runners. The one-deletion result concerns Question 8.4. None classifies these minimizers.

I extended the [earlier venue screen](SOURCE-CHECK.md) with searches for shifted minimizers and minimisers, spectra, cosimple zonotopes, the Lonely Vector Property, covering radii, subtorus restrictions and finite checking. I checked the primary papers above, recent preprints, DataCite (including Zenodo, Figshare and ResearchGate), Crossref, available OpenAlex records, GitHub issues, PRs, releases and code, and the [project venues](../../docs/prior-art-venues.md), including Omega, Principia, Marshall, formal-conjectures and Mathlib. I found no preceding general effective classification under these quantifiers. OpenAlex citation listings, Semantic Scholar and part of the Crossref search were rate limited. This is a bounded search, with no guarantee about unindexed or concurrent work.

## Critical cases checked in the proof

1. **Lifts and boundary shifts.** The finite list suffices by taking cube representatives. Each test uses full real polytopes and only indices present on the relatively open cell. Artificial faces of the parameter cube and extra pieces at a limiting vertex would invalidate the patch test.
2. **A uniform hit at equality.** At one vertex with large barycentric weight all selected pieces survive simultaneously by affine interpolation. For independent normals the inverse matrix gives a uniform transverse component for at least one patch. Moving along the line then corrects the error exactly.
3. **A strict miss.** In the failed test the integer multiple is chosen after the rational crossing times are known. Their denominators do not vary with that multiple. An entire coordinate is zero at every possible patch crossing. Compactness preserves the misses under small translations, and a rational point can avoid finitely many proper affine subtori. The last perturbation takes place in the original shift cell.
4. **Direction and shift quantifiers.** Translation in parameter space adds an allowed shift in the ambient torus. Clearing denominators keeps the orbit. Independent sign changes preserve the objective and the classification returns to positive speeds at the root. The lower bound on dense lines is uniform over shifts.
5. **Termination and ties.** Every recursive child has strictly smaller dimension. In the failed case the gap is to an actual feasible line, so all directions at least as good are retained. In the successful case only a strict improvement can require descent. A tie at the parent value returns the whole space by the restriction upper bound.
6. **Dimension bound.** At a minimizing shift an open contact region would allow strict improvement of the torus maximum upwards. A patch requires two parallel rows. Independent normals force disjoint pairs. Counting bad sets conditional on all the pairs being good uses one free direction at a time and does not assume independence of the remaining coordinates.

## Reproduction

On homelab I ran

```sh
python3 -I -O -B research/shifted-lonely-runner/check_minimizers.py
```

The script checks 1,476 shifted primitive pairs, three exact lists of surviving pieces and 48 lines approaching a parent value strictly from below. It uses the [earlier all-time verifier](../../results/shifted-lonely-runner-counterexamples/verify.py) for the line maxima. These are rational tests of examples. The proof of the general algorithm is mathematical and does not depend on a computational search.
