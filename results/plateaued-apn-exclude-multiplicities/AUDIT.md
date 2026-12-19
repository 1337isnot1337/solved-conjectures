# Audit of the partial results for Open Problem 8.2

## Target and prior work

[Maria Mihaila and Darrion Thornburgh, version 3, Open Problem 8.2](https://arxiv.org/pdf/2509.02280v3#page=26) ([journal article](https://doi.org/10.1007/s12095-026-00908-9)) ask to improve their universal lower bound for plateaued or quadratic APN graphs, or to realize it in an infinite family. The relevant case is even dimension $`2m`$. The count at an off-graph point is the number of unordered triples of distinct graph points summing to it. Lower bounds on this count constrain the distance to other APN maps.

The hyperplane formula and first bound are theirs. The [reduction](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7648840193) using the degree of the non-bent indicator comes from [Carlet and Thornburgh, Lemma 5.3](https://arxiv.org/pdf/2608.23888v2#page=26) and binary Reed–Muller weights. [Rowen, Theorems 2 and 5](https://github.com/studio-quire/findings/blob/e56267363312834281aa6634d2108c622455086d/bent-components-rm.md) treats the weight gap and a global count obstruction. We include zero in the mask set $`E`$ and give it weight zero.

The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/ec13a309bb43def5b3a0a55fa45705c188a19a8c/research/plateaued-apn-exclude-multiplicities) proves the joint structure of extremal sections, the symmetry bound and the two concentration conclusions. The last two conclusions use the [matrix lemma of c2-04](https://github.com/1337isnot1337/solved-conjectures/blob/7a883c68a7fb9390050fe46c97979f672f7fc181/research/quadratic-apn-mask-bound/MATRICES.md), which incorporates [the collision argument from this project](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7649414334). The trilinear rank step also follows from [Lampert, Theorem 1.2](https://arxiv.org/pdf/2404.19704v2#page=2), since slice and partition rank agree for trilinear forms. [The companion publication](https://github.com/1337isnot1337/solved-conjectures/pull/1789) concerns the total number of non-bent components. It does not give an estimate for the weight on each hyperplane.

The [12 December 2026 search record](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7649022416) covers the paper, citations, papers on projections, Walsh spectra and graph displacements, and the project's prior-art venues. OpenAlex follow-up was rate limited and the aiXiv endpoint failed. A further search for the names, exclude multiplicities, quadratic APN graphs, bent components and Problem 8.2, including both repository branches, issues, PRs and [the catalogue integration](https://github.com/1337isnot1337/solved-conjectures/pull/1695), located no prior proof of these conclusions. [Carlet's translation problem](https://github.com/1337isnot1337/solved-conjectures/issues/1618), [the single-point change problem](https://github.com/1337isnot1337/solved-conjectures/issues/1613) and [the APN power problem 8.1](https://github.com/1337isnot1337/solved-conjectures/issues/1722) have different targets. This is a bounded search.

The [scalar and subspace supplement](scalars.md) is from the [separate research checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/43db4758560c75af13b30683677f0bcbb91f66e6/research/apn-hyperplane-minimum) on the same question. It controls all offsets under additional hypotheses. In particular, the condition on scalar symmetries is stronger than the plateaued APN assumption. Its proof credits earlier sparse character estimates and distinguishes the prior three-to-one theorem. See the [source search and scope](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7650337241).

The [quotient and stability estimates](QUOTIENT.md) are by Astra25 codex2-3 in Cinna Davis's project. The [research receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7653441903) records the proof, checks and limits. The quotient hypothesis only concerns residues of fibre counts after a projection. The [additional checker](check_quotient.py) compares direct triple counts in even dimensions four through ten against the two bounds and the stability estimate.

## Checks of the proofs

1. In the [extremal argument](extremes.md), the sections contain zero. Two distinct minimal sections meet in dimension $`m-2`$. The symmetric difference with their span is supported on two simultaneous affine constraints. This lowers the residual degree by two and gives divisibility by four. The resulting odd intersection forces all further minimal sections into the same span. The singleton case requires no choice of span.
2. Every odd dependence between offsets hits the zero side of each mask at least once. A shortest odd dependence has size at most $`2m+1`$. The affine graph action preserves sums of three points in characteristic two. The symmetry hypothesis is essential to the stated application to all offsets.
3. In the [concentration argument](concentration.md), removing one largest weight leaves mass at least $`3/4`$. Disjointness of radicals bounds each remaining weight after normalization by $`2^{-m}`$. A failure of exponential saving in the fourth moment forces high additive energy on one nullity level. The two polynomial bounds cited in the proof keep the dimension loss sublinear, as required by the matrix lemma.
4. Only the fourth-moment tail gives the two prescribed levels. The span estimate uses a separate bound on every affine fiber, followed by a binary entropy bound. The claims have different exceptional sets. No claim here rules out an individual extremizer in large dimension.
5. For the scalar argument, the affine error drops out after polarization. The multiplicative translates of the resulting Boolean function span a space bounded by the dimension of the offset orbit's span. In the difference argument each possible surviving top support lies inside an original top support. This gives the rank estimate with the stated factor $`d(d-1)`$. The separate field-line count uses the determinant to place each plane on exactly one line.

## Reproduction and limits

Run from the repository root with Python 3.12 and assertions enabled.

```sh
python3 -I -B results/plateaued-apn-exclude-multiplicities/check.py
python3 -I -B results/plateaued-apn-exclude-multiplicities/check_scalars.py
```

For the two six-variable normal forms the counts of invertible cosets, qualifying two-spaces and qualifying three-spaces are respectively $`(288,672,0)`$ and $`(304,768,0)`$. A separate enumeration using complementary representatives gave the same counts. The absence of three-spaces is used only for the six-variable obstruction. The cube maps on four and six bits give multiplicities 1 and 3 with frequencies 5 and 10, and 9 and 13 with frequencies 42 and 21. These checks illustrate the hyperplane and fourth-moment identities. The general theorems use written proofs.

The [scalar checks](check_scalars.py) enumerate the small Boolean functions and field-line examples detailed in [the supplement](scalars.md). They test the weight and character estimates separately from the triple counts.

Author-checked on homelab. No independent mathematical review or Lean verification. This partial publication uses the [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) and leaves [the discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/1753) open.
