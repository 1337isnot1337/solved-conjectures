# Audit of the parity-ordered three-label bound

## Scope and sources

[Erdős, 1984, Problem 10, p. 8](https://paperzz.com/doc/6762757/1-on-some-problems-in-graph-theory--combinatorial) asks whether the edge density of an arbitrary square-free subgraph of a binary cube has limiting upper bound $1/2$. See [problem 86](https://www.erdosproblems.com/86) and the [discussion](https://www.erdosproblems.com/forum/thread/86). [Zhou et al., Theorem 1.3, v2](https://arxiv.org/pdf/2611.27284v2) give a general bound of 0.59088405. The [theorem here](README.md) imposes parity-ordered three-label structure and allows approximation in edge edits. It gives no improvement in the general case.

The [prior-art ledger](https://github.com/1337isnot1337/solved-conjectures/blob/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/prior-art.md) and [12 December 2026 search](https://github.com/1337isnot1337/solved-conjectures/issues/1203#issuecomment-7655019242) cover the original statement, subsequent papers, preprint and proof registries, both catalogues, tracker, forum and formal-library searches. Some mirrors failed and some indexes were cached or throttled. This was a bounded search.

* [Baber](https://arxiv.org/abs/1201.3587) develops the flag method on cubes. [Magicalliuning](https://gist.github.com/Magicalliuning/98c301cef42434811ad98d127df55878/43041ccf49e485cba289c6e03a33d76dce620412) gives an upper bound of $49/88$ for the unequal-color rule. The [endpoint formulation](https://gist.github.com/Magicalliuning/70ada81fddafc6be18db3263bf4e9a65) permits unrestricted label spaces. Our theorem requires three labels per side.
* The [earlier project bound](https://github.com/1337isnot1337/solved-conjectures/blob/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/three-label-triple-bound.md) orders the endpoints by the coordinate bit. That orientation can change when the parity of the other bits changes. The present result uses the even endpoint first on every axis. The spreading of the error across blocks uses concavity after averaging with the actual fraction of axes in each block.
* The [fixed-face obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db/research/erdos-86-hypercube-turan/fixed-flag-obstruction.md) treats uncolored graphs. The lower certificate here applies only to the five stated mean matrices on legal three-colorings. Its weights need not come from consistent colorings of larger cubes.

## Reproduction

Run `python3 -I -O -B check.py` in this directory with Python 3.12. The [verifier](check.py) uses integer arithmetic throughout. No SDP solver or external package is needed. Both certificate files are inputs to the proof.

1. The [path checks](paths.json) examine all 6,561 assignments in each of the four cases. The legal counts in order are 4,412, 4,053, 3,645 and 2,932. All root matrices must have positive leading minors and satisfy the diagonal bounds.
2. The [four-face file](certificate.json) gives five matrices and 550 positive weights in canonical enumeration order. The verifier regenerates the legal orbits under origin, axis and color symmetries, checks the pointwise inequality at every representative and tests the positive definiteness of the five dual and five weighted count matrices on their listed supports.
3. The extremal upper ratio computed by the verifier is $`12657720249193464/24576000000000000`$. The lower ratio for the relaxation is $`164812850228181/319999999818976`$. Only the first ratio is used to bound cube density. The written argument accounts for sampling collisions and bad faces before returning to the full model.

[Research commit](https://github.com/1337isnot1337/solved-conjectures/commit/7bca01e1d8d4a0c8bcc3d082db29054c2ffe91db) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1203) · [Proof](README.md)

This is a computer-assisted partial result without independent mathematical review or Lean verification.
