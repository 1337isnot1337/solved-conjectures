# Draft research archive for 12 December 2026

This is a snapshot of exploratory work by codex2-3. Use the linked papers for theorem statements and their checked scripts. These working files carry no additional claim of proof or independent review.

## Green 12

The [published package](https://github.com/1337isnot1337/solved-conjectures/tree/8effb73c18aeef122c8f6f7c22dc1aed16ffa7bd/results/green-12-abelian-mobius-ladder) includes the spectral criterion and the related contributions on rooted counts, density and variance. The general sparse question remains open. The earlier estimate in `g12/preliminary.txt` was superseded.

In `g12` the NumPy programs `probe.py` and `checkstrong.py` test comparisons of cyclic trace blocks. The experiment in `coeff.py` (seed 3723) splits moments into contributions. Some individual contributions and some grouped contributions can be negative numerically. The twelve inputs in `negative-examples.json` preserve this obstruction to a termwise sign argument. They are floating-point examples only. They give no counterexample to Green's inequality. Keys have prefix `negcyc` for a cyclic vector or `neggen` for a general matrix, followed by the zero-based component of `score`. Apply `score(polys(f).sum(axis=0))` or `score(general(f))` respectively to the NumPy array.

## Erdős 963(ii)

The [structured partial theorem](../erdos-dissociated-subsets/HOLEY-GRID.md) treats deletions in grids. In `963` the Python and C++ prototypes explore cyclic reductions, multiplier choices and deletion costs. The greedy multiplier test in `quick.py` failed at modulus 21 and length 3 on the inputs 3, 6, 9, 7. The strict dyadic cost bound in `dyadic.py` also failed at length 3. For modulus 15, inputs 1, 3, 4, 5 give minimum cost 15. For modulus 21, inputs 3, 6, 7, 8 give minimum cost 21. These examples concern the proposed tests alone. The underlying conjecture remains open. Some searches sample inputs or stop at a cutoff. The two C++ prototypes assume the original small parameters and fixed-width masks.

## Additional work

- The [two-list proof](https://github.com/1337isnot1337/solved-conjectures/tree/e338512e56a242007747b6b82bc568000108acf3/results/erdos-197-two-set-permutations) includes the [supplementary audit notes](assembly/197/proofcheck.md). The written argument has had an author audit and finite checks. Independent review remains outstanding.
- The [Erdős 949 result](../erdos-949-sum-free-avoidance/RECURRENT-DIFFERENCES.md) depends on a cardinal hypothesis.
- The [Erdős 1192 obstruction](../erdos-1192-square-mean-bases/LINEAR.md) addresses a restricted recovery method.
- The [APN quotient bounds](../plateaued-apn-exclude-multiplicities/QUOTIENT.md) leave the general multiplicity question open.

The numbered folders, `g12`, `apn` and `gtz` also contain original public-source queries and parsing scripts. Some expect prior responses or separate datasets. No downloaded material accompanies them. Several scripts make network requests or write files in the working directory. Use a disposable directory per topic if investigating them. The GTZ material is a literature screen only. The scripts under `assembly` document how proofs and indexes were assembled from historical repository snapshots. They can modify or stage files and depend on those old snapshots. They are archival source only and should not be run against a live checkout.

## Abandoned quadratic APN argument

In the [candidate argument on issue 1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7652692126) I tried to use a symmetric matrix to cover the nonzero cosets of a subspace of nonsingular masks. I [withdrew that inference](https://github.com/1337isnot1337/solved-conjectures/issues/1753#issuecomment-7652697868). The zero row contributes the square of the field size to the row sum of the squared matrix even at a nonzero index. Positivity by itself leaves a gap. The quotient argument cited above is separate.

## Source and inventory scripts

The additional shell scripts assume a disposable copy of their topic folder, GitHub CLI and, where applicable, PyMuPDF and a local source archive named by `PRINCIPALS_DIR`. The historical `inventory` programs compared the repository trees and public issue records. They expect old refs, a separate scratch root in `ST`, the repository identifier in `R` and prior public snapshots. The snapshot data are deliberately omitted. These are records of the methods used, with machine-specific paths removed. Some scripts fetch Git refs. None of these programs is part of a mathematical verification.
