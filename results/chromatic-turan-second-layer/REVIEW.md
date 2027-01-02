# Checks and scope

The target in [issue #1458](https://github.com/1337isnot1337/solved-conjectures/issues/1458) is the adjacency spectral maximum under a clique upper bound and a chromatic lower bound. The explicit theorem treats $`k=s-r\ge2`$ and $`3r\ge4k`$ for sufficiently large order. The general algorithm allows arbitrary fixed $`s\gt r\ge2`$. See the [source comparison](PRIOR.md).

## Mathematical checks by the author

- The repeated-class argument moves one vertex only when its old class has another copy. Thus every move preserves the required chromatic lower bound. For edges the secondary objective selects an optimizer. The proof makes no uniqueness claim for edge optimizers.
- In the finite type test one must exclude cliques using three or more new vertices. A graph of pairwise compatible types alone need not be clique-free. The sparse expansion removes all triangles off the base while retaining edges between every pair of large subsets in allowed pairs.
- The branching bound uses saturation. The coloring obstructions in the forest argument require no saturation. They give necessary marks at both endpoints and at the middle of each two-edge path, and each charged loss determines its path.
- The spectral expansion first identifies a coefficient of order $`1/n`$. Integrality and a uniform finite bound on descriptions let strict differences in this coefficient decide the comparison. Ties are resolved separately using the block resolvent. In particular the mixed fourth-order term for the three-part block is negative, whereas the mixed third-order term for a pentagon is positive.

## Checks on the path extension

For each exceptional edge, a single color class using it is confined to one side of its tree cut. This is the reason the orientation argument works. A forest need not be a union of stars. Trying to recolor both ends of an interior path with the same private exceptional color can create a monochromatic edge. In the four-part block the odd paths in the coloring table rule out that shortcut.

In the cost inequality the same extra vertex may be used for more than one neighboring root. The accounting charges disjoint edges at those roots. The selected vertices alone account for $`M_0`$, and pairs between two unselected vertices contribute a nonnegative remainder. For paths with at most three edges the two internal roots, when present, have disjoint neighbor sets. This extra restriction is used only to analyze equality, after the general lower bound.

## Exact arithmetic

Run `python3 verify.py` from this directory. [The program](verify.py) uses the Python standard library and raises an exception if a comparison fails. The integer recurrence checks the eight differences of resolvents through their first nonzero terms. A coefficient of order $`j`$ is polynomial of degree at most $`j+1`$ in $`g`$. Six evaluations prove each identity through order four. Values outside the analytic domain are evaluations of these polynomials only.

The finite block and edge checks are supporting tests. They use one vertex per ordinary cell for clique and coloring checks, and six or seven vertices per independent part for edge counts. They cover $`2\le k\le10`$, $`\lceil4k/3\rceil\le r\le3k`$ and every residue modulo $`r`$ in this range. The run on 11 December 2026 returned

```text
All eight polynomial comparisons passed at six distinct integer points.
P has clique number 2 and chromatic number 3.
D has clique number 3 and chromatic number 5.
Q has clique number 4 and chromatic number 7.
Edge count passed for 1479 joins covering all tested residues.
```

## Second internal check, 11 December 2026

A second Codex session reviewed the [original research package](https://github.com/1337isnot1337/solved-conjectures/tree/a3c3fcc1ecccd1666d00588686041c1457ff7956/research/chromatic-turan-second-layer) for publication. It rechecked the sparse realization of types, the effective bounds on singletons, the colors at the middle and endpoints of each path, the rounding argument and the signs deciding the last spectral ties. It also reran the verifier. The same session then developed and self-checked the [extension](PATHS.md).

For a separate exact calculation of the eight comparisons in [the original calculation](SPECTRAL.md#3-comparing-the-remaining-ties) and [the extension](PATHS.md#6-resolvent-comparisons-for-the-final-ties), let $`D`$ be the diagonal matrix of cell sizes and $`K`$ the cell nonadjacency matrix there. The matrix determinant lemma gives

```math
 1+R_H(\lambda)
 =\frac{\det(\lambda I+(K+\mathbf{1}\mathbf{1}^T)D)}
 {\det(\lambda I+KD)}.
```

For each $`r=3,\ldots,8`$ set $`\lambda=(r-1)p`$, so $`g=1/r`$. For each of the fourteen block variants with $`h`$ cells, both determinants are polynomials of degree at most $`h`$ in $`p`$. Evaluate them by integer elimination at $`p=4,\ldots,4+h`$, interpolate, and divide the resulting polynomials in descending order. Express the coefficients in powers of $`1/\lambda`$ and compare the eight differences through their claimed leading orders. All leading terms and lower-order zeros agreed at all six points. This calculation avoids the coefficient recurrence in the verifier.

These are internal checks of a written proof. There has been no external mathematical review or peer review. A partial [Lean formalization](FORMALIZATION.md) proves all theorems except the computability statements and one remark on ties. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to the publication process.
