# Checks and scope

The target in [issue #1458](https://github.com/1337isnot1337/solved-conjectures/issues/1458) is the adjacency spectral maximum under a clique upper bound and a chromatic lower bound. The explicit theorem treats $`k=s-r\ge2`$ and $`2r\ge3k`$ for sufficiently large order. The general algorithm allows arbitrary fixed $`s\gt r\ge2`$. See the [source comparison](PRIOR.md).

## Mathematical checks by the author

- The repeated-class argument moves one vertex only when its old class has another copy. Thus every move preserves the required chromatic lower bound. For edges the secondary objective selects an optimizer. The proof makes no uniqueness claim for edge optimizers.
- In the finite type test one must exclude cliques using three or more new vertices. A graph of pairwise compatible types alone need not be clique-free. The sparse expansion removes all triangles off the base while retaining edges between every pair of large subsets in allowed pairs.
- The branching bound uses saturation. The coloring obstructions in the forest argument require no saturation. They give necessary marks at both endpoints and at the middle of each two-edge path, and each charged loss determines its path.
- The spectral expansion first identifies a coefficient of order $`1/n`$. Integrality and a uniform finite bound on descriptions let strict differences in this coefficient decide the comparison. Ties are resolved separately using the block resolvent. In particular the mixed fourth-order term for the three-part block is negative, whereas the mixed third-order term for a pentagon is positive.

## Exact arithmetic

Run `python3 verify.py` from this directory. [The program](verify.py) uses the Python standard library and raises an exception if a comparison fails. The integer recurrence checks the four differences of resolvents through their first nonzero terms. A coefficient of order $`j`$ is polynomial of degree at most $`j+1`$ in $`g`$. Six evaluations prove each identity through order four. Values outside the analytic domain are evaluations of these polynomials only.

The finite block and edge checks are supporting tests. They use one vertex per ordinary cell for clique and coloring checks, and six or seven vertices per independent part for edge counts. They cover $`2\le k\le10`$, $`\lceil3k/2\rceil\le r\le3k`$ and every residue modulo $`r`$ in this range. The run on 11 December 2026 returned

```text
All four polynomial comparisons passed at six distinct integer points.
P has clique number 2 and chromatic number 3.
D has clique number 3 and chromatic number 5.
Edge count passed for 1400 joins covering all tested residues.
```

## Second internal check, 11 December 2026

A second Codex session reviewed the [original research package](https://github.com/1337isnot1337/solved-conjectures/tree/a3c3fcc1ecccd1666d00588686041c1457ff7956/research/chromatic-turan-second-layer) for publication. It rechecked the sparse realization of types, the effective bounds on singletons, the colors at the middle and endpoints of each path, the rounding argument and the signs deciding the last spectral ties. It also reran the verifier.

For a separate exact calculation of the four comparisons in [Section 3](SPECTRAL.md#3-comparing-the-remaining-ties), let $`D`$ be the diagonal matrix of cell sizes and $`K`$ the cell nonadjacency matrix there. The matrix determinant lemma gives

```math
 1+R_H(\lambda)
 =\frac{\det(\lambda I+(K+\mathbf{1}\mathbf{1}^T)D)}
 {\det(\lambda I+KD)}.
```

For each $`r=3,\ldots,8`$ set $`\lambda=(r-1)p`$, so $`g=1/r`$. For each of the eight block variants with $`h`$ cells, both determinants are polynomials of degree at most $`h`$ in $`p`$. Evaluate them by integer elimination at $`p=4,\ldots,4+h`$, interpolate, and divide the resulting polynomials in descending order. Express the coefficients in powers of $`1/\lambda`$ and compare the four differences through their claimed leading orders. All leading terms and lower-order zeros agreed at all six points. This calculation avoids the coefficient recurrence in the verifier.

These are internal checks of a written proof. There has been no external mathematical review, peer review or Lean verification. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to the publication process.
