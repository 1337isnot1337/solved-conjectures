# Sidon subsets of the cubes

**Partial theorem for [Erdős #1206](https://www.erdosproblems.com/1206).** There exists a single infinite set $`A`$ of positive integers for which the sums $`a^3+b^3`$ with $`a\le b`$ in $`A`$ are all distinct and, for every sufficiently large real $`x`$,

```math
|A\cap[x,2x)|\gg \frac{x^{8/9}}{(\log x)^{5/3}(\log\log x)^{2/3}}.
```

[Erdős (1980), p. 109](https://renyi.hu/~p_erdos/1980-03.pdf#page=21) asks for roots $`a_t\lt Ct`$. That is positive lower density. The theorem leaves open both this question and the finite linear lower bound. [Issue #1374](https://github.com/1337isnot1337/solved-conjectures/issues/1374) tracks the work.

**Later improvement.** [Bennet Luis Koch, version 2 of 27 December, Theorem 1](https://zenodo.org/records/25694385/files/Koch-1206-Cubes.pdf#page=1) obtains $`|A\cap[x,2x)|\asymp x^{8/9}/\log x`$ for one set and all large $x$, still allowing repeated summands. He credits the three fractions and the phase selection used here. The new argument uses even valuations at primes congruent to two modulo three and a rotating phase interval. The strengthened lower bound still falls short of positive density.

**Upper bounds.** For a set of roots in $`\{1,\ldots,N\}`$, [Bitmatico, statement 3](https://zenodo.org/records/25582645/files/paper.md) reports an asymptotic density upper bound of $`0.898372613`$, and [rolottr](https://github.com/rolottr/erdos-1206-cube-sidon-density/blob/119056aab23964645d781eb770cb272b9646d574/README.md) reports $`0.886144971`$. These computer-assisted bounds on the maximum density are compatible with both a positive limiting density and density tending to zero. We compared the statements without rerunning the certificates.

## How the construction works

The identity $`1^3+12^3=9^3+10^3`$ illustrates the difficulty. A collision can involve one root far smaller than the other three. Choosing roots with probability proportional to a negative power of their size would then give extra weight to exactly these collisions.

1. The [two-small-root estimate](two-small-roots.md) counts collisions by the second-smallest root. It follows from three conic fibrations with unequal height cutoffs.
2. The [infinite construction](infinite.md) sends every cube through the same affine map modulo one. The allowed phase intervals move with scale, so that any collision still present has its two smallest roots within a factor of eight. Fourier estimates control how many collisions survive. Independent thinning followed by deleting only the largest root of each collision leaves many roots in every half of every sufficiently large dyadic block.

See the [source and proof audit](audit.md) for scope, references and verification. The proof is written mathematics with a finite arithmetic cross-check. The proof has not received independent review.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the deterministic and algebraic steps and derives the theorem from the note's Section 4 realization, stated as an explicit hypothesis. The probabilistic and Fourier parts and the two-small-roots proposition are not formalized.

## Reproduction

From this directory run

```sh
python3 -I -O -B check.py
```

The [checker](check.py) enumerates the same set via sums and differences for second-smallest root at most 144. The largest root is then below 1728. Both enumerations found 225 collisions, including 110 primitive ones. Of the 225, 107 have largest root more than twice the second-smallest, and 45 have smallest root less than one eighth of the second-smallest. The script checks the three changes of variables, gcds, determinant minors, height and scale inequalities. These finite checks do not establish the analytic bounds.
