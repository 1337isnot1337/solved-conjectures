# Multicolor Steiner sails, unfinished calculations

See [the question](../multicolor-steiner-sail/README.md), [admissible matchings](../multicolor-steiner-sail/matchings.md) and [the growing-modulus construction](../multicolor-steiner-sail/large-modulus.md). The problem asks if for each fixed number of colors every sufficiently large Steiner triple system must contain a monochromatic sail. I have neither an all-color proof nor a counterexample.

## Size of a restricted family of tests

The cell translations in the quadratic construction suggest looking for a finite abelian group with a circle-valued quadratic form and a power-sized set on which every nonzero difference has score a fixed distance from zero. One can also try a bounded number of translations. Here is a limitation of testing for a nonzero residue in small powers of one prime. This is an application of the known binomial width estimate, not a new matching-vector bound. See [Cross-Characteristic Dyadic Clique Merging, Section 3](https://hexagonmath.org/pdf/2612.00564v1#page=7).

Suppose test $j$ has zero diagonal and factors as a row vector times a column vector of length $d_j$ over the integers modulo $P_j$, a power of the same prime $p$ for all tests. For one test suppress subscripts and take nonnegative integer lifts $u,v$. Over the prime field the indicator of zero is

```math
 [X^{P-1}](1+X)^{P-1+\langle u,v\rangle}.
```

Indeed $(1+X)^P=1+X^P$ in characteristic $p$, so only the exponent modulo $P$ matters for this coefficient. It is one precisely for residue $P-1$. Write $D_i=(1+X)^{v_i}-1$ and expand the product of $(1+D_i)^{u_i}$. Only multi-indices of total weight at most $P-1$ enter the coefficient. Each gives one row factor, a product of binomial coefficients in the $u_i$, times one column factor. Thus the matrix of zero indicators has rank at most

```math
 W(d,P)=\binom{d+P-1}{P-1}.
```

If the tests separate every distinct pair in a set in at least one coordinate, the entrywise product of their indicator matrices restricts to the identity. Its rank is at most the product of the widths by tensoring factors. This works even when the powers differ, since the prime field is common. Quadratic differences allow two extra coordinates by polarization.

For a fixed number of tests with dimensions and moduli each at most a constant times $`\log n/\log\log n`$, the product is $`\exp(O(\log n/\log\log n))`$ by the elementary bound $W(d,P)\le 2^{d+P}$. For symmetric separation this is also a clique bound. If the product is $K$, Turán's theorem leaves at least $`n^2/(2K)-n/2`$ uncovered pairs on $n$ indices. The exponential order in this restricted regime is consistent with the binary words in the linked construction. A stronger fixed-field and mixed-characteristic discussion already appears in [the earlier obstruction](../multicolor-steiner-sail/obstruction.md).

## Why the attempted extensions stopped

- Growing coprime moduli do not give indicator matrices over one field. The entrywise product argument above has no automatic rank interpretation across those fields. Large prime powers also make the width estimate too large.
- A tempting reduction from a large cyclic modulus cuts the integers into digits in base $B$. For modulus $B^k$, the terms of $xy/B^k$ on the digit antidiagonal with indices summing to $k-1$ have denominator $B$. But the next antidiagonal has denominator $B^2$ and products of digits as large as $(B-1)^2$. Dropping it is not a small-error step. Retaining it gives much worse width. I did not get a uniform low-rank approximation.
- Recursing on the pairs inside each cell works with fresh palettes. With an unbounded number of stages it does not keep the number of colors fixed. Reusing colors allows cross edges to supply a monochromatic triangle among the endpoints of a matching.
- Ordinary pair densities do not describe correlations on the sparse family of triples. In particular a dense-limit heuristic alone cannot justify the required independence. The product argument for induced matchings also depends on the degrees in the selected colors. A degree on the order of $`n/\log n`$ need not be linear and need not give a power saving on missing pairs.

These are obstacles to the approaches tried. The unrestricted admissible-matching problem is still open here.
