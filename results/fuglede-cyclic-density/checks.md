# Checks on the common complement theorem

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

**Scope.** The assertion is about all partners of a fixed frequency set in a finite cyclic group. The density inequality is strict. The proof uses [Uyar, condition (5) and Proposition 7](https://doi.org/10.5281/zenodo.25109611). There is no computational hypothesis for the new parts. The [Lean formalization](FORMALIZATION.md) came later.

## Independent readings

Three separate OpenAI Codex sessions read the integrated seven-section argument without assuming the earlier research notes. They reported no gap. The manuscript they read had SHA-256 `6f0a0f5ffcc90fe5ba6d9b8a681dd86809a12cfc8768508ff218c92ecb120084`.

* The first reader checked the cut inequality, preservation of weighted splits when a digit is fixed, and the unit argument for lifting. The reader also checked Fourier support under adaptive choices, the two possibilities for the later matching, and the final fraction bounds. The suggestion to recall the no-packing assumption in the base case is incorporated.
* The second reader checked the two norm estimates in the original odd-prime derivation, the two types of row differences in the deletion step, both products at the intervening ancestor and the averaging that recovers equal unselected counts. This reading covered the case of a deficit in the number of splits.
* The third reader checked the projection argument, quantification over every partner and prescription, Fourier reduction after division, local orders in the four-point construction, the unique free position and the fractional endpoint.

The source comparison then identified the earlier odd-prime reduction. The final version replaces that derivation with a direct citation. Two of the readers separately compared the revised proof, SHA-256 `e4ddf2c922acba22d3ccf7a3f989d877a601cd27e8a77a986c837c306fdd5acd`, to the preceding version and the [archived TeX source of Uyar's paper](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4-artifacts.zip). Both checked that the reduction permits $`s\nmid h`$, fixes one reduced spectrum for all partners, and covers $`v=0`$. They also checked that the earlier norm and operator calculations are no longer needed. Neither found a gap. The only subsequent change renumbered equations and their references in sections 4–7. Reversing that renumbering recovered the reviewed text. The final proof has SHA-256 `5fa71396924746cea96a6f8bdd56a663f7ddaa1e692dfad4bafd3cf99a648978`.

## Checks a reader can repeat

1. At a cut, apply the two minimum valuation bounds to independently chosen classes. In the case of one missing split the slack of one in (1) is necessary. Following the column tree reverses the row numbering.
2. For a finite failed test the division by powers of $`p`$ takes place on equal weighted totals before reducing. Each quotient is the weight of a set of retained columns, so it is integral in the cyclotomic ring.
3. At a prime-power factor, the four labels $`0,u,v,v+u`$ realize the smaller order on one matching and the larger order on the other two when the order of $`u`$ is strictly smaller than that of $`v`$. The all-equal case of positive exponent needs at least four different digits. Three given labels exclude the prime two in that case, and the ambient complementary factor excludes three.
4. For the arithmetic, one can enumerate divisors $`A_0`$ of $`360`$ and coprime denominators $`1\le B_0\le A_0`$. Discard fractions at least $`30`$ or violating (6). The survivors are $`1,12,24,360/13`$. At $`360/13`$ the factor contributed by three is nine, so $`h/s=40/13`$, which is one modulo three and strictly between three and four.

Earlier research checks cover the [binary case](https://github.com/1337isnot1337/solved-conjectures/commit/3d2dc3a5166643cdf8c15f7d005d22b0b804d045), [the possible deficit in the count](https://github.com/1337isnot1337/solved-conjectures/commit/fc471b0b632eb8253c78eb7f3022ff9b30c2e2aa) and [the four-point proof](https://github.com/1337isnot1337/solved-conjectures/commit/35568cbb9e17169cae5b074fd019701ff5ab7e0f). The [source correction](https://github.com/1337isnot1337/solved-conjectures/issues/3037#issuecomment-8112196562) records the overlap of the historical density argument with Uyar's proposition.
