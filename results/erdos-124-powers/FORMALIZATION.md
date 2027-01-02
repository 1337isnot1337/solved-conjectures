# Lean formalization of the Erdős 124 power-sum results

This is a **partial** formalization of the written results on the [landing page](README.md). The Lean source is the module `Conjectures.Erdos124Powers` in [Erdos124Powers.lean](../../lean/Conjectures/Erdos124Powers.lean) and its submodules in [the module folder](../../lean/Conjectures/Erdos124Powers). It uses no published theorem as a hypothesis and no claim of the note as a hypothesis. The two headline theorems, uniform density one and the count of the splits, are stated exactly in Lean but are **not** proved. Their proofs use Fourier analysis, the transport of approximate periods and the summability of overlap disagreements, and none of these is formalized. The general-sequence density theorems (quadratic, product and window criteria) are also stated but not proved. The finite-prefix lemma is proved in full, and so are the elementary steps listed below.

## Conventions

A label is a pair $`(d,j)`$ with $`d\in D`$ and $`j\ge s`$; `labelSums D s` is the set of sums of finite sets of distinct labels, the empty sum included. It is the written $`P(D)`$. The reciprocal sum `sigma D` is $`\sigma(D)`$, computed in the rationals. General sequences are functions `a : ℕ → ℕ` indexed from zero, so `a n` is the written $`a_{n+1}`$ and `S a n` is $`S_n`$. The written bounded-gap condition $`a_{n+1}\le S_n+c`$ reads `a n ≤ S a n + c`. `prefixSums a n` is $`P_n`$ and `allSums a` is $`P`$, each index used at most once. Densities are defined in [Basic.lean](../../lean/Conjectures/Erdos124Powers/Basic.lean): `HasNatDensity`, the Banach-type statements `ComplementBanachNull` and `LowerBanachAtLeast`, and `BoundedGaps`. Mathlib has no natural or Banach density, so these definitions are new.

## Proved theorems

All are in namespace `Erdos124Powers`.

* `prefixLemma : PrefixLemmaStatement`. This is the finite-prefix lemma of [the prefix density page](prefix-density.md), parts 1 to 3: a limit $`\alpha\in[0,1]`$ with the uniform lower bound in long windows, the macroscopic interval asymptotics, and natural density with the lower Banach bound when $`S_{n+1}=O(a_{n+1})`$. The Lean proof does not follow the written tiling argument. It shows that the minimal window count is superadditive and applies Fekete's lemma from Mathlib (`Subadditive.tendsto_lim`). The upper bound uses a single block of twice the prefix length.
* `labelSums_hasDensity`. For every finite $`D`$ of bases at least two with $`\sigma(D)\ge1`$ and every cutoff $`s`$, $`P(D)`$ has a positive natural density $`\alpha\le1`$ that is also a uniform lower density in long intervals. This is the application in the last section of the prefix density page. It needs no gcd hypothesis. The proof enumerates the labels in nondecreasing order (`labelSeq`, with `allSums_labelSeq`) and uses the surplus estimate.
* `two_parts_densities`: the positive densities $`\alpha_A,\alpha_B`$ named in the two-part theorem exist.
* `labelSums_boundedGaps`, `surplus`, `total_upper`: bounded gaps of $`P(D)`$ when $`\sigma(D)\ge1`$, and the two-sided estimate of the sum of the labels below $`x`$.
* `cofinite_of_two_mem`. If $`2\in D`$ and $`\gcd(D)=1`$, then $`P(D)`$ contains every sufficiently large integer. This is the landing-page paragraph on two as a base.
* `not_banachNull_of_gcd_ne_one`. If $`\gcd(D)\ne1`$ and $`s\ge1`$, the complement of $`P(D)`$ does not have Banach density zero, so the gcd hypothesis of the density-one theorem cannot be dropped.
* `labelSums_two`, `labelSums_dvd_of_powers_of_two`, `single_base_sigma`: the examples with powers of one base used in [the two-part page](two-parts.md). The last one says a family of powers of a single base $`g\ge2`$ with $`\sigma\ge1`$ forces $`g=2`$ and $`2\in D`$.
* `refSurplus_ge`, `far_path`, `far_edges_unique`, `nearby_path`: the elementary reference-surplus bound and the path constructions of [the translation page](translations.md), sections 2 and 3. The script `check_paths.py` checks the same path facts numerically.
* `boundedGaps_iff_overshoot`, `cover_of_overshoot`: bounded gaps are equivalent to $`a_{n+1}\le S_n+c`$, as stated in [the quadratic criterion](quadratic-growth.md).
* `tail_gap_bound`, `quadratic_of_doubling`, `two_sqrt_le`, `sqrt_four_add_identity`, `increment_bound`, `cover_translate_step`: the elementary steps of the quadratic and [product](product.md) criteria, including the reduction of Ruzsa's doubling condition to the quadratic one and the increment bound for $`D_k`$.
* `exists_dense_shift`, `window_K_spec`: the shift-finding step of [the window theorem](window.md) with its choice of $`K`$.
* `windowLog_of_window : WindowStatement → WindowLogStatement`: the first assertion of the window theorem follows from the general form.
* `window_restriction`: the restriction (2) on every counterexample in the window page. Under bounded gaps let $`\alpha`$ be the limit of $`\lvert P_n\rvert/(S_n+c)`$, fix $`\delta>0`$, and let $`n`$ be the number of labels below the cutoff $`x`$. For large cutoffs with $`\lvert P\cap[0,x)\rvert\ge(\alpha+\delta)x`$, the ratio $`S_n/x`$ tends to infinity and $`S_n\le Cx\log x`$ for a constant $`C`$ depending on $`\delta`$.

**Lean excerpt**

```lean
theorem labelSums_hasDensity (D : Finset ℕ) (s : ℕ) (hD : ∀ d ∈ D, 2 ≤ d)
    (hσ : 1 ≤ sigma D) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ HasNatDensity (labelSums D s) α ∧
      LowerBanachAtLeast (labelSums D s) α
```

## Stated but not proved

The following `Prop`s in [Basic.lean](../../lean/Conjectures/Erdos124Powers/Basic.lean) give the exact statements. No theorem assumes them, except that `windowLog_of_window` proves one implication between the two window statements.

* `DensityOneStatement`: uniform density one under $`\gcd(D)=1`$, $`\sigma(D)\ge1`$ and $`s\ge1`$ ([proof](density-one.md)).
* `TwoPartsStatement`: the split count $`(\alpha_A\alpha_B+o(1))z`$ for two disjoint parts ([proof](two-parts.md)).
* `QuadraticStatement`, `ProductStatement`, `WindowLogStatement`, `WindowStatement`: the general-sequence density criteria.

The displayed estimates (1) and (2) of the density-one page, the propagation estimates (3) to (7) of the translation page, the random-predecessor argument of [the overlap page](overlap.md), the reservation and surplus-translation steps of the quadratic criterion, the charging argument of the product criterion and the final combination step of the window theorem are not formalized. Neither are the example sequences on the quadratic and window pages. The results of other authors reported on the landing page (Yu, Elias, Howe, Huffman, Kohlmeyer and Kruer, Fan) and the sources cited in the proofs are not formalized and not used.

## Checks

`lake build Conjectures.Erdos124Powers` succeeds with the pinned toolchain. There is no `sorry`, no custom axiom and no native computation. Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
