# Lean formalization of the Bell–Skandera theorem

The main theorem of [the written proof](PROOF.md) is fully formalized, in every degree and without assumed inputs. The final statement is `BellSkandera.bell_skandera`.

Let $`f`$ be a polynomial with natural number coefficients, constant term 1 and only real zeros. Then there is a finite simplicial complex with exactly $`a_j`$ faces of cardinality $`j`$ for every $`j \ge 0`$, where $`a_j`$ is the coefficient of $`z^j`$ in $`f`$.

**Lean excerpt**
```lean
theorem bell_skandera (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0) :
    ∃ K : Finset (Finset ℕ), (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) ∧ ∀ j, #{s ∈ K | #s = j} = f.coeff j
```

The hypothesis `hreal` says that every complex zero of $`f`$ is real. The complex `K` is a finite family of finite sets of natural numbers that contains every subset of each of its members. The case $`j = 0`$ gives exactly one face of cardinality 0, so `K` contains the empty face.

The proof uses `propext`, `Classical.choice` and `Quot.sound` and no other axioms. The finite checks are evaluated by the Lean kernel.

## Relation to the written proof

The reduction to irreducible factors, the reduction to adjacent ranks, the rounding inequality (4) and the use of two resultants follow the written proof. The four quoted inputs are proved in Lean, some of them in a weaker form, and the interpolation is replaced by a finite check of cells.

- **Kruskal–Katona.** `realizable_of_minShadow_le` proves that the inequalities at adjacent ranks give a complex. It uses Mathlib's `Finset.kruskal_katona`. Here `minShadow h n` is the least shadow size of $`n`$ distinct $`h`$-sets, written $`\partial_h(n)`$ in the written proof.
- **Newton's inequalities.** `newton` and `newton_nat` prove them from Rolle's theorem, reversal of the polynomial and the Cauchy–Schwarz inequality.
- **Trace bound.** `arith_bounds` treats $`f`$ irreducible over the integers of degree $`d \ge 4`$ and proves

```math
a_1 \ge \tfrac{87}{50}\, d, \qquad a_{d-1} \ge \tfrac{87}{50}\, d, \qquad f(1) \ge \left(\tfrac{1159}{500}\right)^d .
```

The constant 87/50 replaces 7/4 from Smyth's theorem. The proof uses an auxiliary function with ten integer polynomials of degree at most three. A verified interval check proves the two inequalities in one real variable (`trace_pointwise`, `f1_pointwise`).

- **Discrete approximation.** The theorem of Shing and Xie is replaced by bounds with a different proof, which are weaker for $`p \ge 4`$. Let $`m = \binom{y}{p}`$ with $`y \ge p`$ real. If $`(p+1)\, n \le m (y - p - \ell)`$, then $`\partial_{p+1}(n) \le m`$. This is proved for $`\ell = (p+1)/4`$ when $`p \ge 2`$ (`approx_quarter`) and for $`\ell = 2`$ when $`p \ge 6`$ (`approx_const`). The Shing–Xie bound is the case $`\ell = 1`$; `approx_quarter` contains it for $`p = 2, 3`$.
- **Linear shadow bounds.** `minShadow_psi` gives, for positive integers $`a, b`$, a computable constant $`P`$ with $`b\, \partial_{p+1}(n) \le a n + P`$ for every $`n`$.
- **Terminal rank.** The quoted terminal shadow bound is not used. The rank $`p = d-1`$ is treated together with the other ranks when $`d \ge 11`$, by a finite table for $`4 \le d \le 10`$ (`window_terminal`), and by Newton's inequalities together with the discrete approximation at $`p = 2`$ and three small cases for $`d = 3`$.

## The cell check

Put $`k = d - p`$, let $`B`$ be the normalized coefficient $`a_p / \binom{d}{p}`$ and let $`q`$ be the ratio of the next normalized coefficient to $`B`$. The structure `Window` records the lower bounds $`q^p`$, $`\tfrac{87}{50} q^{p-1}`$ and $`q^p (c/(1+q))^d`$ for $`B`$, with $`c = 1159/500`$.

For $`k \ge 2`$ and $`q \le 839/1000`$ the rounding inequality suffices. For $`k = 1`$ and $`q \le 1`$ disjoint simplices suffice. For $`q \ge 33/20`$ the discrete approximation suffices. The interval between is cut into 36 cells. On each cell a check of the discrete approximation covers $`k \ge 25`$ with every rank $`p \ge 2`$, and $`k \le 24`$ from an explicit rank on (`cellChk_sound`). The remaining pairs $`(p, k)`$ with $`k \le 24`$ are finite in number. Apart from $`k = 1`$ with $`p \le 9`$, each cell is covered either by a linear shadow bound from the list in `WindowData.lean` or by a check of the discrete approximation at that pair. The case $`k = 1`$ with $`p \le 9`$ is the terminal table above and degree three.

## Credit

The auxiliary function method for the trace bound is due to Smyth and was developed further by Flammang. The arithmetic estimates, the rounding inequality and the overall plan come from the written proof and the sources listed in [the check record](CHECKS.md). No Lean code was copied from other projects.

## Not covered

The final section of the written proof, on the equivalent Mu–Welker inequalities, is not formalized. The constant 7/4 and the Shing–Xie theorem for $`p \ge 4`$ are not proved, because the theorem does not need them.

Lean sources: [main file](../../lean/Conjectures/BellSkandera.lean), [complexes and Kruskal–Katona](../../lean/Conjectures/BellSkandera/Complex.lean), [rounding](../../lean/Conjectures/BellSkandera/Rounding.lean), [cascade bound](../../lean/Conjectures/BellSkandera/Cascade.lean), [discrete approximation](../../lean/Conjectures/BellSkandera/Approx.lean), [linear shadow bounds](../../lean/Conjectures/BellSkandera/LinearBound.lean), [Newton's inequalities](../../lean/Conjectures/BellSkandera/Newton.lean), [real-rooted polynomials](../../lean/Conjectures/BellSkandera/RealRooted.lean), [interval checker](../../lean/Conjectures/BellSkandera/Interval.lean), [its data](../../lean/Conjectures/BellSkandera/CertData.lean), [one-variable inequalities](../../lean/Conjectures/BellSkandera/Analytic.lean), [arithmetic of the zeros](../../lean/Conjectures/BellSkandera/Arith.lean), [arithmetic estimates](../../lean/Conjectures/BellSkandera/Dual.lean), [irreducible factors](../../lean/Conjectures/BellSkandera/Factor.lean), [ratio windows](../../lean/Conjectures/BellSkandera/Window.lean), [window data](../../lean/Conjectures/BellSkandera/WindowData.lean), [window checks](../../lean/Conjectures/BellSkandera/WindowCheck.lean), [normalized coefficients](../../lean/Conjectures/BellSkandera/Normalized.lean).
