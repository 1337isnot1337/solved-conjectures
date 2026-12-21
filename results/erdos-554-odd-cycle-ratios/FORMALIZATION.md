# Lean formalization of the odd-cycle ratio results

Lean source: [root module and ratio theorem](../../lean/Conjectures/Erdos554OddCycleRatios.lean), [Ramsey numbers](../../lean/Conjectures/Erdos554OddCycleRatios/Defs.lean), [adaptive guesses and one pair of blocks](../../lean/Conjectures/Erdos554OddCycleRatios/Guess.lean), [triangle lower bound](../../lean/Conjectures/Erdos554OddCycleRatios/Triangle.lean), [five-cycle upper bound](../../lean/Conjectures/Erdos554OddCycleRatios/Five.lean), [fixed odd cycles](../../lean/Conjectures/Erdos554OddCycleRatios/Cycle.lean).

The main claims of [the triangle note](triangle.md) and [the five-cycle note](five.md) are proved without extra hypotheses. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The five-cycle case of [Erdős 554](https://www.erdosproblems.com/554) remains open and is not claimed.

## Definitions

An edge-colouring is Mathlib's `SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)`, a function from the edges of the complete graph on `Fin n` to `Fin k`. Some colours may be unused. `Forces k H n` says that every such colouring has a colour class containing a copy of `H`, using Mathlib's `SimpleGraph.IsContained` (not necessarily induced).

**Lean excerpt**

```lean
noncomputable def multicolorRamsey {W : Type*} (k : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf {n | Forces k H n}
```

The theorem `exists_forces` proves the finite multicolour Ramsey theorem for every finite `H`, so this infimum is attained. The theorem `multicolorRamsey_le_iff` states that $`R_k(H)\le n`$ exactly when `Forces k H n` holds. The triangle is `(⊤ : SimpleGraph (Fin 3))` and the cycles are Mathlib's `SimpleGraph.cycleGraph`.

## Theorems

`multicolorRamsey_triangle_lower` states that there is a constant $`c\gt 0`$ with

```math
R_k(K_3)\ge\left(\frac{c\sqrt{k}}{(\log k)^3}\right)^k
```

for all sufficiently large $`k`$. The proof uses the constant $`c=1/1244160`$.

`oddCycle_ratio_tendsto_zero` states that for every fixed $`\ell\ge 3`$,

```math
\lim_{k\to\infty}\frac{R_k(C_{2\ell+1})}{R_k(K_3)}=0 .
```

`multicolorRamsey_five_le_prod` and `multicolorRamsey_five_le_factorial` state that for every $`k\ge 1`$,

```math
R_k(C_5)\le 1+10^6k^4\prod_{j=1}^k(\sqrt j+6)
\qquad\text{and}\qquad
R_k(C_5)\le 1+10^6k^4\sqrt{k!}\exp(12\sqrt k).
```

**Lean excerpt**

```lean
theorem multicolorRamsey_triangle_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    (c * √(k : ℝ) / (Real.log k) ^ 3) ^ k ≤ multicolorRamsey k (⊤ : SimpleGraph (Fin 3))

theorem oddCycle_ratio_tendsto_zero (l : ℕ) (hl : 3 ≤ l) :
    Tendsto (fun k : ℕ => (multicolorRamsey k (cycleGraph (2 * l + 1)) : ℝ) /
      (multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) : ℝ)) atTop (nhds 0)

theorem multicolorRamsey_five_le_prod (k : ℕ) (hk : 1 ≤ k) :
    (multicolorRamsey k (cycleGraph 5) : ℝ) ≤
      1 + 10 ^ 6 * (k : ℝ) ^ 4 * ∏ j ∈ Finset.Icc 1 k, (√(j : ℝ) + 6)

theorem multicolorRamsey_five_le_factorial (k : ℕ) (hk : 1 ≤ k) :
    (multicolorRamsey k (cycleGraph 5) : ℝ) ≤
      1 + 10 ^ 6 * (k : ℝ) ^ 4 * √(k.factorial : ℝ) * Real.exp (12 * √k)
```

## The upper bound used in the ratio

The written comparison cites the [bound of Axenovich, Cames van Batenburg, Janzer, Michel and Rundström](https://arxiv.org/abs/2510.17981), $`R_k(C_{2\ell+1})\le 1+(4\ell-2)^k k^{k/\ell}`$. The Lean development does not assume it. Instead `multicolorRamsey_oddCycle_le` proves, for all $`\ell,k\ge 1`$,

```math
R_k(C_{2\ell+1})\le 1+K_\ell^k\,k^{k/\ell},\qquad K_\ell=(\ell+1)(2\ell+10)^\ell .
```

The weighted deletion argument, `cycle_weight`, follows the proof of [Lemma 2.1 in their paper](https://arxiv.org/abs/2510.17981v1). Its input is a bound on the chromatic number of balls. The paper takes this from Erdős, Faudree, Rousseau and Schelp. Lean proves it with a larger constant by a path argument in breadth-first layers. The sharper constant $`4\ell-2`$ is not formalized. The limit needs only a constant depending on $`\ell`$, and `ratio_tendsto_zero_of_upper` records this comparison for any constant.

## Differences from the written proofs

* The random choice of words is a count of all assignments. The random selection of blocks is a colouring of the blocks with few conflicts, followed by averaging over the colours.
* The exponential clocks for the five-cycle are replaced by an induction which chooses the first element of an ordering by a weighted average. The random halving of the vertex set is a sum over all subsets.
* The parameters in the triangle construction differ by constant factors from those in the note. This affects only the constant $`c`$.
