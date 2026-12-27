# Lean formalization: families without weak Δ-systems of three sets

Source: [`ErdosWeakDeltaSystems.lean`](../../lean/Conjectures/ErdosWeakDeltaSystems.lean), namespace `ErdosWeakDeltaSystems`.

The theorem of the [written proof](PROOF.md) and its four-cycle example are checked in Lean: the finite construction, the upper bound for binary trees with nested cores, the sharp constant $`\sqrt 2`$ within that model, and the answer to the p. 312 question of Erdős and Szemerédi for sets of size $`\lfloor(\log n)^2\rfloor`$, for every logarithm base greater than one. The permitted axioms `propext`, `Classical.choice` and `Quot.sound` are the only ones used.

## Definitions

* `IsWeakDeltaTriple A B C`: three distinct subsets of `Fin n` with equal pairwise intersection sizes.
* `IsAdmissible k F`: every member of `F` has size `k` and `F` contains no weak Δ-triple.
* `weakMax n k`: the maximum size of an admissible family, written $`G(n,k,3)`$.
* `CoreTree n`: a finite binary tree with a set at each leaf and a core at each internal node. `CoreTree.Valid k` says that leaf sets have size $`k`$, each core is contained in both child cores, and every intersection across a split is smaller than both child cores. Validity forces the leaf sets to be distinct.
* `treeMax n k`: the maximum number of leaf sets of a valid tree, written $`B(n,k)`$ (zero if there is no valid tree).

## Theorems

**Lean excerpt**

```lean
theorem treeMax_le_weakMax (n k : ℕ) : treeMax n k ≤ weakMax n k

theorem logb_treeMax_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Real.logb 2 (treeMax n k) ≤ Real.sqrt (2 * k * Real.logb 2 n)

theorem two_pow_le_treeMax {n k b d : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hb : b = Nat.log 2 (n / k)) (hL : L = b - Real.logb 2 k)
    (hddef : d = ⌊Real.sqrt (2 * k * L) - b - 1⌋₊) (hL0 : 0 < L) (hd : 1 ≤ d) :
    2 ^ d ≤ treeMax n k
```

The next three theorems take any `k : ℕ → ℕ` with the two hypotheses $`k(n)/\log_2 n\to\infty`$ and $`\log_2 k(n)/\log_2 n\to0`$, here named `hlarge` and `hsmall`.

**Lean excerpt**

```lean
theorem tendsto_logb_treeMax :
    Tendsto (fun n : ℕ => Real.logb 2 (treeMax n (k n)) /
      Real.sqrt (k n * Real.logb 2 n)) atTop (𝓝 (Real.sqrt 2))

theorem eventually_lower_weakMax (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (Real.sqrt 2 - ε) * Real.sqrt (k n * Real.logb 2 n) ≤ Real.logb 2 (weakMax n (k n))

theorem tendsto_logb_weakMax_div :
    Tendsto (fun n : ℕ => Real.logb 2 (weakMax n (k n)) / Real.logb 2 n) atTop atTop
```

For fixed real $`\beta\gt1`$, $`r\gt1`$ and any real $`C`$, with all large $`n`$:

**Lean excerpt**

```lean
theorem pow_lt_weakMax_floor {β r : ℝ} (hβ : 1 < β) (hr : 1 < r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ C < weakMax n ⌊(Real.logb β n) ^ r⌋₊
```

`pow_lt_weakMax_ceil` is the same statement with the ceiling, and `const_mul_pow_lt_weakMax_floor` gives $`c\,n^r\lt G(n,\lfloor(\log_\beta n)^r\rfloor,3)`$ for every real $`c`$ and all large $`n`$. `growth_of_near_pow` shows that any function within one of $`(\log_\beta n)^r`$ satisfies both growth hypotheses. `eventually_lower_treeMax_sq` gives

```math
\log_2 B\bigl(n,\lfloor(\log_2 n)^2\rfloor\bigr)\ge(\sqrt2-\varepsilon)(\log_2 n)^{3/2}
```

for every $`\varepsilon\gt0`$ and all large $`n`$.

`fourCycle_admissible` says that the four edges of a four-cycle on `Fin 4` form an admissible family with $`k=2`$, and `fourCycle_no_tree` that no valid tree has them as its leaf family.

`eventually_lower_weakMax_sq` states the squared-logarithm bound with its explicit constant for all weak $`\Delta`$-free families. `triangle_weak_not_sunflower` and `IsAdmissible.no_sunflower` record the comparison with sunflowers.

## Difference from the written proof

The lower bound follows the written construction: binary linear prefix maps and a union bound, counted over all choices of the matrices.

The upper bound replaces conditional entropy by an equivalent direct count. For each threshold $`t`$, every leaf gets a set of its last-entering points and a weight equal to the product of branching proportions over the splits of weight more than $`t`$. Leaves with the same set have total weight at most one (`CoreTree.sum_exp_le`). Jensen's inequality for the exponential then gives the estimate that the written proof derives from entropy.

## Not covered

Nothing is claimed about an upper bound for $`G(n,k,3)`$, about its optimal growth, or about families with varying set sizes; the written proof leaves these open too. The historical comparisons and the separate short argument in [REVIEW.md](REVIEW.md) are not formalized.
