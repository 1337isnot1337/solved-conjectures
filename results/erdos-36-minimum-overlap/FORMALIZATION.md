# Lean formalization of the window-moment theorem

The Lean development covers the finite relaxation, the two-sided estimate and its rate, the reconstruction formula, the fixed-grid inequality, the two-prefix test, and the exclusion of every reweighting of the 262 listed profiles whose averaged native tent overlaps are all at most 0.382. It also proves that the three published mixtures meet this cap and are therefore excluded. No theorem assumes an unproved mathematical statement. All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Main source](../../lean/Conjectures/ErdosMinimumOverlapMoments.lean) · [Mixture theorem](../../lean/Conjectures/ErdosMinimumOverlapMoments/Mixtures.lean) · [Published mixtures](../../lean/Conjectures/ErdosMinimumOverlapMoments/PublishedMixtures.lean) · [Profile checks](../../lean/Conjectures/ErdosMinimumOverlapMoments/MixtureCheck.lean) · [Weights and cap checks](../../lean/Conjectures/ErdosMinimumOverlapMoments/PublishedMixtureCheck.lean) · [Profile data](../../lean/Conjectures/ErdosMinimumOverlapMoments/MixtureData.lean)

## Definitions

All names below are in the namespace `ErdosMinimumOverlapMoments`.

- `IsBalancedDensity f` says that `f` is measurable, takes values in $`[0,1]`$ on $`[0,2]`$, and has integral one there. `color f` gives $`f`$ and $`1-f`$ on the board, extended by zero. `overlap f t` is $`C(t)=\int f(x)g(x+t)\,dx`$ and `peak f` is its supremum over all real shifts.
- `cStar` is $`c_*`$, the infimum of `peak f` over all balanced densities.
- A table is a linear functional on Mathlib's space of real polynomials of total degree at most two in the variables $`A_0,\ldots,A_n,B_0,\ldots,B_n`$. `IsMomentTable` requires value one at the constant polynomial one, and nonnegativity on squares of affine polynomials. `IsCappedTable` adds conditions 1 and 2 of the written proof. `IsFeasible` adds the aggregate variance constraint (2).
- `momentBound n m` is $`L_{n,m}`$, the infimum of the feasible caps.
- `tentOverlap f n j` is $`(T_\Delta*C)(j\Delta)`$ with $`\Delta=2/n`$, and `centralOverlap f n` is its value at $`j=0`$. `signedCell f n i u` is $`Z_i(u)`$, `fixedMean f n i` is $`x_i`$, and `prefixMass f n k u` is $`P_k(u)`$.
- `reconstruction n m L` is the profile built from a table: step heights $`L(W_i^A)/m`$ and $`L(W_i^B)/m`$ on $`n+m`$ equal cells of $`[0,2]`$, with the missing capacity split equally between the two colors.

## Main theorems

`moment_sandwich` is the two-sided estimate (3).

**Lean excerpt**

```lean
theorem moment_sandwich {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (_hmn : m ≤ n) :
    momentBound n m ≤ cStar ∧
      cStar ≤ ((n : ℝ) * momentBound n m + 2 * m) / (n + m) + 1 / (6 * (m : ℝ) ^ 2)
```

`moment_rate` states the rate at $`m=\lceil n^{1/3}\rceil`$. `moment_rate_explicit` proves nonnegativity of the error and the bound $`5n^{-2/3}`$ for every positive $`n`$.

**Lean excerpt**

```lean
theorem moment_rate :
    (fun n : ℕ => cStar - momentBound n ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (-(2 / 3) : ℝ)
```

The other general results are as follows.

- `reconstruction_spec` is formula (4). For a table satisfying conditions 1 and 2 with cap $`U`$, the profile `reconstruction n m L` is a balanced density with peak at most $`(nU+2m)/(n+m)+T/((n+m)m^2)`$, for whatever aggregate variance $`T`$ the table has. `cStar_le_of_cappedTable` is the resulting bound on $`c_*`$.
- `phys_isFeasible` shows that the table of a balanced density is feasible with cap equal to its peak overlap.
- `secant_sandwich` is the version for the finite union of convex branches, with final term $`2/(3m^2)`$.
- `central_overlap_bound` is inequality (1). It holds for every measurable density and every positive $`n`$, without the balance condition. `central_overlap_eq_of_native` proves equality for binary profiles constant on the native cells.
- `variance_le_half_deficit` is the variance inequality for 2-Lipschitz functions with values in $`[-1,1]`$ used in (1). The Lean proof replaces the quantile rearrangement by integrating three polynomials along the path between its minimum and maximum.
- `two_prefix_test` is inequality (5) for any two prefix indices. It exhibits a direction of $`\ell^1`$ norm one whose second moment is at most $`1/12`$.

## The published step profiles

`atoms` lists the 262 profiles in the three files in `data`, in the original order, as exact rational spins on the first 96 cells. The Boolean flag in `Atom.profile` exchanges the two colors, as proved in `Atom.profile_true`.

`published_mixture_moment_gt` takes arbitrary probability weights on these profiles, in both color orientations. If every averaged native tent overlap is at most $`191/500`$, then the averaged second moment of the prefix masses at 33 and 66 is greater than $`11/125`$ in every direction of $`\ell^1`$ norm one. `published_mixture_gram_ne` concludes that no measurable density has the same prefix Gram matrix.

**Lean excerpt**

```lean
theorem published_mixture_moment_gt (w : Fin atoms.length × Bool → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1)
    (hcap : ∀ j : ℤ, ∑ a, w a * tentOverlap ((atoms.get a.1).profile a.2) 192 j ≤ 191 / 500)
    {v₁ v₂ : ℝ} (hv : |v₁| + |v₂| = 1) :
    11 / 125 < ∑ a, w a * ∫ u in (0 : ℝ)..1,
      (v₁ * prefixMass ((atoms.get a.1).profile a.2) 192 33 u +
        v₂ * prefixMass ((atoms.get a.1).profile a.2) 192 66 u) ^ 2
```

The three published mixtures are `publishedMixture 0`, `publishedMixture 1` and `publishedMixture 2`, with the source weights over $`10^9`$. They have 91, 85 and 86 profiles, and `publishedMixture_profiles` proves that together these are exactly `atoms`. `exampleWeight_sum` proves that the weights sum to one. `published_example_cap` proves that every averaged native tent overlap, at every integer lag, is at most $`191/500`$. `published_example_moment_gt` gives the second-moment bound for each of the three mixtures. `published_example_gram_ne` states the exclusion with no cap hypothesis.

**Lean excerpt**

```lean
theorem published_example_gram_ne (i : Fin 3) :
    ¬ ∃ f : ℝ → ℝ, IsDensity f ∧ ∀ k ∈ ({33, 66} : Set ℕ), ∀ l ∈ ({33, 66} : Set ℕ),
      ∫ u in (0 : ℝ)..1, prefixMass f 192 k u * prefixMass f 192 l u =
        ∑ a, exampleWeight i a * ∫ u in (0 : ℝ)..1,
          prefixMass (exampleProfile i a) 192 k u * prefixMass (exampleProfile i a) 192 l u
```

The 12 direction intervals and their lag multipliers come from `prefix-direction-cover.json`. The kernel evaluates the integer form of every branch inequality for each profile and orientation by `decide +kernel`. `orientedCheck_sound` derives the real inequalities from these checks. The caps of the three mixtures are checked the same way, and `mixture_cap_of_checked` proves that check sound.

## What is not covered

- The identification of $`c_*`$ with the limit in Erdős's discrete problem is a cited theorem of Haugland. It is not formalized and no Lean theorem uses it.
- The transcription of the JSON files into Lean literals is outside the kernel's guarantee. A script compared the 262 profiles, the three weight vectors and the 12 direction intervals with the JSON files and found them equal.
- The exact value of $`c_*`$ remains open.
