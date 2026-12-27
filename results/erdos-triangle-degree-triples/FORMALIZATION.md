# Lean formalization: sharp degree bounds on one triangle

Source: [ErdosTriangleDegreeTriples.lean](../../lean/Conjectures/ErdosTriangleDegreeTriples.lean), namespace `ErdosTriangleDegreeTriples`. The written result is in [the proof](PROOF.md).

The theorem statements of the written result, including its answers to Problem 2, are proved in Lean. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

L. Caccetta, P. Erdős and K. Vijayan posed the question (1989, Problem 2). Parts of the result follow from earlier work. They proved the bound for two vertices (1989, Theorem 2) and the bound for the smallest degree (1988, Theorem 3 and Remark 1). For $`\rho\ge5/8`$ all three bounds hold together by Faudree's greedy choice and the partition of Bollobás and Nikiforov. The joins showing sharpness adapt constructions of Caccetta, Erdős and Vijayan. See [the review](REVIEW.md) for the references. The Lean proof follows the written argument and does not separate the earlier cases.

## What the definitions model

A graph of order $`n`$ is a `SimpleGraph (Fin n)`, its size is `G.edgeSet.ncard`, and degrees are taken in the whole graph. `HasTriangleDegrees G d₁ d₂ d₃` says that some triangle has degrees $`d_1\ge d_2\ge d_3`$. `Meets G a b c` says that one triangle has $`d_1\gt an`$, $`d_2\gt bn`$, $`d_3\gt cn`$. With $`\rho=2m/n^2`$, the functions `B`, `C` and the integers `L₁ n m`, `L₂ n m`, `L₃ n m` are $`B(\rho)`$, $`C(\rho)`$ and the three bounds of the written theorem. `meets_iff_labelled` shows that for $`a\ge b\ge c`$ the sorted form agrees with labeling the triangle.

## Theorems

**Exact bounds.** For $`n^2\lt 4m`$ and $`m\le\binom n2`$, `sharp_triangle_degrees` says that every graph of order $`n`$ and size $`m`$ has one triangle with $`d_i\ge L_i`$ for all three $`i`$, and that for each $`i`$ some graph of the same order and size has $`d_i\le L_i`$ on every triangle.

**Lean excerpt**

```lean
theorem sharp_triangle_degrees (n m : ℕ) (hlo : n ^ 2 < 4 * m) (hhi : m ≤ Nat.choose n 2) :
    let μ : ℝ := 2 * (m : ℝ) / (n : ℝ) ^ 2
    let B : ℝ := 2 * Real.sqrt μ - 1
    let C : ℝ :=
      if μ ≤ 5 / 8 then (2 - Real.sqrt (4 - 6 * μ)) / 3 else Real.sqrt (2 * μ - 1)
    let D₁ := ⌈(n : ℝ) * μ⌉₊
    let D₂ := ⌈(n : ℝ) * B⌉₊
    let D₃ := ⌈(n : ℝ) * C⌉₊
    (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧ D₁ ≤ d₁ ∧ D₂ ≤ d₂ ∧ D₃ ≤ d₃) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₁ ≤ D₁) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₂ ≤ D₂) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₃ ≤ D₃)
```

Related statements:

- `meets_of_mantel_succ`: every graph of order $`n`$ with more than $`n^2/4`$ edges satisfies `Meets G a b c` whenever $`a\le1/2`$, $`b\le\sqrt2-1`$ and $`c\le1/3`$.
- `feasible_iff` and `feasible_at_least_iff`: for the same $`n,m`$, every graph with exactly (or at least) $`m`$ edges satisfies `Meets G a b c` if and only if $`an\lt L_1`$, $`bn\lt L_2`$, $`cn\lt L_3`$.
- `infeasible_below`: for $`m\le\lfloor n^2/4\rfloor`$ there is a triangle-free graph of order $`n`$ and size $`m`$.
- `max_edges`: for $`k_1,k_2,k_3\lt n`$, the largest size of a graph of order $`n`$ with no triangle having all $`d_i\gt k_i`$ is $`\max\{\lfloor n^2/4\rfloor,E_1(k_1),E_2(k_2),E_3(k_3)\}`$. The ordering $`k_1\ge k_2\ge k_3`$ of the written statement is not needed. Here $`E_1,E_2,E_3`$ are as in section 4 of [the proof](PROOF.md).

**Problem 2.** `feasible_triples_iff` takes $`m_0=\lfloor n^2/4\rfloor+1`$ edges and all orders $`n`$ (orders below 3 have no such graph).

**Lean excerpt**

```lean
theorem feasible_triples_iff (a b c : ℝ)
    (_hc : 0 ≤ c) (_hcb : c ≤ b) (_hba : b ≤ a) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = n ^ 2 / 4 + 1 →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧
        a * (n : ℝ) < (d₁ : ℝ) ∧ b * (n : ℝ) < (d₂ : ℝ) ∧ c * (n : ℝ) < (d₃ : ℝ)) ↔
    a ≤ 1 / 2 ∧ b ≤ Real.sqrt 2 - 1 ∧ c ≤ 1 / 3
```

`feasible_triples_iff'` is the same without the three ordering hypotheses, and `feasible_triples_eventually_iff` requires the guarantee only for all sufficiently large orders. For one fixed order $`n\ge3`$, `fixed_order_iff` gives the conditions $`an\lt\lfloor n/2\rfloor+1`$, $`bn\lt\lceil\sqrt{8m_0}\rceil-n`$, $`cn\lt\lfloor n/3\rfloor+1`$.

**Strict edge threshold** $`2\lvert E\rvert\gt tn^2`$.

- For $`1/2\le t\lt 1`$, `strict_threshold_all` (every order) and `strict_threshold_eventually` (all large orders) give the conditions $`a\le t`$, $`b\le B(t)`$, $`c\le C(t)`$.
- For $`0\le t\lt 1/2`$, `strict_threshold_low` gives, at every large order, a graph above the threshold that misses any given demands.
- For $`t\ge1`$, `strict_threshold_empty` says that no graph is above the threshold.

**Exact density** $`2m=tn^2`$.

- `admissible_iff`: some order $`n\gt0`$ and size $`m\le\binom n2`$ realize $`t`$ exactly when $`t`$ is rational and $`0\le t\lt 1`$.
- `exact_density_low`: for $`t\le1/2`$, every such $`n,m`$ has a triangle-free graph.
- `exact_density_all` and `exact_density_eventually`: for rational $`1/2\lt t\lt 1`$, at every admissible order, or at all sufficiently large admissible orders, the conditions are $`a\le t`$, $`b\le B(t)`$, $`c\le C(t)`$, with equality only at an irrational endpoint (`Endpt`).

## Scope

The supplementary remarks are not formalized: the separate derivation of the bounds from Faudree's greedy choice for $`\rho\ge5/8`$, the graph on which a greedy choice fails, the example showing that one graph cannot always witness all three upper bounds, and the other numerical examples in [the review](REVIEW.md) and [the landing page](README.md). The degree-sum question (Problem 1 of the same paper) and longer cycles are separate questions.
