# Lean formalization of the four-uniform non-jump theorem

The module `Conjectures.Erdos1075UniformityFour` formalizes the theorem of [PROOF.md](PROOF.md). It also formalizes its consequence that $`3/32`$ is a non-jump for 4-graphs. Every declaration is in the namespace `Erdos1075UniformityFour`. The proof uses no hypotheses, no `sorry` and no custom axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem listed below.

[Lean source](../../lean/Conjectures/Erdos1075UniformityFour.lean)

## Main theorem

`main_theorem` says the following. Take any real $`\gamma>4^{-4}`$. Then there are $`\varepsilon>0`$ and $`N_0`$ such that, for every $`N\ge N_0`$, there is a family $`H`$ of subsets of `Fin N` with three properties. Every member of $`H`$ has exactly 4 elements. $`H`$ has at least $`(1+\varepsilon)(N/4)^4`$ members. Every nonempty vertex set $`S`$ contains fewer than $`\gamma\lvert S\rvert^4`$ members of $`H`$.

**Lean excerpt**

```lean
theorem main_theorem (γ : ℝ) (hγ : 1 / 4^4 < γ) :
    ∃ ε > (0:ℝ), ∃ N0 : ℕ, ∀ N ≥ N0, ∃ H : Finset (Finset (Fin N)),
      (∀ e ∈ H, e.card = 4) ∧ (1 + ε) * ((N:ℝ)/4)^4 ≤ H.card ∧
      ∀ S : Finset (Fin N), S.Nonempty → ((H.filter (fun e => e ⊆ S)).card : ℝ) < γ * (S.card:ℝ)^4
```

A simple 4-graph on $`N`$ vertices is modelled as a `Finset (Finset (Fin N))` whose members all have cardinality 4. The edges spanned by $`S`$ are the members contained in $`S`$.

## Non-jump consequence

`IsJump r α` is the classical Erdős definition of a jump, as in Frankl–Rödl. There is a $`c>0`$ with the following property. For every $`\varepsilon>0`$ and every $`t\ge r`$, every sufficiently large $`r`$-graph on $`n`$ vertices with at least $`(\alpha+\varepsilon)\binom nr`$ edges has a $`t`$-vertex set spanning at least $`(\alpha+c)\binom tr`$ edges.

**Lean excerpt**

```lean
def IsJump (r : ℕ) (α : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ ε > (0:ℝ), ∀ t ≥ r, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = r) → (α + ε) * (n.choose r : ℝ) ≤ H.card →
    ∃ S : Finset (Fin n), S.card = t ∧ (α + c) * (t.choose r : ℝ) ≤ (H.filter (fun e => e ⊆ S)).card

theorem not_isJump_three_thirtyseconds : ¬ IsJump 4 (3/32)
```

## Construction and key lemmas

- `Vtx n` is `Fin 5 ⊕ (Fin n ⊕ Fin n)`. Its vertices are $`u,v,c,x,y`$ and the lists $`a_i`$ and $`b_i`$.
- `edges T` is the explicit 4-graph of the written proof, built from a successor map `T : Fin n → Finset (Fin n)`. `edges_card` shows every edge has 4 vertices.
- `Pg E w` is the Lagrangian polynomial $`\sum_{e\in E}\prod_{z\in e}w_z`$. `Pf T w` is the polynomial $`u(P_1-Axy)+vP_2+uvxy`$ of the proof. `Pg_edges` proves `Pg (edges T) w = Pf T w`.
- `Simplex n` is the set of nonnegative weightings with total $`4`$. In these units one edge with equal weights has value $`1`$.
- `ordered_le_one` covers the ordered case. If a rank function strictly increases along `T`, then `Pf T w ≤ 1` on `Simplex n`. Its proof takes a maximizer by compactness. It then applies the first-order (KKT) conditions, the square identities, the localization and normalization, and the final scalar contradiction.
- `cycT n` is the cycle $`i\mapsto\{i+1,i+2\}`$ on `Fin (n+2)`. `cycle_bound` proves `Pf (cycT n) w ≤ 1 + 8 * Real.exp 4 / (n+2)` on the simplex. It deletes a light pair and reduces to the ordered case.
- `kap n` is the explicit integer weighting. `kap_gain` and `cycle_gain` give a weighting in the simplex with value at least $`1+1/(64(n+2)^6)`$.
- `blowup E F` replaces each vertex by a class of vertices. `blowup_card` and `blowup_sub` count its edges and its edges inside a set. The main theorem blows up a fixed cycle $`G_n`$ with balanced classes, pads to exactly $`N`$ vertices, and bounds every subset by `cycle_upper`.

## Coverage and differences from the written proof

The coverage is complete for the theorem of PROOF.md and for its non-jump assertion. There are two harmless differences.

- The upper bound for the cycle is $`1+8e^4/(n+2)`$ for the cycle on $`n+2`$ vertices, not $`1+256/(3n)`$. The proof only needs some bound tending to $`1`$.
- The hypothesis $`\gamma>4^{-4}`$ is written `1 / 4^4 < γ`.

The module does not formalize the classical lower side quoted in the README. That statement says every threshold below $`3/32`$ is a jump, so $`3/32`$ is the smallest non-jump. That argument is standard and not part of the original result.

## Checks

`lake build Conjectures.Erdos1075UniformityFour` succeeds under the repository lakefile (`-j1 -M4500`). `lake env lean -DwarningAsError=true` on the file finishes without warnings. The file ends with `#print axioms` for `ordered_le_one`, `cycle_bound`, `cycle_gain`, `main_theorem` and `not_isJump_three_thirtyseconds`. Each reports `[propext, Classical.choice, Quot.sound]`. The module is not yet imported by `lean/Conjectures.lean` or registered in the audit scripts.
