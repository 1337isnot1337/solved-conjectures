import Conjectures.ZakGraphPacking.SquareDense

/-!
# One almost universal vertex

`square_low`: under the edge bounds of the square theorem the graphs pack when `G` has a vertex of
degree `n - s` with `s` small compared with `n` and the maximum degree of `H` stays away from `n`.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

universe u v

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β}

/-- **One almost universal vertex.** -/
theorem square_low {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ) (v : α) (s : ℕ), N ≤ n → Fintype.card α = n →
      Fintype.card β = n → G.degree v + s = n → 4 ≤ s → (s : ℝ) ≤ ε / 4 * n →
      (∀ a, G.degree a + s ≤ n) → (∀ y, H.degree y + s ≤ n) →
      (∀ y, (H.degree y : ℝ) ≤ (1 - b) * n) →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ 2 * (n - s) + (s - 1) * √s → Packs G H := by
  obtain ⟨N1, hN1⟩ := pack_isolated_large.{u, v}
  obtain ⟨N2, hN2⟩ := pack_sparse.{u, v} hε hε1 (θ := ε / 4) (by positivity) hb
  obtain ⟨N3, hN3⟩ := pack_dense.{u, v} hε hε1 hb hb1
  obtain ⟨N4, hN4⟩ := exists_nat_ge (10 / ε)
  refine ⟨N1 + N2 + N3 + N4, ?_⟩
  intro α β _ _ G H n v s hn cα cβ hv hs hsn dG dH dH' he hsq
  have u1 : (10 : ℝ) ≤ ε * n := by
    have : 10 / ε ≤ (n : ℝ) := hN4.trans (by exact_mod_cast (by omega : N4 ≤ n))
    rw [div_le_iff₀ hε] at this; linarith
  by_cases hiso : ∀ y, 1 ≤ H.degree y
  · by_cases hH : (H.edgeFinset.card : ℝ) ≤ (1 - ε / 4) * n
    · exact hN2 α β G H n v s (by omega) cα cβ hv hs hsn dG dH' hiso hH he
    · exact hN3 α β G H n v s (by omega) cα cβ hv hs hsn dH' hiso (not_le.mp hH).le he hsq
  · push Not at hiso
    obtain ⟨x, hx⟩ := hiso
    refine hN1 α β G H n v x (by omega) cα cβ (fun w hw => ?_)
      (fun a => by have := dG a; omega) (fun a => by have := dH a; omega) ?_
    · have := (H.degree_pos_iff_exists_adj x).mpr ⟨w, hw⟩
      omega
    · have a1 : (G.degree v : ℝ) + s = n := by exact_mod_cast hv
      have a2 : (G.edgeFinset.card + H.edgeFinset.card + 5 : ℝ) ≤ 2 * n + G.degree v := by
        nlinarith
      exact_mod_cast a2

end

end ZakGraphPacking
