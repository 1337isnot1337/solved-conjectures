import Conjectures.YanPengSecondValue

/-! The maximum Lagrangian among F-free hosts with no clique on t−1
vertices. Every single-edge deletion of that clique attains it. -/

namespace YanPengSparsePerfection

open Finset

def secondValues (r t : ℕ) (F : Finset (Finset (Fin t))) : Set ℝ :=
  {v | ∃ (n : ℕ) (G : Finset (Finset (Fin n))),
    IsUniform r G ∧ ¬ Embeds F G ∧ ¬ Embeds (complete r (t-1)) G ∧ lagrangian r G = v}

theorem second_value (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ F : Finset (Finset (Fin t)),
      IsUniform r F → (F.card:ℝ) ≤ c*(t:ℝ)^((r:ℝ)/(r-1)) →
      ∀ e : Finset (Fin (t-1)), e.card = r →
        IsGreatest (secondValues r t F) (lagrangian r (deleted r e)) := by
  obtain ⟨c,hc,crit⟩ := shifted_criterion r hr
  refine ⟨c,hc,4*r+r*r+r.factorial+2,?_⟩
  intro t ht F hF sparse e he
  have criterion : ShiftedCriterion r t F := crit t (by omega) F hF sparse
  constructor
  · refine ⟨t-1,deleted r e,deleted_uniform _ _,?_,deleted_free he,rfl⟩
    rintro ⟨f,hf,edges⟩
    exact not_embeds_complete (r:=r) (by omega) F
      ⟨f,hf,fun D hD => mem_of_mem_erase (edges D hD)⟩
  rintro _ ⟨n,G,hG,free,no,rfl⟩
  exact criterion.second_bound hr (by omega) (by omega) he hG free no

end YanPengSparsePerfection
