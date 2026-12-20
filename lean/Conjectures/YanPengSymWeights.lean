import Conjectures.YanPengSymCounts

/-! Normalizing the class sizes converts edge counts to the
Lagrangian polynomial. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {r t q : ℕ} {G : Graph V} {F : Graph (Fin t)} {W : Finset V}
  {c : V → Fin q} {H : Graph (Fin q)}

def proportions (c : V → Fin q) (W : Finset V) (i : Fin q) : ℝ :=
  (part c W i).card / (W.card:ℝ)

theorem proportions_simplex (c : V → Fin q) (ne : W.Nonempty) :
    proportions c W ∈ simplex (Fin q) := by
  have pos : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  refine ⟨fun i => by unfold proportions; positivity,?_⟩
  unfold proportions
  rw [← sum_div,← Nat.cast_sum,sum_parts,div_self pos.ne']

theorem QuotientData.positive (h : QuotientData r F G W c H) (ne : W.Nonempty) (i : Fin q) :
    0 < proportions c W i := by
  exact div_pos (by exact_mod_cast card_pos.mpr (h.used i)) (by exact_mod_cast card_pos.mpr ne)

theorem proportions_sum (c : V → Fin q) (W : Finset V) (H : Graph (Fin q))
    (D : Finset (Fin q) → Finset (Fin q)) (k : ℕ) (size : ∀ S ∈ H, (D S).card = k) :
    (∑ S ∈ H, ∏ i ∈ D S, proportions c W i) =
    ((∑ S ∈ H, ∏ i ∈ D S, (part c W i).card : ℕ) : ℝ) / (W.card:ℝ)^k := by
  rw [Nat.cast_sum,sum_div]
  refine sum_congr rfl fun S hS => ?_
  unfold proportions
  rw [prod_div_distrib,prod_const,size S hS,Nat.cast_prod]

theorem QuotientData.poly (h : QuotientData r F G W c H) :
    (r.factorial:ℝ) * ((G.card:ℝ) / (W.card:ℝ)^r) ≤ lagPoly r H (proportions c W) := by
  rw [lagPoly,proportions_sum c W H (fun S => S) r h.uniform]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.count) (by positivity)

end
end YanPengSparsePerfection.Turan
