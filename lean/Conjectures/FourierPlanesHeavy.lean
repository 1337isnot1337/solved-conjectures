import Conjectures.FourierPlanesBasic

/-! The energy budget at one center controls two different multiplicity thresholds. -/

namespace FourierDim.Planes
open Finset Energy Real
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S T : Finset G} {a : G} {s : ℝ}

theorem level_count (pos : 0 < s) (ha : a ∈ starts S s)
    (sub : T ⊆ S.erase a) {u v : ℝ} (eq : u+v = 1.00125)
    (big : ∀ b ∈ T, s^v ≤ r S (a+b)) :
    (T.card:ℝ) ≤ s^u := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp ha
  have low : (E S a:ℝ) ≤ s^(1.00125:ℝ) :=
    le_of_not_gt fun h => out (mem_filter.mpr ⟨mem,h⟩)
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos pos v)
  rw [← rpow_add pos,eq]
  apply le_trans _ low
  unfold E
  rw [Nat.cast_sum]
  have h := sum_le_sum big
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))

theorem heavy_size (pos : 0 < s) (ha : a ∈ starts S s) :
    ((heavy S s a).card:ℝ) ≤ s^(0.50725:ℝ) := by
  unfold heavy
  apply (Nat.cast_le.mpr card_image_le).trans
  exact level_count pos ha (filter_subset _ _) (v:=0.494) (by norm_num)
    (fun _ h => (mem_filter.mp h).2)

theorem large_size (pos : 0 < s) (ha : a ∈ starts S s) :
    ((large S s a).card:ℝ) ≤ s^(0.99975:ℝ) := by
  exact level_count pos ha (filter_subset _ _) (v:=0.0015) (by norm_num)
    (fun _ h => (mem_filter.mp h).2.le)

end
end FourierDim.Planes
