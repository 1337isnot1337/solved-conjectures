import Conjectures.UlamMomentBudget
import Conjectures.UlamMomentEqual

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n : ℕ} {M : Link n} {u v : ℝ}

theorem Limits.upos (h : Limits M u v) : 0 < u := by
  have m := card_pos.mpr h.live
  exact lt_of_lt_of_le (by positivity) h.edge

theorem Limits.vpos (h : Limits M u v) : 0 ≤ v := by
  obtain ⟨e,_⟩ := h.live
  have m : (0:ℝ) < M.card := by exact_mod_cast card_pos.mpr h.live
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (h.left e.1)) m

theorem prob_cell (h : Limits M u v) (e : Fin n × Fin n) :
    prob (fun w : ↥M => w.val = e) ≤ u := by
  by_cases he : e ∈ M
  · refine (prob_mono (F:=fun w => w = (⟨e,he⟩ : ↥M)) (fun _ eq => Subtype.ext eq)).trans ?_
    rw [prob_singleton,Fintype.card_coe]
    exact h.edge
  have a (w : ↥M) : w.val ≠ e := fun g => he (g ▸ w.property)
  have _ := h.live.to_subtype
  simpa [prob,a,avg_const] using h.upos.le

theorem prob_projection (h : Limits M u v) (g : Fin n × Fin n → Fin n)
    (a : Fin n) (k : ((M.filter fun e => g e = a).card:ℝ) ≤ v*M.card) :
    prob (fun w : ↥M => g w.val = a) ≤ v := by
  let U := univ.filter (fun w : ↥M => g w.val = a)
  have hc : U.card ≤ (M.filter fun e => g e = a).card := by
    apply card_le_card_of_injOn Subtype.val
    · exact fun w hw => mem_filter.mpr ⟨w.property,(mem_filter.mp hw).2⟩
    exact Subtype.val_injective.injOn
  refine (prob_mono (F:=fun w => w ∈ U) (fun w hw => mem_filter.mpr ⟨mem_univ _,hw⟩)).trans ?_
  have m : (0:ℝ) < M.card := by exact_mod_cast card_pos.mpr h.live
  rw [Embed.prob_mem,Fintype.card_coe,div_le_iff₀ m]
  exact le_trans (by exact_mod_cast hc) k

theorem Limits.prob_left (h : Limits M u v) (a) :
    prob (fun w : ↥M => w.val.1 = a) ≤ v :=
  prob_projection h Prod.fst a (h.left a)

theorem Limits.prob_right (h : Limits M u v) (a) :
    prob (fun w : ↥M => w.val.2 = a) ≤ v :=
  prob_projection h Prod.snd a (h.right a)

end
end Ulam.Moment
