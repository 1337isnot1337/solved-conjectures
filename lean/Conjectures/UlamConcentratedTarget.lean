import Conjectures.UlamConcentratedRows
import Conjectures.UlamConcentratedBounds

/-! The concentrated branch of the labelled embedding lemma. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section


theorem concentrated {V : Type} [Fintype V] [DecidableEq V] {Q R : System V}
    {labels : Finset V → Finset V} {N : ℝ} (hn : 100 ≤ N)
    (vn : (Fintype.card V:ℝ) = N^1000) (q : Pairs Q) (r : Pairs R) (l : Labels R labels N)
    (support : ((Q.biUnion id).card:ℝ) ≤ N^336) (qsize : N^662 ≤ (Q.card:ℝ))
    (rsize : N^1658 ≤ (R.card:ℝ)) (H : Finset V) (lo : N^980 ≤ (H.card:ℝ))
    (hi : (H.card:ℝ) ≤ 2*N^980) (meet : ∀ e ∈ R, ∃ x ∈ H, x ∈ e) :
    Found Q R labels (N^336) := by
  have pn : 0 < N := by linarith
  have hp : 0 < (H.card:ℝ) := lt_of_lt_of_le (by positivity) lo
  have vp : 0 < (Fintype.card V:ℝ) := by rw [vn]; positivity
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast vp)
  let _ : Nonempty ↥H := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; exact_mod_cast hp)
  have few := threshold_loss hn (Nat.cast_nonneg _) support lo
  have limit := threshold_count hn hp vp hi vn qsize rsize
  obtain ⟨ω,best⟩ := best_count (H:=H) Q R labels ((H.card:ℝ)⁻¹/2*((Fintype.card V:ℝ)⁻¹/2)/2)
    (fun e he f hf => (div_le_div_of_nonneg_right (landing (q _ he) (r _ hf) (meet _ hf))
      (by norm_num : (0:ℝ) ≤ 2)).trans
      (charge r l hf (by linarith : 1 ≤ N) few))
  exact kept_found q r (by positivity) (limit.trans best)

end
end Ulam.Embed
