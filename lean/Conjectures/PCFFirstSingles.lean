import Conjectures.PCFFirstOutside

/-! For a test of size at most Q, the conditional expected number
of good singleton colors is at least half the expected proposals. -/

namespace PCF.FirstLaw
open Finset Real
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {S : Finset V}
  {A : V → Finset C} {Q : ℕ} {α : ℝ} {draw : V → W → Option C}

theorem singles_mean (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1/8)
    (hs : S.card ≤ Q) {f : V → Option C} (hf : Sparse N S f Q α) :
    α/4*S.card + α/4*S.card ≤
      avg (fun ω => score (one S (outside N A S f)) S (proposals draw ω)) := by
  have he := h.score_mean ha.le (by linarith) hs (one S (outside N A S f)) 1
    (one_good (fun _ _ => sdiff_subset))
  rw [one_card,pow_one] at he
  have hc : (S.card:ℝ) * (Q - 2*α*Q) ≤ ∑ i ∈ S, ((outside N A S f i).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have hle := outside_card N A S f i
    rw [h.lists] at hle
    exact (sub_le_sub_left (hf i hi) _).trans hle
  have hQ := h.pos
  have h1 : 0 ≤ 1 - α := by linarith
  calc
    _ = (S.card:ℝ)*α*(1/2) := by ring
    _ ≤ (S.card:ℝ)*α*((1-2*α)*(1-α)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg α]
    _ = (S.card:ℝ) * (Q - 2*α*Q) * ((1-α)*(α/Q)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans he

theorem singles_tail (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1/8)
    (simple : Simple N) (deg : ∀ i, (N i).card ≤ Q) (S : Finset V) (hs : S.card ≤ Q) :
    prob (fun ω => ((singles (keep N (proposals draw ω)) S).card:ℝ) < α/4*S.card) ≤
      S.card * exp (-(α^2/16)*Q) + exp (-((α/4)^2/16)*S.card) := by
  apply h.outside_lower ha (by linarith) deg S S.card le_rfl
    (fun g => ((singles (keep N g) S).card:ℝ) < α/4*S.card) (α/4*S.card)
    (by positivity) (by linarith)
  intro f hf
  refine ⟨_,h.singles_mean ha hb hs hf,fun g hg hbad => ?_⟩
  exact (score_singles simple hg (A:=A) (fun _ _ => Subset.rfl)).trans_lt hbad

end
end PCF.FirstLaw
