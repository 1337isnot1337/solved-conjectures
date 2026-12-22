import Conjectures.PCFSlackMean

/-! Both flexibility witnesses have conditional mean at least twice
the required slack. -/

namespace PCF.FirstLaw
open Finset
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
  {x : V} {f : V → Option C} {Q : ℕ} {α a : ℝ} {draw : V → W → Option C}

theorem lost_mean (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (hf : Sparse N (N x) f Q α) (hd : a^2*(Q:ℝ)^2/4 ≤ deficit N A x) :
    α^3*Q + α^3*Q ≤
      avg (fun ω => score (one (N x) (lost N A (N x) f (A x))) (N x) (proposals draw ω)) := by
  have he := h.score_mean ha.le (by linarith) hs (one (N x) (lost N A (N x) f (A x))) 1
    (one_good (fun _ _ => sdiff_subset.trans sdiff_subset))
  have hQ := h.pos
  have h1 : 0 ≤ 1 - α := by linarith
  have hm : 2*α^2 ≤ a^2/8*(1-α) := by
    calc
      2*α^2 ≤ 4*α*(1-α) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h1
  calc
    _ = 2*α^2*(α*Q) := by ring
    _ ≤ a^2/8*(1-α)*(α*Q) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = a^2*(Q:ℝ)^2/8*((1-α)*(α/Q)^1) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (lost_count ha.le hc hs hf hd)
      (by positivity)).trans he

theorem pair_mean (h : FirstLaw A Q α draw)
    (ha : 0 < α) (hb : α ≤ 1/8) (hc : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (hf : Sparse N (N x) f Q α) (hd : deficit N A x < a^2*(Q:ℝ)^2/4)
    (hg : 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)) :
    α^3*Q + α^3*Q ≤ avg (fun ω =>
      score (two (gaps N x) (outside N A (N x) f)) (N x) (proposals draw ω)) := by
  have he := h.score_mean ha.le (by linarith) hs (two (gaps N x) (outside N A (N x) f)) 2
    (two_good (fun _ => sdiff_subset))
  have hQ := h.pos
  have h1 : 0 ≤ 1 - α := by linarith
  have hm : 2*α ≤ a^2/2*(1-α) := by
    calc
      2*α ≤ 16*α*(1-α) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h1
  calc
    _ = 2*α*(α^2*Q) := by ring
    _ ≤ a^2/2*(1-α)*(α^2*Q) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = a^2*(Q:ℝ)^3/2*((1-α)*(α/Q)^2) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pair_targets ha.le hc hs h.lists hf hd hg)
      (by positivity)).trans he

end
end PCF.FirstLaw
