import Conjectures.UlamOddAlignSwitching

namespace Ulam.Odd.Align
open Finset Function PCF
open scoped Classical
noncomputable section

def excess (k m : ℕ) : ℝ := max 0 ((m:ℝ) + 1 - k)

variable {Ω : Type} [Fintype Ω] {Y : Ω → ℕ} {k : ℕ} {μ : ℝ}

theorem tail_one (Y : Ω → ℕ) : tailMass Y 1 = avg (fun ω => (Y ω:ℝ)) := by
  unfold tailMass
  congr 1
  funext ω
  by_cases h : 1 ≤ Y ω
  · simp [h]
  simp [show Y ω = 0 by omega]

theorem tail_next (Y : Ω → ℕ) (i : ℕ) :
    tailMass Y i = tailMass Y (i+1) + i * prob (fun ω => Y ω = i) := by
  rw [tailMass,tailMass,prob,← avg_mul,← avg_add]
  congr 1
  funext ω
  rcases lt_trichotomy (Y ω) i with e|e|e
  · simp [e.ne,not_le.mpr e,show ¬i+1 ≤ Y ω by omega]
  · simp [e]
  simp [e.ne',e.le,show i+1 ≤ Y ω by omega]

theorem tail_last (Y : Ω → ℕ) (lo : 1 ≤ k) :
    tailMass Y k ≤ k * avg (fun ω => excess k (Y ω)) := by
  rw [tailMass,← avg_mul]
  apply avg_mono
  intro ω
  unfold excess
  split
  · next h =>
    have a : (1:ℝ) ≤ k := by exact_mod_cast lo
    have b : (k:ℝ) ≤ Y ω := by exact_mod_cast h
    rw [max_eq_right (by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  exact mul_nonneg (by positivity) (le_max_left _ _)

theorem recurrence (p : 0 < μ) (lo : 1 ≤ k)
    (step : ∀ i < k, μ/2 * prob (fun ω => Y ω = i) ≤ tailMass Y (i+1)) :
    avg (fun ω => (Y ω:ℝ)) ≤ k * (1+2*k/μ)^(k-1) * avg (fun ω => excess k (Y ω)) := by
  let F := 1+2*(k:ℝ)/μ
  have fp : 0 ≤ F := by unfold F; positivity
  have jump (i) (h : i < k) : tailMass Y i ≤ F * tailMass Y (i+1) := by
    have a := step i h
    let v := prob (fun ω => Y ω = i)
    have b : (i:ℝ)*v ≤ (k:ℝ)*v := mul_le_mul_of_nonneg_right
      (by exact_mod_cast h.le) (prob_nonneg _)
    rw [tail_next]
    unfold F
    rw [add_mul,one_mul]
    refine add_le_add le_rfl (b.trans ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    have c : μ/2*v ≤ tailMass Y (i+1) := a
    linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg k)]
  have chain (i : ℕ) (hi : i < k) : tailMass Y 1 ≤ F^i * tailMass Y (i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (jump (i+1) hi) (pow_nonneg fp _))
  have a := chain (k-1) (by omega)
  rw [Nat.sub_add_cancel lo,tail_one] at a
  refine a.trans ?_
  rw [mul_comm (k:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail_last Y lo) (pow_nonneg fp _)

end
end Ulam.Odd.Align
