import Conjectures.ABSSRejectCount

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

/-- Each rejected row has probability at least a quarter of keeping both
itself and a fixed conflicting witness in the required halves of the split. -/
theorem cut (P : V → V → ℝ) (L : Cell V → Cell V → Prop)
    (U : Finset (Cell V)) (x y : V → Option V) (t : ℝ) :
    (if t ≤ ((rejects P L U x).card:ℝ) then (1:ℝ) else 0) ≤
      8 * chance (law fair) (fun r => t/8 ≤ source P L U (mix r x y) (mix r y x)) := by
  let q : ℝ := (rejects P L U x).card
  let E (r : V → Bool) := t/8 ≤ source P L U (mix r x y) (mix r y x)
  change (if t ≤ q then 1 else 0) ≤ 8 * chance (law fair) E
  by_cases ht : t ≤ q
  · rw [ite_eq_left ht]
    by_cases hq : 0 < q
    · have upper (r : V → Bool) : captured P L U x y r ≤
          q/8 + (if E r then q else 0) := by
        split
        · exact (captured_card P L U x y r).trans (le_add_of_nonneg_left (by positivity))
        · next h =>
          have lt : source P L U (mix r x y) (mix r y x) < t/8 := lt_of_not_ge h
          exact (captured_source P L U x y r).trans (by linarith)
      have total := (captured_mean P L U x y).trans (avg_mono fair_pos upper)
      rw [avg_add,avg_const fair_total,avg_indicator] at total
      change q/4 ≤ q/8 + q * chance (law fair) E at total
      exact le_of_mul_le_mul_left (by linarith only [total]) hq
    · have all (r : V → Bool) : E r := by
        have nn : 0 ≤ source P L U (mix r x y) (mix r y x) :=
          sum_nonneg fun _ _ => by split <;> simp
        unfold E
        linarith
      rw [chance_eq]
      simp only [all,ite_true,avg_const fair_total]
      norm_num
  rw [ite_eq_right ht]
  exact mul_nonneg (by norm_num) (chance_nonneg fair_pos E)

theorem decouple (P : V → V → ℝ) (L : Cell V → Cell V → Prop)
    (U : Finset (Cell V)) {p : V → Option V → ℝ} (hp : ∀ z s, 0 ≤ p z s)
    (hs : ∀ z, ∑ s, p z s = 1) (t : ℝ) :
    chance (law p) (fun x => t ≤ ((rejects P L U x).card:ℝ)) ≤
      8 * avg (law p) (fun y => chance (law p) (fun x => t/8 ≤ source P L U x y)) := by
  rw [chance_eq,← hybrid p (fun x y => t/8 ≤ source P L U x y),← avg_mul]
  refine avg_mono (law_nonneg hp) fun x => ?_
  rw [← avg_mul]
  exact (avg_const (law_sum hs) _).symm.trans_le
    (avg_mono (law_nonneg hp) fun y => cut P L U x y t)

end
end ABSS.Reject
