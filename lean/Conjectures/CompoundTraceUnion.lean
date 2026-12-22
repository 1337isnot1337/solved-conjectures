import Conjectures.CompoundTraceRational

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical
variable {Ω D : Type} [Fintype Ω] [Fintype D] {p : Ω → ℝ} {δ : ℝ}

def chance (p : Ω → ℝ) (A : Ω → Prop) :=
  ∑ ω, if A ω then p ω else 0

structure Law (p : Ω → ℝ) : Prop where
  nn : ∀ ω, 0 ≤ p ω
  total : ∑ ω, p ω = 1

theorem chance_not (h : Law p) (A : Ω → Prop) :
    chance p (fun ω => ¬ A ω) + chance p A = 1 := by
  rw [chance,chance,← sum_add_distrib,← h.total]
  refine sum_congr rfl fun ω _ => ?_
  by_cases ha : A ω <;> simp [ha]

theorem combine [Nonempty D] (h : Law p) (A : D → Ω → Prop) (B : Ω → Prop)
    (hb : ∀ ω, (∀ i, A i ω) → B ω)
    (ha : ∀ i, 1 - δ / Fintype.card D ≤ chance p (A i)) :
    1-δ ≤ chance p B := by
  have hu : chance p (fun ω => ¬B ω) ≤ ∑ i, chance p (fun ω => ¬A i ω) := by
    unfold chance
    rw [sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have hn (j : D) (_ : j ∈ univ) : 0 ≤ @ite ℝ (¬A j ω) (Classical.propDecidable _) (p ω) 0 :=
      by split
         · exact h.nn _
         exact le_rfl
    by_cases hw : B ω
    · simp only [hw,not_true_eq_false,ite_false]
      exact sum_nonneg hn
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hb ω) hw)
    rw [ite_eq_left hw]
    have hl := single_le_sum hn (mem_univ i)
    rwa [ite_eq_left hi] at hl
  have hs : (∑ i, chance p (fun ω => ¬A i ω)) ≤ δ := by
    calc
      _ ≤ ∑ _i : D, δ / Fintype.card D :=
        sum_le_sum fun i _ => by linarith [chance_not h (A i),ha i]
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  linarith [chance_not h B]

end
end CompoundTrace
