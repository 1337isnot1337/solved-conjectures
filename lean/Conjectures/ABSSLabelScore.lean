import Mathlib.Algebra.BigOperators.Field
import Conjectures.ABSSLabelTest

/-! With one block fixed, the score of a label is its number of forbidden partners in that block divided by twice the lower block size. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

def score (S : State G) (g : V → V) (b : ℝ) (z : V) (f : V → V) (i : V) :=
  (∑ x ∈ Y S g z, if G.L (f x) i then (1:ℝ) else 0) / (2*b)

theorem score_reads (S : State G) (g : V → V) (b : ℝ) (z : V) (f f' : V → V)
    (eq : ∀ x ∈ Y S g z, f x = f' x) : score S g b z f = score S g b z f' := by
  funext i
  unfold score
  exact congrArg (· / (2*b)) (sum_congr rfl (fun x hx => by rw [eq x hx]))

theorem score_unit (r : Rows S g b C e) (pb : 0 < b) (z : V) (f : V → V) (i : V) :
    0 ≤ score S g b z f i ∧ score S g b z f i ≤ 1 := by
  unfold score
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 2*b),one_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (r.small _)

theorem score_mean (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C)
    {z A : V} (linked : G.linked (G.g z) A)
    (f : V → V) (map : ∀ x ∈ Y S g z, f x ∈ S.part true (G.g z)) :
    ∑ i ∈ S.part true A, score S g b z f i ≤ (4*Q/B)*(S.part true A).card := by
  have Bp := budget.pB
  have bp := budget.pb
  have pp := budget.pp
  have qn := ready.sh.q0
  have cap : 2*p*Q ≤ (4*Q/B)*(S.part true A).card := by
    obtain ⟨_,_,y,hy,_⟩ := linked
    have big := ready.size y
    rw [G.mem_group.mp hy] at big
    have h := mul_le_mul_of_nonneg_left big (show 0 ≤ 4*Q/B by positivity)
    exact le_trans (by rw [div_mul_eq_mul_div,le_div_iff₀ Bp]; linarith) h
  unfold score
  rw [← sum_div,div_le_iff₀ (by positivity : 0 < 2*b),sum_comm]
  calc
    _ ≤ ∑ _ ∈ Y S g z, 2*p*Q := by
      apply sum_le_sum
      intro x hx
      obtain ⟨a,eq⟩ := G.mem_pool.mp (map x hx)
      have h := ready.forb (f x) a A (eq.symm ▸ linked)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul cap (r.small z) (Nat.cast_nonneg _) (by positivity)

end
end ABSS.Label
