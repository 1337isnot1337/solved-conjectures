import Conjectures.RohrbachCore

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α]

def amount (f : α → ℕ) (i : ℕ) := num (fun x => f x = i)

theorem fee (f : α → ℕ) (x : α) (hz : f x ≤ z) :
    amount f (z-f x) - 1 ≤ num (fun y => pairs f z (x,y)) := by
  have h : ∀ y, f y = z - f x → pairs f z (x,y) ∨ x = y := by
    intro y hy
    by_cases he : x = y
    · exact .inr he
    exact .inl ⟨show f x + f y = z by omega,he⟩
  have hl := (num_mono h).trans (num_or _ _)
  have hm : num (fun y => x = y) ≤ 1 := num_one (fun _ hy _ hy' => hy.symm.trans hy')
  exact Nat.sub_le_iff_le_add.mpr (hl.trans (Nat.add_le_add le_rfl hm))

theorem lower_count (f : α → ℕ) (z : ℕ) :
    ∑ i ∈ range (z+1), amount f i * (amount f (z-i)-1) ≤ num (pairs f z) := by
  rw [num_pair (pairs f z)]
  conv_lhs =>
    enter [2,i,1]
    rw [amount,num_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hz : f x ≤ z
  · have hl : f x < z+1 := by omega
    simpa [Postage.Place.bit,ite_mul,hl] using fee f x hz
  have hl : ¬ f x < z+1 := by omega
  simp [Postage.Place.bit,ite_mul,hl]

/-- One spare copy per mark pays for excluding repeated labels. -/
theorem Weights.enough (p : Weights n w) (f : α → ℕ)
    (hc : ∀ i < n, (t:ℝ)*w i + 1 ≤ amount f i) (hz : z < n) :
    t^2 ≤ num (edge f z) := by
  have hl := (lower_count f z).trans (ordered_bound f z)
  have hm : 2*(t:ℝ)^2 ≤ ↑(2*num (edge f z)) := by
    calc
      _ ≤ square w z * (t:ℝ)^2 := mul_le_mul_of_nonneg_right (p.rich _ hz) (sq_nonneg _)
      _ ≤ ↑(∑ i ∈ range (z+1), amount f i * (amount f (z-i)-1)) := by
        rw [square,sum_mul,Nat.cast_sum]
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have h₁ := hc i (by omega)
        have h₂ := hc (z-i) (by omega)
        have h₃ : 0 ≤ (t:ℝ)*w (z-i) := mul_nonneg (Nat.cast_nonneg _) (p.pos _)
        have h₄ : 1 ≤ amount f (z-i) := by
          exact_mod_cast (by linarith : (1:ℝ) ≤ amount f (z-i))
        rw [Nat.cast_mul,Nat.cast_sub h₄,Nat.cast_one]
        calc
          _ = ((t:ℝ)*w i) * (t*w (z-i)) := by ring
          _ ≤ _ := mul_le_mul (by linarith) (by linarith) h₃ (Nat.cast_nonneg _)
      _ ≤ _ := Nat.cast_le.mpr hl
  have ht : 2*t^2 ≤ 2*num (edge f z) := by exact_mod_cast hm
  omega

end
end Rohrbach
