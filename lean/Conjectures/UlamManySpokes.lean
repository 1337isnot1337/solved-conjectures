import Conjectures.UlamManyCorner
import Conjectures.UlamManyAsymptotic

/-! Degree bounds at a marked vertex control the support of its link. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo

def width (k n m : ℕ) := 8*B n m*(n:ℝ)^(a k+b k)

def discount (k n : ℕ) := (n:ℝ)^(-(2*(a k+b k)))/512

theorem B_pos (hn : 1 < (n:ℝ)) (hm : 0 < m) : 0 < B n m := by
  have p : 0 < (n:ℝ) := by linarith
  unfold B Many.p
  positivity

theorem B_sq (n m : ℕ) : B n m ^ 2 = (n:ℝ)^2*p n m := by
  rw [B,mul_pow,sq_sqrt (by unfold p; positivity)]

theorem disc (hn : 1 < (n:ℝ)) (k m : ℕ) :
    width k n m ^ 2 * discount k n = B n m ^ 2/8 := by
  have pn : 0 < (n:ℝ) := by linarith
  rw [width,discount,mul_pow,← rpow_mul_natCast pn.le,rpow_neg pn.le]
  push_cast
  rw [mul_comm (a k+b k)]
  have z : 0 < (n:ℝ)^(2*(a k+b k)) := by positivity
  field_simp
  ring

theorem typical (tr : Triple A) (hn : 1 < (n:ℝ)) (hm : 0 < m)
    (deg : ∀ v, (degree A v:ℝ) ≤ 4*(n:ℝ)^2*p n m*(n:ℝ)^b k)
    (many : m ≤ 8*(A.filter (corner A (B n m*(n:ℝ)^(-a k)))).card) :
    ∃ x : Fin n, ∃ Q ⊆ link A x,
      B n m ^ 2/8 ≤ Q.card ∧ ((supp Q).card:ℝ) ≤ width k n m := by
  have pn : 0 < (n:ℝ) := by linarith
  have pb := B_pos hn hm
  let z := B n m*(n:ℝ)^(-a k)
  obtain ⟨v,high,sub⟩ := many_tied (by exact_mod_cast pn) many
  refine ⟨v,tied A z v,filter_subset _ _,?_,?_⟩
  · have c : (m:ℝ) ≤ 8*((n:ℝ)*(tied A z v).card) := by exact_mod_cast high
    rw [B_sq,show (n:ℝ)^2*p n m = m/(n:ℝ) by unfold p; field_simp,div_div,div_le_iff₀ (by positivity)]
    linarith only [c]
  refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
  apply (mul_le_mul_iff_left₀ (show 0 < z by unfold z; positivity)).mp
  have eq : width k n m * z = 8*(n:ℝ)^2*p n m*(n:ℝ)^b k := by
    unfold width z
    rw [rpow_add pn,rpow_neg pn.le,show 8*(n:ℝ)^2*p n m = 8*(B n m)^2 by
      rw [B_sq]; ring]
    field_simp
  rw [eq]
  exact (heavy_partners tr v z).trans (by linarith only [deg v])

end
end Ulam.Many
