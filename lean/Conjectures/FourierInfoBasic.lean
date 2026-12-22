import Conjectures.FourierListBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FourierDim.Info
open Finset Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

structure Law (p : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

def AC {X : Type} (p q : X → ℝ) := ∀ i, 0 < p i → 0 < q i

theorem Law.le {p : X → ℝ} (h : Law p) (i : X) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun j _ => h.nn j) (mem_univ i)).trans_eq h.mass

theorem pos_total {p : X → ℝ} (nn : ∀ i, 0 ≤ p i) (i : X) (hp : 0 < p i) :
    0 < ∑ j, p j :=
  hp.trans_le (single_le_sum (f:=p) (fun j _ => nn j) (mem_univ i))

theorem ac_total {p q : X → ℝ} (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i) (a : AC p q)
    (hp : 0 < ∑ i, p i) : 0 < ∑ i, q i := by
  by_contra! le
  have z (i : X) : p i = 0 := by
    by_contra h
    exact (pos_total nq i (a i ((np i).lt_of_ne (Ne.symm h)))).not_ge le
  simp [z] at hp

theorem tangent {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ok : 0 < x → 0 < y) (ht : 0 < t) :
    x*log t+x-y*t ≤ x*log (x/y) := by
  rcases hx.eq_or_lt with e|p
  · rw [← e]
    simp [mul_nonneg hy ht.le]
  have py := ok p
  have b := log_le_sub_one_of_pos (div_pos ht (div_pos p py))
  rw [log_div ht.ne' (div_pos p py).ne'] at b
  have h := mul_le_mul_of_nonneg_right b p.le
  rw [sub_mul, sub_mul, div_div_eq_mul_div,div_mul_cancel₀ _ p.ne'] at h
  linarith only [h]

end
end FourierDim.Info
