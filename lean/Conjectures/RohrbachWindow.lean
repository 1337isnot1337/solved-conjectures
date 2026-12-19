import Conjectures.RohrbachCore
import Mathlib.Algebra.BigOperators.Intervals

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def conv (u v : ℕ → ℝ) (s : ℕ) := ∑ i ∈ range (s+1), u i * v (s-i)

def translate (t : ℕ) (u : ℕ → ℝ) (i : ℕ) := if t ≤ i then u (i-t) else 0

def window (m : ℕ) (u : ℕ → ℝ) (i : ℕ) := ∑ t ∈ range m, translate t u i

theorem conv_comm (u v : ℕ → ℝ) : conv u v = conv v u := by
  funext s
  rw [conv,conv,← sum_range_reflect (fun i => u i * v (s-i)) (s+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show s+1-1-i=s-i by omega,show s-(s-i)=i by omega,mul_comm]

theorem translate_zero (u : ℕ → ℝ) (hi : i < t) : translate t u i = 0 :=
  ite_eq_right (by omega)

theorem conv_translate (t : ℕ) (u v : ℕ → ℝ) (s : ℕ) :
    conv (translate t u) v s = translate t (conv u v) s := by
  by_cases hs : t ≤ s
  · rw [translate,ite_eq_left hs,conv,conv]
    conv_lhs =>
      enter [1]
      rw [show s+1=t+(s-t+1) by omega]
    rw [sum_range_add,sum_eq_zero (s:=range t)
      (fun i hi => by rw [translate_zero u (mem_range.mp hi),zero_mul]),zero_add]
    exact sum_congr rfl fun i _ => by
      rw [translate,ite_eq_left (by omega : t ≤ t+i),show t+i-t=i by omega,
        show s-(t+i)=s-t-i by omega]
  rw [translate_zero _ (show s < t by omega),conv]
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.mp hi
  rw [translate_zero u (show i < t by omega),zero_mul]

theorem conv_window (m : ℕ) (u v : ℕ → ℝ) :
    conv (window m u) v = window m (conv u v) := by
  funext s
  rw [conv,window]
  simp only [window,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => conv_translate t u v s

theorem square_window (m : ℕ) (u : ℕ → ℝ) :
    square (window m u) = window m (window m (square u)) := by
  change conv (window m u) (window m u) = window m (window m (conv u u))
  rw [conv_window,conv_comm u,conv_window]

end
end Rohrbach
