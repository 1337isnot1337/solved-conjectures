import Conjectures.MooreRouteEstimate
import Conjectures.MooreRouteEntry

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem square {w p e m k : ℕ} (sum : m+p = w)
    (lo : w ≤ e+1) (hi : e ≤ w)
    (big : 2 ≤ w → m^2 ≤ k) :
    ((e:ℝ)-p)^2 ≤ (k:ℝ)+e+p := by
  have nn : 0 ≤ (k:ℝ) := by positivity
  by_cases many : 2 ≤ w
  · have cost : (m:ℝ)^2 ≤ k := by exact_mod_cast big many
    have one : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
    have d : (e:ℝ) = m+p ∨ (e:ℝ)+1 = m+p := by
      exact_mod_cast (show e = m+p ∨ e+1 = m+p by omega)
    rcases d with eq|eq
    · rw [eq]
      linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) p]
    · rw [show (e:ℝ)-p = m-1 by linarith]
      linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) p]
  · have es : (e:ℝ) ≤ 1 := by exact_mod_cast (show e ≤ 1 by omega)
    have ps : (p:ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    nlinarith [Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) (Nat.cast_nonneg (α:=ℝ) p)]

theorem as_defect (diam : G.ediam ≤ ↑(3:ℕ)) (x y : V) :
    B G 3 x y - 1 = (defect G x y:ℝ) := by
  rw [sub_eq_iff_eq_add]
  change ((ball G 3 x y).card:ℝ) = _
  exact_mod_cast (defect_add diam x y).symm

theorem Thin.point (h : Thin G) (diam : G.ediam ≤ ↑(3:ℕ)) (ht : 1 ≤ t) (x y : V) :
    (B G 3 x y - 1 - Rect.P (L G t) (R G t) (forbid G) x y)^2 ≤
      ((4*t+1:ℕ):ℝ)*defect G x y + 2*costs G t x y + (hit G t x y).card := by
  have eq := defect_eq diam x y
  have one := h x y
  have le := square (decomposition G t x y) (by omega : w G x y ≤ defect G x y + 1)
    (by omega) (h.missed diam t)
  rw [as_defect diam,← h.hit_eq ht]
  push_cast at le ⊢
  linarith only [le]

end
end MooreGap.Route
