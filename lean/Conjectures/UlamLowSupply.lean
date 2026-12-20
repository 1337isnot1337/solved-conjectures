import Conjectures.UlamLowBig

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

def yCost (n m : ℕ) (_ : Fin k) := 800/(s m*log n)

def xCost (n m : ℕ) (i j : Fin k) :=
  (800*(n:ℝ)^b k/n)*(if j = i then (p n m)⁻¹ else 1)

def pairCost (n m : ℕ) (i j : Fin k) :=
  (200*(n:ℝ)/m)*(if j = i then 1 else (n:ℝ)^(-a k))

variable (g : Good k n m)
include g

theorem Good.y (i j : Fin k) : 200*yCap n m i j ≤ yCost n m i*m := by
  have pn := g.pn
  have ps := g.ps
  have pl := g.pl
  unfold yCost yCap
  split
  · rw [← cube m]
    field_simp
    linarith [pow_pos ps 2]
  calc
    _ = 800*(n:ℝ)^b k/n*m := by
      unfold p
      field_simp
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_div_iff₀ pn (by positivity)]
      linarith only [g.zero]

theorem Good.x (i j : Fin k) : 200*xCap n m i j ≤ xCost n m i j*m := by
  have pn := g.pn
  have pp := g.pp
  have eq : (m:ℝ) = p n m*(n:ℝ)^3 := by rw [p,div_mul_cancel₀ _ (by positivity)]
  unfold xCost xCap
  rw [eq]
  split
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right g.nb (sq_nonneg (n:ℝ))]
  exact le_of_eq (by field_simp; norm_num)

theorem Good.pair (i j : Fin k) : 200*pairCap n i j ≤ pairCost n m i j*m := by
  have pm := g.pm
  have pn := g.pn
  unfold pairCap pairCost
  split
  · exact le_of_eq (by field_simp)
  rw [sub_eq_add_neg,rpow_add pn,rpow_one]
  exact le_of_eq (by field_simp)

omit g in
theorem scale_cost {x z : ℝ} {u : ℕ} (le : 200*x ≤ z*m)
    (positive : 0 ≤ z) (size : m ≤ 200*u) : x ≤ z*u := by
  have a : (m:ℝ) ≤ 200*u := by exact_mod_cast size
  linarith only [le,mul_le_mul_of_nonneg_left a positive]

theorem Raw.caps (a : Raw m i S) : Caps S (yCost n m) (xCost n m i) (pairCost n m i) := by
  have pn := g.pn
  have pp := g.pp
  have pl := g.pl
  have ps := g.ps
  have pm := g.pm
  have x (j) : xCap n m i j ≤ xCost n m i j*(S j).card :=
    scale_cost (g.x i j) (by unfold xCost; split <;> positivity) (a.size j)
  refine ⟨fun j => card_pos.mp ?_,fun j z => (a.y j z).trans ?_,
    fun j z => (a.x j z).trans (x j),fun j z => (a.z j z).trans (x j),
    fun j y z => (a.pair j y z).trans ?_⟩
  · have := a.size j
    omega
  · exact scale_cost (g.y i j) (by unfold yCost; positivity) (a.size j)
  exact scale_cost (g.pair i j) (by unfold pairCost; split <;> positivity) (a.size j)

end
end Ulam.Low
