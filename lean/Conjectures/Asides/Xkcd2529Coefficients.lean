import Conjectures.Asides.Xkcd2529Series

/-! # The recurrences of the five rational series -/

namespace MarbleWalk.Sweep
open PowerSeries Perfect
noncomputable section

def value (d : Axis) (n : ℕ) := (seq d n : ℝ)
theorem nonneg (d : Axis) (n : ℕ) : 0 ≤ value d n := Nat.cast_nonneg _

def term (d : Axis) (q : Poly) (n : ℕ) :=
  ((coeff n (poly q * directional d) : ℤ) : ℝ)

theorem term_zero (d : Axis) (x : ℤ) (q : Poly) : term d (x::q) 0 = x * value d 0 := by
  rw [term,poly_cons,add_mul,mul_assoc X,map_add,coeff_C_mul,directional_at]
  change (↑(x * (seq d 0:ℤ) + coeff 0 (X * (poly q * directional d))) : ℝ) = _
  simp [coeff_zero_eq_constantCoeff,value]

theorem term_cons (d : Axis) (x : ℤ) (q : Poly) (n : ℕ) :
    term d (x::q) (n+1) = x * value d (n+1) + term d q n := by
  rw [term,poly_cons,add_mul,mul_assoc X,map_add,coeff_C_mul,directional_at,coeff_succ_X_mul]
  simp [term,value,seq]

theorem term_nil (d : Axis) (n : ℕ) : term d [] n = 0 := by simp [term,poly_nil]

theorem term_end (d : Axis) (x : ℤ) (n : ℕ) : term d [x] n = x * value d n := by
  cases n with
  | zero => rw [term_zero]
  | succ n => rw [term_cons,term_nil,add_zero]

theorem term_id {q a : Poly} {d : Axis} (h : poly q * directional d = poly a) (n : ℕ) :
    term d q n = (atDeg a n : ℝ) := by rw [term,h,poly_at]

theorem A3_rec (n : ℕ) :
    value A3.rep (n+2) = 2*value A3.rep (n+1) + value A3.rep n := by
  have h := term_id A3.identity (n+2)
  norm_num [A3.denom,A3.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h
  linarith

theorem B3_rec (n : ℕ) : value B3.rep (n+1) = 3 * value B3.rep n := by
  have h := term_id B3.identity (n+1)
  norm_num [B3.denom,B3.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h
  linarith

theorem C4_rec (n : ℕ) :
    value C4.rep (n+3) = 6*value C4.rep (n+2) - value C4.rep (n+1) := by
  have h := term_id C4.identity (n+3)
  norm_num [C4.denom,C4.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h
  linarith

theorem D4_rec (n : ℕ) :
    value D4.rep (n+7) = 10*value D4.rep (n+6) - 16*value D4.rep (n+5) +
      2*value D4.rep (n+4) + 11*value D4.rep (n+3) - 8*value D4.rep (n+2) +
      2*value D4.rep (n+1) := by
  have h := term_id D4.identity (n+7)
  norm_num [D4.denom,D4.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h
  linarith

theorem E4_rec (n : ℕ) : value E4.rep (n+1) = 4 * value E4.rep n := by
  have h := term_id E4.identity (n+1)
  norm_num [E4.denom,E4.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h
  linarith

theorem A3_base :
    value A3.rep 0 = 114 ∧
    value A3.rep 1 = 270 := by
  have h0 := term_id A3.identity 0
  have h1 := term_id A3.identity 1
  norm_num [A3.denom,A3.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h0 h1
  exact ⟨h0,by linarith⟩

theorem B3_base :
    value B3.rep 0 = 138 := by
  have h0 := term_id B3.identity 0
  norm_num [B3.denom,B3.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h0
  exact h0

theorem C4_base :
    value C4.rep 0 = 774 ∧
    value C4.rep 1 = 4426 ∧
    value C4.rep 2 = 25798 := by
  have h0 := term_id C4.identity 0
  have h1 := term_id C4.identity 1
  have h2 := term_id C4.identity 2
  norm_num [C4.denom,C4.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h0 h1 h2
  exact ⟨h0,by linarith,by linarith⟩

theorem D4_base :
    value D4.rep 0 = 1152 ∧
    value D4.rep 1 = 9576 ∧
    value D4.rep 2 = 77940 ∧
    value D4.rep 3 = 628816 ∧
    value D4.rep 4 = 5072876 ∧
    value D4.rep 5 = 40919592 ∧
    value D4.rep 6 = 330070628 := by
  have h0 := term_id D4.identity 0
  have h1 := term_id D4.identity 1
  have h2 := term_id D4.identity 2
  have h3 := term_id D4.identity 3
  have h4 := term_id D4.identity 4
  have h5 := term_id D4.identity 5
  have h6 := term_id D4.identity 6
  norm_num [D4.denom,D4.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h0 h1 h2 h3 h4 h5 h6
  exact ⟨h0,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem E4_base :
    value E4.rep 0 = 516 := by
  have h0 := term_id E4.identity 0
  norm_num [E4.denom,E4.numer,term_cons,term_end,term_zero,term_nil,atDeg] at h0
  exact h0

end
end MarbleWalk.Sweep
