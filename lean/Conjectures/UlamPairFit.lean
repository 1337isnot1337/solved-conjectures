import Conjectures.UlamTwoSetup

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable {t : ℝ}

/-- Numerical budgets for the two alternative lifting arguments. -/
structure Budget (n m : ℕ) (t : ℝ) (r s h : ℕ) : Prop where
  big : Big n m t
  pr : 0 < r
  ps : 0 < s
  low : t*log n ≤ (r:ℝ)*s
  high : 100*log n*r ≤ t
  cap : (s:ℝ) ≤ (log n)^4
  room : r*s ≤ h
  trim : ⌈t*log n⌉₊*s ≤ h
  maxh : (h:ℝ) ≤ 2*t*(log n)^5
  del : 2*(r:ℝ)*(s+2)*(n*(log n)^2) ≤ m
  small : 10000*t*(log n)^7 ≤ n

theorem large (u : Big n m t) (mid : Middle n t) : 10000*t*(log n)^7 ≤ n := by
  have p := u.pt
  have l := u.pl
  have q : 10000*(log n)^8 ≤ t := by
    linarith [u.saving (d:=8) (by decide),show 0 ≤ (log n)^8 by positivity]
  have ht : 1 ≤ t := by linarith [u.saving (d:=0) (by decide)]
  apply le_of_mul_le_mul_right _ l
  calc
    _ = 10000*(log n)^8*t := by ring
    _ ≤ t*t := mul_le_mul_of_nonneg_right q p.le
    _ ≤ t^3 := by rw [← sq]; exact pow_le_pow_right₀ ht (by decide)
    _ ≤ _ := mid.2

theorem budget (u : Big n m t) (mid : Middle n t) (lg : 20 ≤ log n) :
    ∃ r s h, Budget n m t r s h := by
  obtain ⟨r,lo,hi,_⟩ := u.threshold
  let s := ⌊(log n)^4⌋₊
  let b := ⌈t*log n⌉₊
  have l := u.pl
  have p := u.pt
  have cap : (s:ℝ) ≤ (log n)^4 := Nat.floor_le (by positivity)
  have fl : (log n)^4 < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have ls : 400 ≤ (log n)^2 := by nlinarith
  have a : 200*(log n)^2 ≤ (s:ℝ) := by nlinarith [sq_nonneg ((log n)^2-200)]
  have pr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at lo
    exact p.not_ge lo
  have ps : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  have le : (r:ℝ) ≤ t := by nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have tl : t ≤ t*log n := le_mul_of_one_le_right p.le (by linarith)
  have rb : r ≤ b := by
    exact_mod_cast (le.trans (tl.trans (Nat.le_ceil _)) : (r:ℝ) ≤ b)
  have cb : (b:ℝ) ≤ 2*t*log n := by
    have h : (b:ℝ) < t*log n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [u.unit]
  refine ⟨r,s,b*s,u,pr,ps,?_,hi,cap,Nat.mul_le_mul_right _ rb,le_rfl,?_,?_,large u mid⟩
  · calc
      _ ≤ 200*log n*r*log n := mul_le_mul_of_nonneg_right lo l.le
      _ = (r:ℝ)*(200*(log n)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  · rw [Nat.cast_mul]
    exact (mul_le_mul cb cap (by positivity) (by positivity)).trans_eq (by ring)
  rw [u.mass]
  have su : (s:ℝ)+2 ≤ 2*(log n)^4 := by nlinarith [sq_nonneg ((log n)^2-200)]
  have small : 4*(log n)^6 ≤ t := by
    linarith [u.saving (d:=6) (by decide),show 0 ≤ (log n)^6 by positivity]
  calc
    _ ≤ 2*t*(2*(log n)^4)*(n*(log n)^2) := by gcongr
    _ = n*t*(4*(log n)^6) := by ring
    _ ≤ n*t*t := mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by ring

end Pairs

end
end Ulam
