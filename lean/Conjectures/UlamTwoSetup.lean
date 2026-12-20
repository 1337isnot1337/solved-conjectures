import Conjectures.UlamRegime

/-! A uniform logarithmic estimate throughout the middle range. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}


variable {t : ℝ}

structure Big (n m : ℕ) (t : ℝ) : Prop where
  pn : 0 < n
  pt : 0 < t
  two : 2 ≤ log n
  large : 1000000*(log n)^10 ≤ t
  mass : (m:ℝ) = n*t^2

theorem setup : ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {t : ℝ},
    t = sqrt ((m:ℝ)/n) → Middle n t → Big n m t := by
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have a := (isLittleO_log_rpow_rpow_atTop ((10:ℕ):ℝ)
    (show (0:ℝ) < 1/3-1/1000 by norm_num)).bound
    (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually a,
    lim.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with n h hl hn
  intro m t ht middle
  have l : 0 < log n := by linarith
  have p : 0 < (n:ℝ)^(1/3-1/1000:ℝ) := by positivity
  have small : (log n)^10 ≤ (1/1000000:ℝ)*(n:ℝ)^(1/3-1/1000:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (show 0 ≤ (log n)^10 by positivity),
      Real.norm_of_nonneg p.le] using h
  refine ⟨hn,p.trans_le middle.1,hl,by linarith only [small,middle.1],?_⟩
  rw [ht,Real.sq_sqrt (by positivity)]
  field_simp

theorem Big.pl (u : Big n m t) : 0 < log n := by linarith [u.two]

theorem Big.saving (u : Big n m t) {d : ℕ} (hd : d ≤ 10) :
    1000000*(log n)^d ≤ t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [u.two] : 1 ≤ log n) hd)
    (by norm_num : (0:ℝ) ≤ 1000000)).trans u.large

theorem Big.unit (u : Big n m t) : 1 ≤ t*log n := by
  have h := u.saving (d:=0) (by decide)
  rw [pow_zero] at h
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [u.two])

theorem Big.pm (u : Big n m t) : 0 < (m:ℝ) := by
  have pn := u.pn
  have pt := u.pt
  rw [u.mass]
  positivity

theorem Big.threshold (u : Big n m t) :
    ∃ h : ℕ, t ≤ 200*log n*h ∧ 100*log n*h ≤ t ∧ 2*(h:ℝ)*h ≤ t^2/2 := by
  let h := ⌊t/(100*log n)⌋₊
  have l := u.pl
  have p := u.pt
  have lo : (h:ℝ) ≤ t/(100*log n) := Nat.floor_le (by positivity)
  have hi : t/(100*log n) < (h:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at lo
  rw [div_lt_iff₀ (by positivity)] at hi
  have s := u.saving (d:=1) (by decide)
  rw [pow_one] at s
  refine ⟨h,by linarith,by linarith,?_⟩
  have b : 2*(h:ℝ) ≤ t := by nlinarith [u.two, Nat.cast_nonneg (α:=ℝ) h]
  nlinarith [pow_le_pow_left₀ (by positivity) b 2]

end
end Ulam.Duo
