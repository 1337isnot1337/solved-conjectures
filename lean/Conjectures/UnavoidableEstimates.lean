import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical bounds for the three test hosts and for the sampling
probability in the dense range. -/

namespace UnavoidableEstimates
open Filter Real
noncomputable section

variable {r n m e s b : ℕ}

def Q (r : ℕ) : ℝ := 2^r * r.factorial

theorem one_le_Q (r : ℕ) : 1 ≤ Q r :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by exact_mod_cast Nat.factorial_pos r)

theorem Q_pos (r : ℕ) : 0 < Q r := zero_lt_one.trans_le (one_le_Q r)

theorem choose_lower (hn : 2*r ≤ n) : (n:ℝ)^r ≤ Q r * n.choose r := by
  have h := Nat.pow_le_choose (α:=ℝ) r n
  have hf := (div_le_iff₀ (show 0 < (r.factorial:ℝ) by positivity)).mp h
  have hn' : (n:ℝ) ≤ 2 * ((n+1-r:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n+1-r) by omega)
  calc
    _ ≤ (2*((n+1-r:ℕ):ℝ))^r := pow_le_pow_left₀ (by positivity) hn' r
    _ ≤ Q r * n.choose r := by
      rw [mul_pow]
      unfold Q
      exact (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 2^r)).trans_eq (by ring)

theorem clique (hm : 2*r ≤ m) (he : Q r * e ≤ (m:ℝ)^r) : e ≤ m.choose r := by
  exact_mod_cast (le_of_mul_le_mul_left (he.trans (choose_lower hm)) (Q_pos r))

theorem hits (hr : 1 ≤ r) (hn : 2*r ≤ n)
    (he : Q r * e ≤ (b:ℝ) * (n:ℝ)^(r-1)) : n * e ≤ b * n.choose r := by
  have h : Q r * ((n:ℝ) * e) ≤ Q r * ((b:ℝ) * n.choose r) := by
    calc
      _ = n * (Q r * e) := by ring
      _ ≤ n * ((b:ℝ) * (n:ℝ)^(r-1)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = b * (n:ℝ)^r := by rw [show (n:ℝ)^r = (n:ℝ)^(r-1)*n by
                                  rw [← pow_succ,Nat.sub_add_cancel hr]]; ring
      _ ≤ b * (Q r * n.choose r) := mul_le_mul_of_nonneg_left (choose_lower hn) (by positivity)
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left h (Q_pos r)

theorem blocks (hr : 1 ≤ r) (hs : 2*r ≤ s) (hsn : s ≤ n)
    (he : 2*Q r * e ≤ (n:ℝ) * (s:ℝ)^(r-1)) : e ≤ (n/s) * s.choose r := by
  have hpos : 0 < s := by omega
  have hfloor : n ≤ 2*(n/s)*s := by
    have h := Nat.mul_le_mul_right s (Nat.div_pos hsn hpos)
    change 1 * s ≤ n / s * s at h
    rw [one_mul] at h
    rw [mul_assoc]
    have hdiv := Nat.mod_add_div n s
    rw [mul_comm s] at hdiv
    have hmod := Nat.mod_lt n hpos
    omega
  have h : 2*Q r * e ≤ 2*Q r * (((n/s:ℕ):ℝ) * s.choose r) := by
    calc
      _ ≤ (n:ℝ) * (s:ℝ)^(r-1) := he
      _ ≤ (2*((n/s:ℕ):ℝ)*s) * (s:ℝ)^(r-1) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hfloor) (by positivity)
      _ = 2*((n/s:ℕ):ℝ)*(s:ℝ)^r := by
        rw [show (s:ℝ)^r = (s:ℝ)^(r-1)*s by rw [← pow_succ,Nat.sub_add_cancel hr]]; ring
      _ ≤ 2*((n/s:ℕ):ℝ)*(Q r * s.choose r) :=
        mul_le_mul_of_nonneg_left (choose_lower hs) (by positivity)
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_left h (mul_pos (by norm_num) (Q_pos r))

theorem density_gap (r : ℕ) {ε C : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e:ℝ) ≤ C * (n:ℝ)^((r:ℝ)-ε) →
      (n:ℝ)^(ε/2) * e ≤ n.choose r := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (Q r*C)),
    eventually_ge_atTop (2*r),eventually_gt_atTop 0] with n hn hn' hn''
  intro e he
  have hp : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (Q_pos r)
  calc
    _ ≤ Q r * ((n:ℝ)^(ε/2) * (C * (n:ℝ)^((r:ℝ)-ε))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (Q_pos r).le
    _ = Q r * C * ((n:ℝ)^(ε/2) * (n:ℝ)^((r:ℝ)-ε)) := by ring
    _ ≤ (n:ℝ)^(ε/2) * ((n:ℝ)^(ε/2) * (n:ℝ)^((r:ℝ)-ε)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (n:ℝ)^r := by
      rw [← rpow_add hp, ← rpow_add hp, show ε/2 + (ε/2 + (r-ε)) = (r:ℝ) by ring, rpow_natCast]
    _ ≤ _ := choose_lower hn'

end
end UnavoidableEstimates
