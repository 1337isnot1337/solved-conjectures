import Conjectures.CliqueFreePackingSparseMultipliers

/-!
# Parameters for the local cross estimate

Control every sparse multiplier by a single exponential depending
on the forbidden clique order. This leaves enough room in the
error bound to pass from disjoint to overlapping sets.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Sparse

variable {I : Type} {H F : SimpleGraph I} {S D : Finset I} {q : I → ℝ}
    {h s d η ε n A Λ : ℝ} {r : ℕ}

def amplitude : ℕ → ℝ
  | 0 => 1
  | r+1 => 24 + 2*amplitude r

theorem amplitude_pos (r : ℕ) : 0 < amplitude r := by
  induction r with
  | zero => exact zero_lt_one
  | succ r ih => rw [amplitude]; positivity

theorem ceiling_le (r : ℕ) (hh : 32 ≤ h) (he : exp (-16*h) ≤ ε) (he' : ε ≤ 1/2) :
    ceiling r ε ≤ exp (amplitude r*h) := by
  induction r generalizing h ε with
  | zero =>
    rw [ceiling,amplitude,one_mul]
    linarith [add_one_le_exp h]
  | succ r ih =>
    have pos := (exp_pos _).trans_le he
    have hl : exp (-16*(h+1)) ≤ ε/4 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine le_trans ?_ he
      calc
        _ ≤ exp (-16*(h+1))*exp 16 := by
          exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 16]) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
    have step := ih (h:=h+1) (by linarith) hl (by linarith)
    have ratio : 8/ε ≤ exp (24*h) := by
      rw [div_le_iff₀ pos]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
      rw [← exp_add]
      linarith [add_one_le_exp (24*h + -16*h)]
    rw [ceiling,amplitude]
    have cl : 0 ≤ ceiling r (ε/4) :=
      le_trans (by norm_num) (ceiling_ge _ (by positivity) (by linarith))
    refine (mul_le_mul ratio step cl (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (show h+1 ≤ 2*h by linarith) (amplitude_pos r).le]

def factor (r : ℕ) := amplitude r + 9

theorem factor_pos (r : ℕ) : 0 < factor r := by
  have := amplitude_pos r
  unfold factor
  positivity

theorem eps_small (hh : 32 ≤ h) : exp (-16*h) ≤ 1/2 := by
  rw [neg_mul,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (16*h)])

theorem controlled (hh : 32 ≤ h) (hn : n ≤ ceiling r (exp (-16*h))) :
    1 + exp (8*h)*n ≤ exp (factor r*h) := by
  have ha := amplitude_pos r
  have hb := hn.trans (ceiling_le r hh le_rfl (eps_small hh))
  have hk : 1 ≤ exp (8*h + amplitude r*h) := by
    rw [one_le_exp_iff]
    have hp : 0 < h := by linarith
    positivity
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hb (exp_pos _).le) 1).trans ?_
  rw [← exp_add,show factor r*h = h + (8*h + amplitude r*h) by unfold factor; ring,exp_add h]
  have he : 2 ≤ exp h := by linarith [add_one_le_exp h]
  linarith [mul_le_mul_of_nonneg_right he (exp_pos (8*h+amplitude r*h)).le]

theorem permitted (hh : 32 ≤ h) (hh' : h ≤ 20*(log (8*Λ))^2) (ha : 20*factor r ≤ A)
    (hn : n ≤ ceiling r (exp (-16*h))) : 1 + exp (8*h)*n ≤ upper A Λ := by
  refine (controlled hh hn).trans ?_
  unfold upper
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hh' (factor_pos r).le,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (log (8*Λ)))]

def row (F : SimpleGraph I) (q : I → ℝ) (D : Finset I) (i : I) :=
  ∑ j ∈ D, if F.Adj i j then q i*q j else 0

def cross (F : SimpleGraph I) (q : I → ℝ) (S D : Finset I) := ∑ i ∈ S, row F q D i

def budget (η s d : ℝ) := η*s + 4*d + 2*d^2

def linearPrice (F : SimpleGraph I) (q : I → ℝ) (D : Finset I) (r : ℕ) (η h : ℝ) (i : I) :=
  exp (8*h) * (row F q D i - factor r*η*h*q i)

private theorem remainder (hh : 32 ≤ h) (he : η ≤ 2) (hs : 0 ≤ s) (hs' : s ≤ exp h)
    (hd : 0 ≤ d) (hd' : d ≤ exp h) :
    budget η s d + 4*exp (8*h)^2*exp (-16*h)*s^2 ≤ exp (8*h)*(exp (-3*h)/4) := by
  have cancel : exp (8*h)^2*exp (-16*h) = 1 := by
    rw [sq,← exp_add,← exp_add,show 8*h+8*h + -16*h = 0 by ring,exp_zero]
  have h48 : 48 ≤ exp (3*h) := by linarith [add_one_le_exp (3*h)]
  have h1 : 1 ≤ exp h := by rw [one_le_exp_iff]; linarith
  have extra := mul_le_mul_of_nonneg_right h1 (exp_pos h).le
  have hd2 := pow_le_pow_left₀ hd hd' 2
  have hs2 := pow_le_pow_left₀ hs hs' 2
  rw [mul_assoc (4:ℝ) _ (exp _),cancel,mul_one,budget]
  refine le_trans (b:=12*(exp h)^2) ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right he hs]
  rw [← mul_div_assoc,← exp_add,show 8*h + -3*h = 3*h + (h+h) by ring,exp_add,exp_add]
  linarith [mul_le_mul_of_nonneg_right h48 (sq_nonneg (exp h))]

theorem support_bound (hh : 32 ≤ h) (hh' : h ≤ 20*(log (8*Λ))^2)
    (hs : s ≤ exp h) (hd : d ≤ exp h) : s+d ≤ supportCap Λ := by
  have h2 : 2 ≤ exp h := by linarith [add_one_le_exp h]
  refine le_trans (b:=exp h * exp h) ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right h2 (exp_pos h).le]
  rw [← exp_add,supportCap]
  exact (exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _)

theorem of_tests (free : FreeOn H S (r+2)) (hq : ∀ i ∈ S ∪ D, 0 < q i)
    (hh : 32 ≤ h) (he : 0 ≤ η) (he' : η ≤ 2)
    (hs : ∑ i ∈ S, q i ≤ exp h) (hd : ∑ i ∈ D, q i ≤ exp h)
    (test : Tests H q (linearPrice F q D r η h) S (ceiling r (exp (-16*h)))
      (budget η (∑ i ∈ S, q i) (∑ i ∈ D, q i)) (4*exp (8*h)^2)) :
    cross F q S D ≤ factor r*η*h*(∑ i ∈ S, q i) + exp (-3*h)/4 := by
  have hqs := fun i hi => hq i (mem_union_left D hi)
  have s0 := sum_nonneg fun i hi => (hqs i hi).le
  have d0 := sum_nonneg fun i hi => (hq i (mem_union_right S hi)).le
  have pay := linear free hqs (exp_pos _) (eps_small hh) (by positivity)
    (by unfold budget; positivity) test
  simp only [linearPrice,← mul_sum,sum_sub_distrib] at pay
  unfold cross
  apply le_of_mul_le_mul_left _ (exp_pos (8*h))
  linarith only [pay,remainder hh he' s0 hs d0 hd]

end Sparse

end
end CliqueFreePacking.Drift
