import Conjectures.FastJLRight

/-!
There is only one sparse restart per path. At the halfway cut an
initial run of left choices has small ℓ¹. A branch arriving on the right
has small ℓ∞ after removing the sparse part.
-/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {s r m n : ℕ} {θ ρ : ℝ} {x y : V I}

def Pays (A : Rotation I) (s : ℕ) (y : V I) (θ : ℝ) :=
  ∀ x, Ball s x → Test A x y θ

def frontCost (m n : ℕ) := (4:ℝ)^n * backCost m

theorem front_ge (m n : ℕ) : 1 ≤ frontCost m n :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (backCost_ge m)
theorem front_step (m n : ℕ) : frontCost m (n+1) = 4 * frontCost m n := by
  rw [frontCost,frontCost,pow_succ]
  ring

namespace Layer
variable (L : Layer I r ρ)

def State (L : Layer I r ρ) (s n : ℕ) (x : V I) :=
  Through L.f x ∨ ρ^n * l1 x ≤ ρ * denom s

def Cross (L : Layer I r ρ) (s m n : ℕ) (x y : V I) (θ : ℝ)
    (w : Rolls I (m+n)) :=
  Pays (L.suffix m n w) s y θ →
    Test (L.chain (m+n) w) x y (frontCost m n * (θ+ρ))

theorem halfway (hr : 0 < r) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hm : ρ^m*√(r:ℝ) ≤ ρ*denom s) (hx : len x ≤ 1) (hy : len y ≤ 1)
    (hs : L.State s 0 x) :
    risk (L.Cross s m 0 x y θ) ≤ frontCost m 0 * leak r ρ := by
  have hf := front_ge m 0
  rcases hs with ht|ht
  · obtain ⟨u,v,he,hu,hv,ht,hz⟩ := drop_max s ht hx
    have hh : ρ^m*(denom s)⁻¹*√(r:ℝ) ≤ ρ := by
      rw [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (denom_pos _)]
      exact hm
    have h := L.right_path hr hρ ht hy hv (inv_nonneg.mpr (denom_pos s).le) hz hh
    rw [show frontCost m 0 = backCost m by simp [frontCost]]
    refine risk.slant h ?_
    intro w hw hp
    have h₁ := (hp u hu).add hw
    rw [← he] at h₁
    refine h₁.mono ?_
    rw [frontCost,pow_zero,one_mul]
    nlinarith [backCost_ge m]
  rw [pow_zero,one_mul] at ht
  obtain ⟨u,v,he,hu,hv⟩ := drop_sum s hρ hx ht
  have h : ∀ w, L.Cross s m 0 x y θ w := by
    intro w hp
    have h₁ := (hp u hu).add (Test.small hv hy)
    rw [← he] at h₁
    exact h₁.mono (le_mul_of_one_le_left (by positivity) hf)
  have hl := leak_pos r ρ
  have hf' : 0 < frontCost m 0 := by linarith
  exact avg_le fun w => (hit_false (not_not.mpr (h w))).le.trans (by positivity)

end Layer
end
end FastJL
