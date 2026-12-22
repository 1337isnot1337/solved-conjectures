import Conjectures.FourierProjectCharacter

/-! The restrictions on the quotient retain zero off-diagonal autocorrelations. -/

namespace FourierDim.Project
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem twist_support (f : G → ℝ) (x : Input G) :
    Pairs.support (twist f x) = Pairs.support f := by
  ext a
  simp [Pairs.support,twist,mul_eq_zero,sign_ne]

theorem twist_corr {f : G → ℝ}
    (corr : ∀ t : G, t ≠ 0 → ∑ a, f a * f (a+t) = 0) (x : Input G) :
    ∀ t : G, t ≠ 0 → ∑ a, twist f x a * twist f x (a+t) = 0 := by
  intro t ht
  have term (a : G) : twist f x a * twist f x (a+t) = f a * f (a+t) * sign x t := by
    rw [twist,twist,sign_add]
    calc
      _ = (f a * f (a+t) * sign x t) * (sign x a * sign x a) := by ring
      _ = _ := by rw [sign_mul,mul_one]
  simp only [term,← sum_mul,corr t ht,zero_mul]

theorem restrict_eval (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)]
    (f : G → ℝ) (x : Input G) (y : Input (G ⧸ D)) :
    eval (restrict D f x) y = eval f (x + y.comp D.mkQ) := by
  rw [eval,restrict,Pairs.push_sum,eval]
  simp only [twist,add_sign,mul_assoc]
  rfl

theorem restrict_corr {f : G → ℝ}
    (corr : ∀ t : G, t ≠ 0 → ∑ a, f a * f (a+t) = 0)
    (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)] (x : Input G) :
    ∀ t : G ⧸ D, t ≠ 0 → ∑ a, restrict D f x a * restrict D f x (a+t) = 0 :=
  Pairs.push_corr (map_add D.mkQ) (twist_corr corr x)

theorem restrict_support (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)]
    (f : G → ℝ) (x : Input G) :
    Pairs.support (restrict D f x) ⊆ (Pairs.support f).image D.mkQ := by
  simpa only [restrict,twist_support] using Pairs.push_subset D.mkQ (twist f x)

end
end FourierDim.Project
