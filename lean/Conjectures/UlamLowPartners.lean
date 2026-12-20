import Conjectures.UlamLowBasic
import Conjectures.UlamManyCorner
import Conjectures.UlamManyAsymptotic

/-! The number of partners joined to any vertex by a large codegree is bounded by the vertex degree divided by the threshold. -/

namespace Ulam.Low
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Many UnavoidablePartite UnavoidableBranching
variable {n m k : ℕ} {i j : Fin k} {A : System (Fin n)}
  {S : Side n} {x y z : Fin n} {u v w : ℝ}


def outer (k n m : ℕ) := 4*(n:ℝ)^2*p n m*(n:ℝ)^b k

def neighbours (k n m : ℕ) := 8*(n:ℝ)*p n m*(n:ℝ)^(a k+b k)

theorem partner_count (tr : Triple A) (hn : 1 < (n:ℝ))
    (cap : ∀ x, (Ulam.degree A x:ℝ) ≤ outer k n m) (x : Fin n) :
    ((partners A ((n:ℝ)^(1-a k)) x).card:ℝ) ≤ neighbours k n m := by
  have pn : 0 < (n:ℝ) := by linarith
  have z : 0 < (n:ℝ)^(1-a k) := by positivity
  apply (mul_le_mul_iff_left₀ z).mp
  refine (heavy_partners tr x _).trans ((mul_le_mul_of_nonneg_left (cap x)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [outer,neighbours,mul_assoc _ ((n:ℝ)^(a k+b k)),← rpow_add pn,
    show a k+b k+(1-a k) = b k+1 by ring,rpow_add pn,rpow_one]
  ring

theorem partner_margin (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Window k n m →
      n*(neighbours k n m)^2 ≤ (m:ℝ)/4 := by
  obtain ⟨pa,pb,_,gap,_⟩ := margins hk
  filter_upwards [window_power hk,eventually_gt_atTop 1,dominates 256 0 pa]
    with n power hn boost
  intro m win
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  have pp : 0 ≤ p n m := by unfold p; positivity
  have pmax := (power win).2
  rw [pow_zero,mul_one,rpow_zero,mul_one] at boost
  have gain : 256*p n m*((n:ℝ)^(a k+b k))^2 ≤ 1 := by
    refine (mul_le_mul (mul_le_mul boost pmax pp (by positivity))
      (le_refl _) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add pn,← rpow_mul_natCast pn.le,← rpow_add pn]
    apply rpow_le_one_of_one_le_of_nonpos nn.le
    push_cast
    linarith
  have e : (n:ℝ)^3*p n m = (m:ℝ) := by rw [p,mul_div_cancel₀ _ (by positivity)]
  rw [neighbours]
  linarith only [e,mul_le_mul_of_nonneg_left gain (show 0 ≤ (n:ℝ)^3*p n m by positivity)]

end
end Ulam.Low
