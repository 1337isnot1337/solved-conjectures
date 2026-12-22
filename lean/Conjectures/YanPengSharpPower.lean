import Conjectures.YanPengSharpPattern
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Keep the number of parts from the written construction. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

noncomputable def root (r t : ℕ) := (t:ℝ)^(1/((r:ℝ)-1))

theorem root_ge (hr : 3 ≤ r) (ht : 1 ≤ t) : 1 ≤ root r t := by
  have p : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  exact Real.one_le_rpow (by exact_mod_cast ht) (div_nonneg zero_le_one (by linarith))

theorem root_pow (hr : 3 ≤ r) (t : ℕ) : (root r t)^(r-1) = t := by
  have p : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  rw [root,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg t),
    Nat.cast_sub (by omega),Nat.cast_one,div_mul_cancel₀ _ (by linarith),Real.rpow_one]

theorem root_edges (r t : ℕ) :
    (root r t)^r = (t:ℝ)^((r:ℝ)/(r-1)) := by
  rw [root,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg t)]
  congr 1
  ring

theorem root_square (hr : 3 ≤ r) (ht : 1 ≤ t) : (root r t)^2 ≤ t :=
  (pow_le_pow_right₀ (root_ge hr ht) (show 2 ≤ r - 1 by omega)).trans_eq (root_pow hr _)

theorem parts_ge (hr : 3 ≤ r) (t : ℕ) :
    t ≤ ⌈root r t⌉₊^(r-1) := by
  have n : 0 ≤ root r t := by unfold root; positivity
  have le := pow_le_pow_left₀ n (Nat.le_ceil (root r t)) (r-1)
  rw [root_pow hr] at le
  exact_mod_cast le

end Sharp
end YanPengSparsePerfection
