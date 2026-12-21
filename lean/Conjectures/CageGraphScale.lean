import Conjectures.CageGraphGrowth

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

open Filter

theorem size_lower {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ m : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj], Data G d m → ((d:ℝ)-1)^m ≤ Fintype.card V := by
  filter_upwards [eventually_ge_atTop 8] with m hm V _ _ G _ data
  have low := (abs_le.mp data.size).1
  have le := slack_le hd hm (n:=m) (by omega)
  have bound : (↑((d-1)^m : ℕ) : ℝ) ≤ T d m := Nat.cast_le.mpr (term_le d le_rfl)
  rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at le bound
  linarith

theorem slack_ratio {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    slack d m / (Real.sqrt ((d:ℝ)-1))^(m+1) = (((d:ℝ)-1)^((1/2048:ℝ)-1/2))^(m+1) := by
  have ge : (3:ℝ) ≤ d := by exact_mod_cast hd
  have pos : 0 < (d:ℝ)-1 := by linarith
  rw [slack,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast pos.le,← Real.rpow_mul_natCast pos.le,
    ← Real.rpow_sub pos,Nat.cast_add_one]
  congr 1
  ring

end
end MooreGap.Cage.Graph
