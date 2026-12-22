import Conjectures.TenCycleBase

/-! Expectations by counting inclusion events, and a one-sided tail bound
using an upper bound on the total squared coordinate oscillation. -/
namespace DukeErdosRodlTenCycles.Sample
open Finset Real CliqueFreePacking.Sharp CliqueFreePacking.Drift
open scoped Classical
noncomputable section

variable {Λ I : Type} [Fintype Λ] [DecidableEq Λ] {p : ℝ}

theorem mean_card (p : ℝ) (X : (Λ → Bool) → Finset I)
    (T : Finset I) (h : ∀ ω, X ω ⊆ T) :
    mean (groupLaw (coin p)) (fun ω => ((X ω).card : ℝ)) =
      ∑ i ∈ T, Pr p (fun ω => i ∈ X ω) := by
  unfold Pr mean
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun ω _ => ?_
  dsimp only
  have eq : (T.filter fun i => i ∈ X ω) = X ω := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨h ω hi, hi⟩⟩
  calc
    _ = ∑ _i ∈ T.filter (fun i => i ∈ X ω), groupLaw (coin p) ω := by
      rw [eq, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases hi : i ∈ X ω <;> simp [hi]

theorem tail {c : Λ → ℝ} {f : (Λ → Bool) → ℝ} {T u d r : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Changes c f) (ht : 0 < T)
    (hc : ∀ a, c a ≤ T) (hv : ∑ a, (c a)^2 ≤ T*d) (hd : r*T ≤ d)
    (hu : mean (groupLaw (coin p)) f + 2*d ≤ u) :
    Pr p (fun ω => u ≤ f ω) ≤ exp (-r) := by
  have hw := coin_nonneg hp hp'
  have ht' := one_div_pos.mpr ht
  have hz : ∀ a, 1/T * c a ≤ 1 := by
    intro a
    rw [one_div, inv_mul_le_iff₀ ht, mul_one]
    exact hc a
  have hm := group_mgf hw (coin_sum p) h ht'.le hz
  apply le_of_mul_le_mul_right _ (exp_pos (1/T*u))
  refine le_trans ?_ (hm.trans ?_)
  · unfold Pr mean
    rw [sum_mul]
    refine sum_le_sum fun ω _ => ?_
    have hw' := groupLaw_nonneg hw ω
    split
    · rename_i he
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left he ht'.le)) hw'
    · rw [zero_mul]
      exact mul_nonneg hw' (exp_pos _).le
  rw [← exp_add, exp_le_exp]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (sq_nonneg (1/T)))).trans ?_
  field_simp
  linarith

end
end DukeErdosRodlTenCycles.Sample
