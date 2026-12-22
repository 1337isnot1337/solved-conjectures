import Conjectures.DukeErdosRodlTenCycles

/-! The dimension, the excess exponent η, and the rounding exponent
γ are fixed before the graph order or the sampling thresholds. -/

namespace DukeErdosRodlTenCycles.Sample
open Real Filter
noncomputable section

variable {α η γ : ℝ}

/-- The ratio d/(d+f) is eventually above every α below one half. -/
theorem dimension (ha : 0 < α) (hb : α < 1/2) :
    ∃ k : ℕ, 16 ≤ k ∧
      let d := k*(k-2)-21
      let f := (k+1)*k
      0 < d ∧ α*((d+f:ℕ):ℝ) < d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 21 (3/(1-2*α)))
  have big : 21 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have gap : 3 < k * (1-2*α) :=
    (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hk)
  have mul : 21 < k*(k-2) := by
    have := Nat.mul_le_mul big (show 19 ≤ k-2 by omega)
    omega
  refine ⟨k,by omega,by omega,?_⟩
  have size : (21:ℝ) ≤ k := by exact_mod_cast big
  have pos : (0:ℝ) < k := by linarith
  rw [Nat.cast_add, Nat.cast_sub mul.le, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)]
  push_cast
  have upper : (k:ℝ)*(k-2)-21 + (k+1)*k ≤ 2*k^2 := by nlinarith
  refine (mul_le_mul_of_nonneg_left upper ha.le).trans_lt ?_
  nlinarith only [size,mul_lt_mul_of_pos_right gap pos]

theorem power_exponents {d f : ℕ} (ha : 0 < α) (hd : 0 < d)
    (ratio : α*((d+f:ℕ):ℝ) < d) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧ 4*η ≤ γ ∧ γ*d = α+η ∧
      η + γ*((d+f:ℕ):ℝ) ≤ 1 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let v : ℝ := ((d+f:ℕ):ℝ)
  have room : 0 < d - α*v := sub_pos.mpr ratio
  have hv : 0 ≤ v := Nat.cast_nonneg _
  let η := min (α/(4*d)) ((d-α*v)/(d+v))
  have hη : 0 < η := lt_min (div_pos ha (by positivity)) (div_pos room (by positivity))
  have h₁ : η*(4*d) ≤ α := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : η*(d+v) ≤ d-α*v := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let γ := (α+η)/d
  have hγ : 0 < γ := div_pos (by positivity) hd'
  have eq : γ*d = α+η := div_mul_cancel₀ _ hd'.ne'
  refine ⟨η,γ,hη,hγ,?_,eq,?_⟩
  · apply le_of_mul_le_mul_right _ hd'
    linarith only [eq,h₁,hη]
  change η + γ*v ≤ 1
  apply le_of_mul_le_mul_right _ hd'
  linarith only [h₂,congrArg (fun x => x*v) eq]

theorem connector_exponent (hγ : 0 < γ) : ∃ C : ℕ, 21 ≤ C ∧ 1 ≤ γ*((C-20:ℕ):ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/γ)
  refine ⟨c+21,by omega,?_⟩
  have lim := (div_lt_iff₀ hγ).mp hc
  rw [show c+21-20=c+1 by omega,Nat.cast_add,Nat.cast_one]
  linarith

end
end DukeErdosRodlTenCycles.Sample
