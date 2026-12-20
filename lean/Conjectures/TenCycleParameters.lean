import Conjectures.TenCycleGeometry
import Conjectures.TenCycleScale

/-! Choose a line size for each sufficiently large graph order.
The same η, k and C work for every prescribed lower threshold R. -/

namespace DukeErdosRodlTenCycles.Sample
open Real Filter
noncomputable section

variable {α η γ : ℝ}

theorem parameters (ha : 0 < α) (hb : α < 1/2) :
    ∃ (η : ℝ) (k C : ℕ), 0 < η ∧ 16 ≤ k ∧ 21 ≤ C ∧
    ∀ R : ℕ, ∀ᶠ n : ℕ in atTop, ∃ r : ℕ,
      let d := k*(k-2)-21
      let D := r^d
      R ≤ r ∧ 2*k ≤ r ∧ n ≤ r^(C-20) ∧
      2^(k+2)*(r*r^k)^k*D ≤ n ∧
      (2:ℝ)^(2*k+4)*(n:ℝ)^α ≤ D ∧
      (2*(C:ℝ)+2)*(D:ℝ)^2 ≤ (n:ℝ)^(2*α-η)*r := by
  obtain ⟨k,hk,hd,ratio⟩ := dimension ha hb
  let d := k*(k-2)-21
  let f := (k+1)*k
  let c := 2^(k+2)
  obtain ⟨η,γ,hη,hγ,gap,eq,size⟩ := power_exponents (d:=d) (f:=f) ha hd ratio
  obtain ⟨C,hC,grow⟩ := connector_exponent hγ
  refine ⟨η,k,C,hη,hk,hC,fun R => ?_⟩
  have power (a : ℝ) (ha : 0 < a) (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ (n:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)
  filter_upwards [eventually_ge_atTop 1, power γ hγ R, power γ hγ (2*k),
    power η hη ((c:ℝ)*2^(d+f)),power η hη (2^(2*k+4)),
    power η hη ((2*(C:ℝ)+2)*(2^d)^2)] with n hn hR hK fit edges loss
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let r := ⌈(n:ℝ)^γ⌉₊
  have lo : (n:ℝ)^γ ≤ r := Nat.le_ceil _
  have hi : (r:ℝ) ≤ 2*(n:ℝ)^γ := by
    have h₁ := one_le_rpow hn' hγ.le
    have h₂ : (r:ℝ) < (n:ℝ)^γ + 1 := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁,h₂]
  refine ⟨r,Nat.cast_le.mp (hR.trans lo),by exact_mod_cast hK.trans lo,scale_lower hn' grow lo,
    ?_,scale_edges hn' eq lo edges,scale_loss hn' eq gap lo hi (by positivity) loss⟩
  rw [← pow_succ',← pow_mul]
  exact scale_fit hn' size hi fit

end
end DukeErdosRodlTenCycles.Sample
