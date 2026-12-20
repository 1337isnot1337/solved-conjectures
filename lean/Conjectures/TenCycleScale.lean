import Conjectures.DukeErdosRodlTenCycles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Power estimates for n^γ ≤ r ≤ 2n^γ. The fixed factors from
rounding r are absorbed by n^η. -/

namespace DukeErdosRodlTenCycles.Sample
open Real Filter
noncomputable section

variable {α η γ : ℝ}

variable {n r d f c : ℕ}

theorem scale_lower (hn : 1 ≤ (n:ℝ)) (hg : 1 ≤ γ*c)
    (lo : (n:ℝ)^γ ≤ r) : n ≤ r^c := by
  have h : (n:ℝ) ≤ (r:ℝ)^c := by
    calc
      _ = (n:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ ≤ (n:ℝ)^(γ*c) := rpow_le_rpow_of_exponent_le hn hg
      _ = ((n:ℝ)^γ)^c := rpow_mul_natCast (Nat.cast_nonneg _) _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) lo _
  exact_mod_cast h

theorem scale_fit (hn : 1 ≤ (n:ℝ)) (hg : η + γ*((d+f:ℕ):ℝ) ≤ 1)
    (hi : (r:ℝ) ≤ 2*(n:ℝ)^γ)
    (room : (c:ℝ)*2^(d+f) ≤ (n:ℝ)^η) :
    c*r^f*r^d ≤ n := by
  have hn' := zero_lt_one.trans_le hn
  have h : (c:ℝ)*(r:ℝ)^f*(r:ℝ)^d ≤ n := by
    calc
      _ = (c:ℝ)*(r:ℝ)^(d+f) := by rw [pow_add]; ring
      _ ≤ (c:ℝ)*(2*(n:ℝ)^γ)^(d+f) := by gcongr
      _ = (c:ℝ)*2^(d+f)*(n:ℝ)^(γ*((d+f:ℕ):ℝ)) := by
        rw [mul_pow,rpow_mul_natCast hn'.le,mul_assoc]
      _ ≤ (n:ℝ)^η*(n:ℝ)^(γ*((d+f:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right room (by positivity)
      _ = (n:ℝ)^(η + γ*((d+f:ℕ):ℝ)) := (rpow_add hn' _ _).symm
      _ ≤ (n:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hn hg
      _ = _ := rpow_one _
  exact_mod_cast h

theorem scale_edges (hn : 1 ≤ (n:ℝ)) (hg : γ*d = α+η)
    (lo : (n:ℝ)^γ ≤ r) {B : ℝ} (room : B ≤ (n:ℝ)^η) :
    B*(n:ℝ)^α ≤ ((r^d:ℕ):ℝ) := by
  have hn' := zero_lt_one.trans_le hn
  rw [Nat.cast_pow]
  calc
    _ ≤ (n:ℝ)^η*(n:ℝ)^α := mul_le_mul_of_nonneg_right room (by positivity)
    _ = ((n:ℝ)^γ)^d := by rw [← rpow_mul_natCast hn'.le,hg,rpow_add hn',mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) lo _

theorem scale_loss (hn : 1 ≤ (n:ℝ)) (hg : γ*d = α+η) (gap : 4*η ≤ γ)
    (lo : (n:ℝ)^γ ≤ r) (hi : (r:ℝ) ≤ 2*(n:ℝ)^γ)
    {B : ℝ} (hb : 0 ≤ B) (room : B*(2^d)^2 ≤ (n:ℝ)^η) :
    B*((r^d:ℕ):ℝ)^2 ≤ (n:ℝ)^(2*α-η)*r := by
  have hn' := zero_lt_one.trans_le hn
  rw [Nat.cast_pow]
  calc
    _ ≤ B*((2*(n:ℝ)^γ)^d)^2 := by gcongr
    _ = B*(2^d)^2*(n:ℝ)^((α+η)*2) := by
      rw [mul_pow,mul_pow,← rpow_mul_natCast hn'.le,hg,← rpow_mul_natCast hn'.le,
        Nat.cast_ofNat,mul_assoc]
    _ ≤ (n:ℝ)^η*(n:ℝ)^((α+η)*2) := mul_le_mul_of_nonneg_right room (by positivity)
    _ = (n:ℝ)^(2*α-η)*(n:ℝ)^(4*η) := by
      rw [← rpow_add hn',← rpow_add hn',show η+(α+η)*2=2*α-η+4*η by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le hn gap).trans lo)
      (by positivity)

end
end DukeErdosRodlTenCycles.Sample
