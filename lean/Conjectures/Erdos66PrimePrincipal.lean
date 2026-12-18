module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/PrimePrincipal.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66PrimeTwist

/-! The principal character supplies arbitrarily large mass on a fixed number
of successive geometric intervals, uniformly in the initial endpoint. -/

@[expose] public section
noncomputable section
open Finset Filter Real Chebyshev
open ArithmeticFunction hiding log id
open scoped Topology Classical
namespace Erdos66.Progression

theorem theta_lower : ∀ᶠ n : ℕ in atTop, log 2 / 2 * n ≤ θ n := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  have hl : 0 < log 2 := log_pos one_lt_two
  have hl' := isLittleO_log_id_atTop.bound (by positivity : (0:ℝ) < log 2 / 8)
  have hx : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), hx.eventually hl',
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C / (log 2 / 4)))] with n hn hlog hs
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)] at hlog
  have h₁ := (le_abs_self _).trans hlog
  have h₂ : C ≤ √(n:ℝ) * (log 2 / 4) :=
    (div_le_iff₀ (by positivity : 0 < log 2 / 4)).mp hs
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (n:ℝ))
  rw [mul_right_comm _ (log 2 / 4), mul_self_sqrt (Nat.cast_nonneg _)] at h₃
  linarith [psi_ge n, hC n, mul_le_mul_of_nonneg_left hn' hl.le]

def principal (q n : ℕ) : ℝ :=
  if IsUnit (n : ZMod q) then vonMangoldt n / n else 0

theorem principal_nonneg (q n : ℕ) : 0 ≤ principal q n := by
  unfold principal
  split_ifs
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  · exact le_rfl

theorem theta_difference {N M : ℕ} (hle : N ≤ M) :
    θ M - θ N = ∑ p ∈ Ioc N M with p.Prime, log p := by
  simp only [theta, Nat.floor_natCast, sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le N) hle, add_sub_cancel_left]

theorem theta_le_principal {q N M : ℕ} (hq : 0 < q) (hN : q ≤ N) (hle : N ≤ M) :
    θ M - θ N ≤ M * ∑ n ∈ Ioc N M, principal q n := by
  rw [theta_difference hle, sum_filter, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp hp
  by_cases hpr : p.Prime
  · have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
      (hpr.coprime_iff_not_dvd.mpr (fun h ↦
        (Nat.not_le_of_gt (hN.trans_lt hp₁)) (Nat.le_of_dvd hq h)))
    have hpp : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    simp only [hpr, principal, hu, ↓reduceIte, vonMangoldt_apply_prime]
    rw [← mul_div_assoc, le_div_iff₀ hpp, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂)
      (log_nonneg (by exact_mod_cast hpr.pos))
  · simp only [hpr, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (principal_nonneg _ _)

theorem geometric_lower (q : ℕ) (hq : 0 < q) :
    ∃ K : ℕ, 1 < K ∧ ∀ᶠ N : ℕ in atTop,
      log 2 / 4 ≤ ∑ n ∈ Ioc N (K*N), principal q n := by
  have hl : 0 < log 2 / 4 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((log 4 + 4) / (log 2 / 4))
  let K := k+2
  have hK : 1 < K := by omega
  have hk' : log 4 + 4 ≤ (K:ℝ) * (log 2 / 4) := by
    rw [← div_le_iff₀ hl]
    exact hk.le.trans (by exact_mod_cast (show k ≤ K by omega))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp theta_lower
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop n₀] with N hN hN'
  have hle := Nat.le_mul_of_pos_left N (show 0 < K by omega)
  have hp : 0 < (↑(K*N : ℕ) : ℝ) := by exact_mod_cast (show 0 < K*N by omega)
  rw [← mul_le_mul_iff_right₀ hp]
  refine le_trans ?_ (theta_le_principal hq hN hle)
  have hupper := (theta_le_psi N).trans (psi_le_const_mul_self (Nat.cast_nonneg N))
  have hlower := hn₀ (K*N) (hN'.trans hle)
  rw [Nat.cast_mul] at hlower ⊢
  linarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) N)]

theorem principal_growth {q : ℕ} (hq : 0 < q) (Z : ℝ) :
    ∃ C : ℕ, 1 < C ∧ ∀ᶠ N : ℕ in atTop, Z < ∑ n ∈ Ioc N (C*N), principal q n := by
  obtain ⟨K,hK,hh⟩ := geometric_lower q hq
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hh
  have hsteps (k N : ℕ) (hN : N₀ ≤ N) :
      k * (log 2 / 4) ≤ ∑ n ∈ Ioc N (K^k*N), principal q n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := Nat.le_mul_of_pos_left N (pow_pos (show 0 < K by omega) k)
      have h₂ := Nat.le_mul_of_pos_left (K^k*N) (show 0 < K by omega)
      rw [pow_succ', mul_assoc, ← sum_Ioc_consecutive _ h₁ h₂, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hN₀ (K^k*N) (hN.trans h₁))
  obtain ⟨k,hk⟩ := exists_nat_gt (Z / (log 2 / 4))
  refine ⟨K^(k+1), one_lt_pow₀ hK (by omega), ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  refine lt_of_lt_of_le ?_ (hsteps (k+1) N hN)
  rw [← div_lt_iff₀ (by positivity : (0:ℝ) < log 2 / 4)]
  exact hk.trans_le (by exact_mod_cast Nat.le_succ k)

end Erdos66.Progression
