import Conjectures.PCFApplyScale

/-! The larger of the two required lower bounds, rounded up, suffices. -/

namespace PCF

open Real

variable {γ ξ K : ℝ} {Q₀ Δ h : ℕ}

private theorem log_product (hK : 0 < K) (hp : 1 ≤ h) (small : 16*(h:ℝ) ≤ Δ) :
    K * log (h*Δ : ℕ) ≤ 2*K*log Δ := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have h2 : (h:ℝ) ≤ Δ := by linarith
  have ph : 0 < (h:ℝ) := by linarith
  have pd := ph.trans_le h2
  rw [Nat.cast_mul,log_mul ph.ne' pd.ne']
  nlinarith only [mul_le_mul_of_nonneg_left (log_le_log ph h2) hK.le]

theorem cutoff (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K)
    (d : Q₀ ≤ Δ) (hp : 1 ≤ h)
    (a : LogScale ξ K Δ) (b : LinearScale γ ξ Δ h) :
    ∃ L, Limits γ ξ K Q₀ Δ h L := by
  let m := max (2*K*log Δ) ((h:ℝ)/γ)
  let L := ⌈m⌉₊
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hp
  have hp' : (0:ℝ) ≤ h := by positivity
  have dp : (0:ℝ) ≤ Δ := by positivity
  have hlow : (h:ℝ)/γ ≤ m := le_max_right _ _
  have le : m ≤ L := Nat.le_ceil _
  have LT : (L:ℝ) < m+1 := Nat.ceil_lt_add_one ((div_nonneg hp' hg.le).trans hlow)
  have costs : 16*(L:ℝ) ≤ Δ ∧ (L:ℝ)^3 ≤ ξ*Δ*h^2 := by
    rcases le_total (2*K*log Δ) ((h:ℝ)/γ) with i|i
    · dsimp only [m] at LT
      rw [max_eq_right i] at LT
      have lim : (L:ℝ) ≤ (1+1/γ)*h := by
        rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
        linarith
      exact ⟨(mul_le_mul_of_nonneg_left lim (by norm_num : (0:ℝ) ≤ 16)).trans b.room,
        (pow_le_pow_left₀ (by positivity) lim 3).trans b.budget⟩
    dsimp only [m] at LT
    rw [max_eq_left i] at LT
    have one : (1:ℝ) ≤ (h:ℝ)^2 := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_left LT.le (by norm_num : (0:ℝ) ≤ 16)).trans a.room,
      (pow_le_pow_left₀ (by positivity) LT.le 3).trans
        (a.budget.trans (le_mul_of_one_le_right (mul_nonneg hξ.le dp) one))⟩
  refine ⟨L,d.trans (Nat.le_mul_of_pos_left _ hp),
    (log_product hK hp b.small).trans ((le_max_left _ _).trans le),?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hg).mp (hlow.trans le)
  · have room : 8*((L:ℝ)+h) ≤ Δ := by linarith only [costs.1,b.small]
    exact_mod_cast room
  rw [Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left costs.2 dp]

end PCF
