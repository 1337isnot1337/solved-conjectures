module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Endpoint.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Blocks

/-! Uniform cost of the initial segment in the ideal convolution.
    The cutoff may move arbitrarily with the target. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66
open Arcsine

theorem ideal_left_cut {c : ℝ} (hc : 0 < c) {m n K : ℕ}
    (hk : 0 < K) (h : (K^2+1)*m + 2 ≤ n) :
    conv (cut (weight c) 0 m) (weight c) n ≤ c * log ((n : ℝ)+2) * (2 / (K : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  have hc0 := mul_nonneg hc.le
    (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (r+2)] :
      1 ≤ ((r+2 : ℕ) : ℝ) + 2))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (left_tail hk
    (by omega : (K^2+1)*m ≤ r)) hc0)
  rw [conv, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', mul_sum]
  simp only [cut, Nat.zero_le, true_and, weight_zero, ite_self, zero_mul, mul_zero, zero_add]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases ht : p.1+1 < m
  · simp only [ht, show p.1 < m by omega, ↓reduceIte]
    exact shifted_product_le hc hp
  · simp only [ht, ↓reduceIte, zero_mul]
    exact mul_nonneg hc0 (by split_ifs; exact mul_nonneg (pos _).le (pos _).le; exact le_rfl)

theorem ideal_pair_cut {c : ℝ} (hc : 0 < c) {m n K : ℕ}
    (hk : 0 < K) (h : (K^2+1)*m + 2 ≤ n) {r : ℕ} (hr : r ≤ m) (a b : ℕ) :
    conv (cut (weight c) 0 r) (cut (weight c) a b) n ≤
      c * log ((n : ℝ)+2) * (2 / (K : ℝ)) := by
  refine le_trans ?_ (ideal_left_cut hc hk h)
  unfold conv
  refine sum_le_sum fun p _ ↦ ?_
  have h1 : cut (weight c) 0 r p.1 ≤ cut (weight c) 0 m p.1 := by
    have hp := weight_nonneg c p.1
    unfold cut
    split_ifs <;> first | omega | linarith
  have h2 : cut (weight c) a b p.2 ≤ weight c p.2 := by
    unfold cut
    split_ifs
    · exact le_rfl
    · exact weight_nonneg _ _
  exact mul_le_mul h1 h2 (cut_nonneg (weight_nonneg c) _ _ _) (cut_nonneg (weight_nonneg c) _ _ _)

theorem ideal_pair_uniform {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ n ≥ X (j+1), ∀ r ≤ X j, ∀ a b,
      conv (cut (weight c) 0 r) (cut (weight c) a b) n ≤ ε * log n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4*c / ε)
  have hk : 0 < (K : ℝ) := (by positivity : 0 < 4*c / ε).trans hK
  have hkn : 0 < K := by exact_mod_cast hk
  have he : 4*c / (K : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk, mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hK).le
  have hlog : ∀ᶠ n : ℕ in atTop, log ((n : ℝ)+2) ≤ 2 * log n ∧ 0 < log n := by
    filter_upwards [log_add_two_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact ⟨((div_lt_iff₀ hn').mp hn).le, hn'⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlog
  filter_upwards [hgap (K^2+1), hX.tendsto_atTop.eventually (eventually_ge_atTop N)]
    with j hj hj'
  intro n hn r hr a b
  obtain ⟨hn₁,hn₂⟩ := hN n (hj'.trans ((hX (Nat.lt_succ_self _)).le.trans hn))
  calc
    _ ≤ _ := ideal_pair_cut hc hkn (hj.trans hn) hr a b
    _ ≤ c * (2 * log n) * (2 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₁ hc.le) (by positivity)
    _ = 4*c / (K : ℝ) * log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hn₂.le

end Erdos66
