module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraParameters.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraPlanes
public import Conjectures.Erdos66AlgebraWords
public import Mathlib.Order.Interval.Finset.Fin

/-!
Sections 4.1 and 4.3. Choose fourth powers m and cube powers k in order.
All prefactors for earlier planes are fixed at the next choice. The resulting
power bounds absorb the constants before the final logarithmic estimate.
-/

@[expose] public section

namespace Erdos66.Plane

open Filter Finset Real

variable {ε δ : ℝ}

theorem choose_length (hε : 0 < ε) (hδ : 0 < δ) (B : ℝ) :
    ∃ m k : ℕ, Feasible m k ε ∧ B * (2 * m) ≤ δ * (k : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (max (30 / ε) (2 * B / δ)))
  obtain ⟨hn2, hn'⟩ := max_lt_iff.mp hn
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hn'
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hs : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have he : 30 ≤ ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp h1]
  have hd : 2 * B ≤ δ * (n : ℝ) ^ 2 := by
    exact le_trans (by linarith [(div_lt_iff₀ hδ).mp h2] : 2 * B ≤ δ * (n : ℝ))
      (mul_le_mul_of_nonneg_left hs hδ.le)
  have hsq : √((n : ℝ) ^ 4 * log ((n : ℝ) ^ 4)) ≤ 2 * n ^ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Real.log_pow]
    have hlog : Real.log n ≤ (n : ℝ) ^ 2 := by linarith [Real.log_le_sub_one_of_pos hn0]
    calc
      _ ≤ (n : ℝ) ^ 4 * (4 * n ^ 2) :=
        mul_le_mul_of_nonneg_left (by norm_num; linarith) (by positivity)
      _ = _ := by ring
  have hb : 30 * (n : ℝ) ^ 3 ≤ ε * (n : ℝ) ^ 4 := by
    convert mul_le_mul_of_nonneg_right he (show 0 ≤ (n : ℝ) ^ 3 by positivity) using 1
    ring
  refine ⟨n ^ 4, n ^ 3, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hnat : 2 ≤ n := by exact_mod_cast hn2.le
    exact hnat.trans (Nat.le_self_pow (by decide) _)
  · exact pow_pos (by exact_mod_cast hn0) _
  · push_cast
    have h3 : 1 ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    linarith
  · push_cast
    linarith [show 0 ≤ (n : ℝ) ^ 3 by positivity]
  · push_cast
    convert mul_le_mul_of_nonneg_right hd (show 0 ≤ (n : ℝ) ^ 4 by positivity) using 1 <;> ring

theorem choose_lengths (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m k : Fin 16 → ℕ, (∀ i, Feasible (m i) (k i) ε) ∧
      ∀ i, ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) ≤ δ * (k i : ℝ) ^ 2 := by
  have step (s : Finset (Fin 16)) :
      ∃ m k : Fin 16 → ℕ, ∀ i ∈ s, Feasible (m i) (k i) ε ∧
        ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) ≤ δ * (k i : ℝ) ^ 2 := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨fun _ ↦ 1, fun _ ↦ 1, by simp⟩
    | insert i s hi ih =>
      obtain ⟨m, k, hmk⟩ := ih
      obtain ⟨a, b, hf, hb⟩ := choose_length hε hδ ((∏ j ∈ Iio i, 2 * m j : ℕ) : ℝ)
      let m' := Function.update m i a
      have hprod (t : Finset (Fin 16)) (ht : ∀ j ∈ t, j < i) :
          ∏ j ∈ t, 2 * m' j = ∏ j ∈ t, 2 * m j := by
        apply prod_congr rfl
        intro j hj
        exact congrArg (2 * ·) (Function.update_of_ne (ht j hj).ne a m)
      refine ⟨m', Function.update k i b, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · rw [Function.update_self, show m' j = a from Function.update_self _ _ _, ← Iio_insert,
          prod_insert (by simp), hprod _ (fun _ h ↦ mem_Iio.mp h),
          show m' j = a from Function.update_self _ _ _, mul_comm (2 * a), Nat.cast_mul,
          Nat.cast_mul, Nat.cast_ofNat]
        exact ⟨hf, hb⟩
      · rw [Function.update_of_ne (hi j hj').ne,
          show m' j = m j from Function.update_of_ne (hi j hj').ne _ _,
          hprod _ (fun _ h ↦ (mem_Iic.mp h).trans_lt (hi j hj'))]
        exact hmk j hj'
  obtain ⟨m, k, hm⟩ := step univ
  exact ⟨m, k, fun i ↦ (hm i (mem_univ _)).1, fun i ↦ (hm i (mem_univ _)).2⟩

theorem log_card_bound {n L p k : ℕ} (hL : L ≤ p) (h : n ^ (k ^ 2) ≤ L * p) :
    (k : ℝ) ^ 2 * log n ≤ 2 * log p := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, Real.log_zero, mul_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hle : n ^ (k ^ 2) ≤ p ^ 2 :=
    h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hL)
  have hr : (n : ℝ) ^ (k ^ 2) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hle
  have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _) hr
  simpa only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] using hlog

theorem chosen_charts (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m : Fin 16 → ℕ, ∃ q a : ℕ, (∀ i, 2 ≤ m i) ∧ 0 < q ∧ a.Coprime q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
        ∃ A : Atlas m (ZMod p), (∀ i, (A i).Good ε) ∧
          ∑ i, ((∏ j ∈ Iic i, 2 * m j : ℕ) : ℝ) * log (A i).labels.card ≤ δ * log p := by
  obtain ⟨m, k, hf, hk⟩ := choose_lengths hε (by positivity : 0 < δ / 32)
  obtain ⟨q, a, L, hq, ha, _, hcharts⟩ := charts m k hf
  refine ⟨m, q, a, fun i ↦ (hf i).length, hq, ha, ?_⟩
  filter_upwards [hcharts, eventually_all.mpr (fun i ↦ eventually_ge_atTop (L i))] with p hp hL
  intro _ hmod
  obtain ⟨A, hA, hl⟩ := hp hmod
  refine ⟨A, hA, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 16, δ / 32 * (2 * log p) := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_right (hk i) (Real.log_natCast_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_card_bound (hL i) (hl i)) (by positivity)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

end Erdos66.Plane
