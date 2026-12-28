import Conjectures.ShatteredMatchings.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Choice of the parameters and the main upper bound
-/

namespace ShatteredMatchings

open Finset Filter

/-- The error exponent of the main theorem. -/
noncomputable def errExp (r : ℕ) : ℝ := ((r : ℝ) - 1) / (2 * (2 * r - 1))

lemma eventually_params : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 360000 * Real.log n ≤ n ∧
    9 ≤ n * Real.log n := by
  have h1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h2 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 360000) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.def (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop 9] with n h1 h2 h3
  have h3' : (9 : ℝ) ≤ n := by exact_mod_cast h3
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at h2
  exact ⟨h1, by linarith, by nlinarith⟩

/-- For large `n` the column method works for some `k` close to `n / (2 * r - 1)`. -/
theorem eventually_exists_columns {r : ℕ} (hr : 2 ≤ r) : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
    (k : ℝ) < n / (2 * r - 1) + 1800 * n * (Real.log n / n) ^ errExp r + 1 ∧
    ∃ c : Lab (Fin n) r k → Fin n → Fin n,
      ∀ l l', ¬ Disjoint (rest l (c l)) (rest l' (c l')) := by
  filter_upwards [eventually_params, eventually_ge_atTop 1] with n ⟨hL1, hL2, hs3⟩ hn1
  have : NeZero n := ⟨by omega⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : (0 : ℝ) < 2 * r - 1 := by linarith
  set L := Real.log n with hL
  set ρ : ℝ := L / n with hρ
  have hρ0 : 0 < ρ := by positivity
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨q, hq1, rfl⟩ : ∃ q, 1 ≤ q ∧ r = q + 1 := ⟨r - 1, by omega, by omega⟩
  set τ : ℝ := 600 * √ρ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have h1 : √ρ ≤ 1 / 600 := by
      rw [Real.sqrt_le_left (by norm_num), hρ, div_le_iff₀ hn]; linarith
    rw [hτ]; linarith
  -- the parameters
  set θ : ℝ := τ ^ (1 / (2 * q + 1 : ℝ)) with hθ
  have hq0 : (0 : ℝ) < 2 * q + 1 := by positivity
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hτ0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hτ0.le hτ1 (by positivity)
  have hθpow : θ ^ (2 * q + 1) = τ := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
    push_cast
    rw [one_div_mul_cancel hq0.ne', Real.rpow_one]
  set δ := θ ^ q with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ hθ0.le hθ1
  have hτθ : τ ≤ θ := by
    rw [← hθpow]; exact pow_le_of_le_one hθ0.le hθ1 (by omega)
  have hτδ : τ ≤ δ := by
    rw [← hθpow]; exact pow_le_pow_of_le_one hθ0.le hθ1 (by omega)
  have hδρ : δ ≤ 600 * ρ ^ errExp (q + 1) := by
    have h1 : δ = τ ^ ((q : ℝ) / (2 * q + 1)) := by
      rw [hδ, hθ, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; congr 1; ring
    have h2 : √ρ ^ ((q : ℝ) / (2 * q + 1)) = ρ ^ errExp (q + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ0.le]
      congr 1
      rw [errExp, show (2 : ℝ) * ((q + 1 : ℕ) : ℝ) - 1 = 2 * q + 1 by push_cast; ring]
      push_cast; field_simp; ring
    have h3 : (600 : ℝ) ^ ((q : ℝ) / (2 * q + 1)) ≤ 600 := by
      conv_rhs => rw [← Real.rpow_one 600]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [div_le_one hq0]; have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith
    rw [h1, hτ, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), h2]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hρ0.le _)
  -- the scale `s = √(n log n)`
  set s := √(n * L) with hs
  have hs2 : s ^ 2 = n * L := Real.sq_sqrt (by positivity)
  have hs3' : 3 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hsρ : √ρ * n = s := by
    rw [hs, hρ, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : √(L / n) * √(L / n) = L / n := Real.mul_self_sqrt (by positivity)
    symm
    calc √(L / n) * n * (√(L / n) * n) = (√(L / n) * √(L / n)) * n * n := by ring
      _ = n * L := by rw [this]; field_simp
  have hτn : τ * n = 600 * s := by rw [hτ, ← hsρ]; ring
  have hθn : 2 ≤ θ * n := by nlinarith
  set a := ⌊θ * n⌋₊ with ha
  have ha1 : (a : ℝ) ≤ θ * n := Nat.floor_le (by positivity)
  have ha2 : θ * n / 2 ≤ a := by
    have := (Nat.lt_floor_add_one (θ * n)).le
    rw [← ha] at this; linarith
  have ha0 : 0 < a := by
    have : (0 : ℝ) < a := lt_of_lt_of_le (by linarith) ha2
    exact_mod_cast this
  have haN : a ≤ n := by
    have : (a : ℝ) ≤ n := ha1.trans (by nlinarith)
    exact_mod_cast this
  set m := ⌈s⌉₊ with hm
  have hm1 : s ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 2 * s := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ s)).le
    rw [← hm] at this; linarith
  have hm3 : 3 ≤ m := by exact_mod_cast hs3'.trans hm1
  set k := ⌈n / (2 * ((q + 1 : ℕ) : ℝ) - 1) + 3 * δ * n⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  refine ⟨k, hk0, ?_, ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).trans_le ?_
    have : 3 * δ * n ≤ 1800 * n * ρ ^ errExp (q + 1) := by nlinarith
    linarith
  · refine exists_crossing_columns (N := n) (a := a) (m := m) (δ := δ) (lam := a / n) hr ha0 haN
      rfl hδ0 hδ1 ?_ ?_ ?_ hm3 ?_
    · rw [Nat.add_sub_cancel, hδ]
      exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hn]; exact ha1) _
    · rw [div_le_iff₀ hn]; nlinarith
    · rw [Fintype.card_fin]
      have h1 := Nat.le_ceil (n / (2 * ((q + 1 : ℕ) : ℝ) - 1) + 3 * δ * n)
      rw [← hk] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hden.le
      refine le_trans (le_of_eq ?_) h2
      field_simp
    · rw [Fintype.card_fin, ← hL, ← hs2]
      have h1 : 600 * s / 2 ≤ δ ^ 2 * (a / n) * n := by
        have e1 : δ ^ 2 * (a / n) * n = δ ^ 2 * a := by field_simp
        have e2 : δ ^ 2 * θ = τ := by rw [← hθpow, hδ]; ring
        rw [e1, ← hτn, ← e2]
        calc δ ^ 2 * θ * n / 2 = δ ^ 2 * (θ * n / 2) := by ring
          _ ≤ _ := by gcongr
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h2 : 28 * s * m ≤ (δ ^ 2 * (a / n) * n / 8 - 2) * m :=
        mul_le_mul_of_nonneg_right (by linarith) hm0
      have h3 : s ^ 2 ≤ s * m := by rw [sq]; gcongr
      have h4 : (m : ℝ) ^ 2 ≤ 2 * s * m := by rw [sq]; gcongr
      have h5 : 1 ≤ s ^ 2 := by nlinarith only [hs3']
      linarith

/-- A bound that holds for all large `n` holds for all `n ≥ 2` with a larger constant. -/
lemma exists_uniform_const {f : ℕ → ℕ} {d β A : ℝ} (hd : 0 ≤ d) (P : ℕ → Prop)
    (hf : ∀ n, 1 ≤ n → P n → f n ≤ n) (hA : 0 ≤ A)
    (h : ∀ᶠ n : ℕ in atTop, P n → (f n : ℝ) ≤ n / d + A * n * (Real.log n / n) ^ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → P n →
      (f n : ℝ) ≤ n / d + C * n * (Real.log n / n) ^ β := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  set g : ℕ → ℝ := fun n => (Real.log n / n) ^ β with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => Real.rpow_nonneg (by positivity) _
  have hsum : 0 ≤ ∑ j ∈ range n₀, (g j)⁻¹ := sum_nonneg fun j _ => inv_nonneg.2 (hg0 j)
  refine ⟨A + 1 + ∑ j ∈ range n₀, (g j)⁻¹, by linarith, fun n hn hP => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change _ ≤ _ + _ * g n
  rcases le_or_gt n₀ n with h1 | h1
  · refine (hn₀ n h1 hP).trans ?_
    change _ + _ * g n ≤ _
    have : A * n * g n ≤ (A + 1 + ∑ j ∈ range n₀, (g j)⁻¹) * n * g n := by
      have := hg0 n
      gcongr
      linarith
    linarith
  · have hgn : 0 < g n := Real.rpow_pos_of_pos
      (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hn') _
    have h2 : (g n)⁻¹ ≤ A + 1 + ∑ j ∈ range n₀, (g j)⁻¹ := by
      have := single_le_sum (f := fun j => (g j)⁻¹) (fun j _ => inv_nonneg.2 (hg0 j))
        (mem_range.2 h1)
      linarith
    have h3 : (f n : ℝ) ≤ n := by exact_mod_cast hf n (by omega) hP
    have h4 : (n : ℝ) ≤ (A + 1 + ∑ j ∈ range n₀, (g j)⁻¹) * n * g n := by
      calc (n : ℝ) = (g n)⁻¹ * n * g n := by field_simp
        _ ≤ _ := by gcongr
    have : 0 ≤ (n : ℝ) / d := by positivity
    linarith

/-- The upper bound of Theorem 1 for large `n`. -/
theorem eventually_kstar_le {r : ℕ} (hr : 2 ≤ r) : ∀ᶠ n : ℕ in atTop,
    (kstar r n : ℝ) ≤ n / (2 * r - 1) + 1800 * n * (Real.log n / n) ^ errExp r := by
  filter_upwards [eventually_exists_columns hr] with n ⟨k, hk0, hk, c, hc⟩
  have h : kstar r n + 1 ≤ k :=
    kstar_lt (by omega) hk0 (not_guarantee_of_columns (by omega) c hc)
  have h' : (kstar r n : ℝ) + 1 ≤ k := by exact_mod_cast h
  linarith

/-- The upper bound of Corollary 6 for large even `n`, with the error term of Theorem 1. -/
theorem eventually_kSlice_le {r : ℕ} (hr : 2 ≤ r) : ∀ᶠ n : ℕ in atTop, Even n →
    (kSlice r n : ℝ) ≤ n / (2 * r - 1) + 1800 * n * (Real.log n / n) ^ errExp r := by
  filter_upwards [eventually_exists_columns hr] with n ⟨k, hk0, hk, c, hc⟩ he
  have h : kSlice r n + 1 ≤ k := kSlice_lt (by omega) hk0
    (not_guarantee_slice_of_columns (by rw [Fintype.card_fin]; obtain ⟨h, rfl⟩ := he; omega)
      (by omega) c fun l l' => Or.inl (hc l l'))
  have h' : (kSlice r n : ℝ) + 1 ≤ k := by exact_mod_cast h
  linarith

lemma kstar_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) : kstar r n ≤ n :=
  (Nat.le_mul_of_pos_left _ hr).trans (mul_kstar_le hr hn)

lemma kSlice_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (he : Even n) : kSlice r n ≤ n := by
  have := Guarantee.mul_le (isGreatest_kSlice hr hn he).1 (exists_isMaxIntersectingSlice' _)
  rw [Fintype.card_fin] at this
  exact (Nat.le_mul_of_pos_left _ hr).trans this

end ShatteredMatchings
