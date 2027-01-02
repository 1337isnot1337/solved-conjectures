import Conjectures.SudakovDegenerateRamsey.LowerBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic order of the Ramsey number

The consequences of the bound (A) for the question of Conlon, Fox and Sudakov whether
`log r(H,H)` has the order of `d(H) + log n`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph Filter Asymptotics Topology
open EvenPathPackings (DegenerateLE degeneracy)

open scoped Classical

noncomputable section

section Single

variable {W : Type*} [Fintype W] {H : SimpleGraph W}

/-- The general lower bound for the logarithm of the Ramsey number. -/
theorem degeneracy_add_logb_le (H : SimpleGraph W) (hn : 2 ≤ Fintype.card W) :
    degeneracy H + Real.logb 2 (Fintype.card W) ≤ 5 * Real.logb 2 (ramsey H) := by
  have hr : (Fintype.card W : ℝ) ≤ ramsey H := by exact_mod_cast card_le_ramsey H
  have hn' : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have h1 : Real.logb 2 (Fintype.card W) ≤ Real.logb 2 (ramsey H) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hr
  have h2 : 1 ≤ Real.logb 2 (ramsey H) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
  have h3 : (degeneracy H : ℝ) ≤ 4 * Real.logb 2 (ramsey H) := by
    rcases Nat.eq_zero_or_pos (degeneracy H) with h | h
    · rw [h]; push_cast; linarith
    · have hr0 : (0 : ℝ) < ramsey H := by linarith
      have h4 : (2 : ℝ) ^ (degeneracy H : ℝ) ≤ 4 * (ramsey H : ℝ) ^ 2 := by
        rw [Real.rpow_natCast]; exact_mod_cast (two_pow_degeneracy_lt H h).le
      rw [← Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
        Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)] at h4
      push_cast at h4; linarith
  linarith

/-- The bound (A) for the logarithm of the Ramsey number. -/
lemma logb_ramsey_le [Nonempty W] {d : ℕ} (hd : 1 ≤ d) (hH : DegenerateLE H d) :
    Real.logb 2 (ramsey H) ≤ Real.logb 2 (Fintype.card W) +
      20200 * ((d : ℝ) * (Nat.clog 2 (d + 1) : ℝ) ^ 2 + Nat.clog 2 (d + 1) *
        ((d : ℝ) * Real.logb 2 (2 * Fintype.card W) ^ 2) ^ (1 / 3 : ℝ)) := by
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos (α := W)
  have hr : (0 : ℝ) < ramsey H := hn.trans_le (by exact_mod_cast card_le_ramsey H)
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr (ramsey_le_order hd hH)
  rwa [Real.logb_mul hn.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at h

lemma cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma mul_cbrt {h d L : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) :
    h * (d * L ^ 2) ^ (1 / 3 : ℝ) = (d * h ^ 3 * L ^ 2) ^ (1 / 3 : ℝ) := by
  rw [show d * h ^ 3 * L ^ 2 = h ^ 3 * (d * L ^ 2) by ring,
    Real.mul_rpow (pow_nonneg hh 3) (mul_nonneg hd (sq_nonneg L)), cbrt_cube hh]

/-- **The conjectured order for large graphs.** If `d h³ ≤ log₂ (2n)`, where
`d = max (1, d(H))` and `h = ⌈log₂ (d + 1)⌉`, then `log₂ r(H,H)` has the order of
`d(H) + log₂ n`. -/
theorem logb_ramsey_order (H : SimpleGraph W) (hn : 2 ≤ Fintype.card W)
    (hL : ((max 1 (degeneracy H) : ℕ) : ℝ) * (Nat.clog 2 (max 1 (degeneracy H) + 1) : ℝ) ^ 3 ≤
      Real.logb 2 (2 * Fintype.card W)) :
    1 / 5 * (degeneracy H + Real.logb 2 (Fintype.card W)) ≤ Real.logb 2 (ramsey H) ∧
      Real.logb 2 (ramsey H) ≤ 80801 * (degeneracy H + Real.logb 2 (Fintype.card W)) := by
  refine ⟨by linarith [degeneracy_add_logb_le H hn], ?_⟩
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hH : DegenerateLE H (max 1 (degeneracy H)) := fun S hS => by
    obtain ⟨v, hv, h⟩ := EvenPathPackings.degeneracy_spec H S hS
    exact ⟨v, hv, h.trans (le_max_right _ _)⟩
  have h1 := logb_ramsey_le (le_max_left _ _) hH
  revert hL h1
  generalize max 1 (degeneracy H) = d
  intro hL h1
  have hn' : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  have h2 : 1 ≤ Real.logb 2 (Fintype.card W) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hn'
  have h3 : Real.logb 2 (2 * Fintype.card W) = 1 + Real.logb 2 (Fintype.card W) := by
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  set L := Real.logb 2 (2 * Fintype.card W)
  set h := Nat.clog 2 (d + 1)
  have hL0 : 0 ≤ L := by linarith
  have e1 : (d : ℝ) * (h : ℝ) ^ 2 ≤ L := by
    refine le_trans ?_ hL
    exact_mod_cast Nat.mul_le_mul_left _ (by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · simp [h0]
      · exact Nat.pow_le_pow_right h0 (by norm_num))
  have e2 : (h : ℝ) * ((d : ℝ) * L ^ 2) ^ (1 / 3 : ℝ) ≤ L := by
    rw [mul_cbrt (by positivity) (by positivity)]
    calc _ ≤ (L * L ^ 2) ^ (1 / 3 : ℝ) := by gcongr
      _ = L := by rw [show L * L ^ 2 = L ^ 3 by ring, cbrt_cube hL0]
  have e3 : (0 : ℝ) ≤ degeneracy H := by positivity
  linarith

end Single

section Asymptotic

variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
  {H : ∀ i, SimpleGraph (W i)} {d : ι → ℕ}

/-- **Ramsey numbers of order `n^(1+o(1))`.** Let `H i` be `d i`-degenerate graphs on `n i`
vertices with `d i ≥ 1` and `h i = ⌈log₂ (d i + 1)⌉`. If `d h³ = o(log n)` then
`r(H,H) = n^(1+o(1))`. -/
theorem ramsey_eq_rpow (hd : ∀ i, 1 ≤ d i) (hH : ∀ i, DegenerateLE (H i) (d i))
    (ho : (fun i => (d i : ℝ) * (Nat.clog 2 (d i + 1) : ℝ) ^ 3) =o[l]
      fun i => Real.logb 2 (Fintype.card (W i))) :
    ∃ ε : ι → ℝ, Tendsto ε l (𝓝 0) ∧
      ∀ᶠ i in l, (ramsey (H i) : ℝ) = (Fintype.card (W i) : ℝ) ^ (1 + ε i) := by
  let y : ι → ℝ := fun i => Real.logb 2 (Fintype.card (W i))
  let z : ι → ℝ := fun i => (d i : ℝ) * (Nat.clog 2 (d i + 1) : ℝ) ^ 3
  let x : ι → ℝ := fun i => z i / y i
  have hx : Tendsto x l (𝓝 0) := ho.tendsto_div_nhds_zero
  have hz : ∀ i, 1 ≤ z i := fun i => by
    have h1 := clog_pos_of_pos (hd i)
    have h2 : 1 ≤ d i * Nat.clog 2 (d i + 1) ^ 3 := Nat.mul_pos (hd i) (Nat.pow_pos h1)
    have h3 : (1 : ℝ) ≤ (d i * Nat.clog 2 (d i + 1) ^ 3 : ℕ) := by exact_mod_cast h2
    rwa [Nat.cast_mul, Nat.cast_pow] at h3
  have hy0 : ∀ i, 0 ≤ y i := fun i => Real.logb_nonneg (by norm_num)
    (by exact_mod_cast Fintype.card_pos (α := W i))
  have hy : ∀ᶠ i in l, 1 ≤ y i := by
    filter_upwards [ho.bound (c := 1) one_pos] with i hi
    rw [Real.norm_of_nonneg (zero_le_one.trans (hz i)), Real.norm_of_nonneg (hy0 i), one_mul] at hi
    exact (hz i).trans hi
  have hn : ∀ i, (0 : ℝ) < Fintype.card (W i) := fun i => by
    exact_mod_cast Fintype.card_pos (α := W i)
  have hr : ∀ i, (Fintype.card (W i) : ℝ) ≤ ramsey (H i) := fun i => by
    exact_mod_cast card_le_ramsey (H i)
  refine ⟨fun i => Real.logb 2 (ramsey (H i)) / y i - 1, ?_, ?_⟩
  · have hlim : Tendsto (fun i => 20200 * (x i + (4 * x i) ^ (1 / 3 : ℝ))) l (𝓝 0) := by
      have h1 : Tendsto (fun i => (4 * x i) ^ (1 / 3 : ℝ)) l (𝓝 0) := by
        have := (hx.const_mul 4).rpow_const (p := 1 / 3) (.inr (by norm_num))
        simpa using this
      simpa using (hx.add h1).const_mul 20200
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hy] with i hi
      rw [sub_nonneg, one_le_div (by linarith)]
      exact Real.logb_le_logb_of_le (by norm_num) (hn i) (hr i)
    · filter_upwards [hy] with i hi
      have h1 := logb_ramsey_le (hd i) (hH i)
      have h3 : Real.logb 2 (2 * Fintype.card (W i)) = 1 + y i := by
        rw [Real.logb_mul (by norm_num) (hn i).ne', Real.logb_self_eq_one (by norm_num)]
      rw [h3, mul_cbrt (by positivity) (by positivity)] at h1
      have h2 : (d i : ℝ) * (Nat.clog 2 (d i + 1) : ℝ) ^ 2 ≤ z i := by
        have := clog_pos_of_pos (hd i)
        simp only [z]; gcongr
        · exact_mod_cast this
        · norm_num
      have hxy : x i * y i = z i := div_mul_cancel₀ _ (by linarith)
      have h4 : (z i * (1 + y i) ^ 2) ^ (1 / 3 : ℝ) ≤ (4 * x i) ^ (1 / 3 : ℝ) * y i := by
        have hx0 : 0 ≤ x i := div_nonneg (zero_le_one.trans (hz i)) (hy0 i)
        calc (z i * (1 + y i) ^ 2) ^ (1 / 3 : ℝ) ≤ (4 * x i * y i ^ 3) ^ (1 / 3 : ℝ) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              rw [← hxy]
              have : (1 + y i) ^ 2 ≤ (2 * y i) ^ 2 := by gcongr; linarith
              calc _ ≤ x i * y i * (2 * y i) ^ 2 := by gcongr
                _ = _ := by ring
          _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), cbrt_cube (hy0 i)]
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      calc Real.logb 2 (ramsey (H i)) ≤ y i + 20200 * (z i + (4 * x i) ^ (1 / 3 : ℝ) * y i) := by
            refine h1.trans ?_
            change y i + _ ≤ _
            linarith
        _ = _ := by rw [← hxy]; ring
  · filter_upwards [hy] with i hi
    have hy' : y i ≠ 0 := by linarith
    rw [add_sub_cancel]
    conv_rhs => rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (hn i)]
    rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hy',
      Real.rpow_logb (by norm_num) (by norm_num) ((hn i).trans_le (hr i))]

lemma clog_le_one_add {d : ℕ} (hd : 1 ≤ d) : (Nat.clog 2 (d + 1) : ℝ) ≤ 1 + Real.logb 2 (2 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine (clog_le_logb (by omega)).trans ?_
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num), ← Real.logb_mul (by norm_num) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  push_cast; linarith

/-- The same conclusion when `d (log₂ (2d))³ = o(log n)`. -/
theorem ramsey_eq_rpow_of_log_cube (hd : ∀ i, 1 ≤ d i) (hH : ∀ i, DegenerateLE (H i) (d i))
    (ho : (fun i => (d i : ℝ) * Real.logb 2 (2 * d i) ^ 3) =o[l]
      fun i => Real.logb 2 (Fintype.card (W i))) :
    ∃ ε : ι → ℝ, Tendsto ε l (𝓝 0) ∧
      ∀ᶠ i in l, (ramsey (H i) : ℝ) = (Fintype.card (W i) : ℝ) ^ (1 + ε i) := by
  refine ramsey_eq_rpow hd hH (IsBigO.trans_isLittleO (IsBigO.of_bound 8 ?_) ho)
  refine .of_forall fun i => ?_
  have hd' : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
  have h1 : 1 ≤ Real.logb 2 (2 * d i) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (d i : ℝ) * (2 * Real.logb 2 (2 * d i)) ^ 3 := by
        gcongr; linarith [clog_le_one_add (hd i)]
    _ = _ := by ring

/-- The same conclusion when `n → ∞` and `d = o(log n / (log log n)³)`. -/
theorem ramsey_eq_rpow_of_loglog (hd : ∀ i, 1 ≤ d i) (hH : ∀ i, DegenerateLE (H i) (d i))
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (ho : (fun i => (d i : ℝ)) =o[l] fun i => Real.logb 2 (Fintype.card (W i)) /
      Real.logb 2 (Real.logb 2 (Fintype.card (W i))) ^ 3) :
    ∃ ε : ι → ℝ, Tendsto ε l (𝓝 0) ∧
      ∀ᶠ i in l, (ramsey (H i) : ℝ) = (Fintype.card (W i) : ℝ) ^ (1 + ε i) := by
  have hy : Tendsto (fun i => Real.logb 2 (Fintype.card (W i))) l atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hn)
  have hz := (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp hy
  refine ramsey_eq_rpow hd hH (isLittleO_iff.mpr fun c hc => ?_)
  filter_upwards [hy.eventually_ge_atTop 1, hz.eventually_ge_atTop 2,
    isLittleO_iff.mp ho (c := c / 27) (by positivity), isLittleO_iff.mp ho (c := 1) one_pos]
    with i h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  set y := Real.logb 2 (Fintype.card (W i))
  set z := Real.logb 2 y
  have hd' : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
  have hz3 : 1 ≤ z ^ 3 := one_le_pow₀ (by linarith)
  have hyz : 0 ≤ y / z ^ 3 := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hyz] at h3 h4
  have h5 : (d i : ℝ) ≤ y := by
    rw [one_mul] at h4; exact h4.trans (div_le_self (by linarith) hz3)
  have h6 : (Nat.clog 2 (d i + 1) : ℝ) ≤ 3 * z := by
    have h7 : Real.logb 2 (2 * d i) ≤ 1 + z := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h5
      linarith
    linarith [clog_le_one_add (hd i)]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc _ ≤ c / 27 * (y / z ^ 3) * (3 * z) ^ 3 := by gcongr
    _ = _ := by field_simp; ring

end Asymptotic

end

end SudakovDegenerateRamsey
