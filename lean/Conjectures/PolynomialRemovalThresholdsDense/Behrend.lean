import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Behrend's construction for weighted means

Lemma 6 of the written proof: a dense subset of `{1, …, m}` in which no element is a non-trivial
weighted mean, with positive integer weights of sum at most `h`, of elements of the set.
-/

namespace PolynomialRemovalThresholdsDense

open Finset

/-- The property of the set `X` in Lemma 6: if `d₁ x₁ + … + d_j x_j = (d₁ + … + d_j) y` with
positive integers `dᵢ` of sum at most `h` and `xᵢ, y ∈ X`, then all `xᵢ` are equal to `y`. -/
def MeanFree (h : ℕ) (X : Finset ℕ) : Prop :=
  ∀ (j : ℕ) (d x : Fin j → ℕ) (y : ℕ), (∀ i, 0 < d i) → ∑ i, d i ≤ h → (∀ i, x i ∈ X) → y ∈ X →
    ∑ i, d i * x i = (∑ i, d i) * y → ∀ i, x i = y

/-- Points of a sphere have no non-trivial weighted means on the sphere. -/
theorem sphere_mean {s k j : ℕ} (d : Fin j → ℕ) (hd : ∀ i, 0 < d i) (x : Fin j → Fin s → ℕ)
    (y : Fin s → ℕ) (hx : ∀ i, ∑ t, x i t ^ 2 = k) (hy : ∑ t, y t ^ 2 = k)
    (h : ∀ t, ∑ i, d i * x i t = (∑ i, d i) * y t) (i : Fin j) : x i = y := by
  have h1 : ∑ i, (d i : ℤ) * ∑ t, ((x i t : ℤ) - y t) ^ 2 = 0 := by
    have e : ∀ i, ∑ t, ((x i t : ℤ) - y t) ^ 2 = 2 * k - 2 * ∑ t, (x i t : ℤ) * y t := by
      intro i
      have h2 : (∑ t, (x i t : ℤ) ^ 2) = k := by exact_mod_cast hx i
      have h3 : (∑ t, (y t : ℤ) ^ 2) = k := by exact_mod_cast hy
      calc ∑ t, ((x i t : ℤ) - y t) ^ 2
          = ∑ t, ((x i t : ℤ) ^ 2 + (y t : ℤ) ^ 2 - 2 * ((x i t : ℤ) * y t)) :=
            sum_congr rfl fun t _ => by ring
        _ = _ := by rw [sum_sub_distrib, sum_add_distrib, h2, h3, ← mul_sum]; ring
    simp_rw [e, mul_sub, sum_sub_distrib]
    have h4 : ∑ i, (d i : ℤ) * (2 * ∑ t, (x i t : ℤ) * y t) =
        ∑ i, (d i : ℤ) * (2 * k) := by
      calc ∑ i, (d i : ℤ) * (2 * ∑ t, (x i t : ℤ) * y t)
          = 2 * ∑ t, (∑ i, (d i : ℤ) * x i t) * y t := by
            simp_rw [mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun t _ => by
              rw [mul_sum]
              exact sum_congr rfl fun i _ => by ring
        _ = 2 * ∑ t, ((∑ i, (d i : ℤ)) * y t) * y t := by
            congr 1
            refine sum_congr rfl fun t _ => ?_
            congr 1
            exact_mod_cast h t
        _ = 2 * ((∑ i, (d i : ℤ)) * ∑ t, (y t : ℤ) ^ 2) := by
            rw [mul_sum, mul_sum, mul_sum]
            exact sum_congr rfl fun t _ => by ring
        _ = _ := by
            have h3 : (∑ t, (y t : ℤ) ^ 2) = k := by exact_mod_cast hy
            rw [h3, ← sum_mul]; ring
    rw [h4, sub_self]
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (Int.natCast_nonneg (d i)) (sum_nonneg fun t _ => sq_nonneg _)).1 h1 i (mem_univ i)
  have h3 : ∑ t, ((x i t : ℤ) - y t) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by exact_mod_cast (hd i).ne')
    · exact h
  funext t
  have h4 := (sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 h3 t (mem_univ t)
  have h5 := pow_eq_zero_iff two_ne_zero |>.1 h4
  omega

/-- The set built from a sphere in the box `[0, D)^s`, written in base `b ≥ h D`. -/
theorem meanFree_image {h s D b k : ℕ} (hh : 0 < h) (hb : h * D ≤ b) :
    MeanFree h ((Behrend.sphere s D k).image fun a => 1 + Behrend.map b a) := by
  intro j d x y hd hsum hx hy he i
  simp only [mem_image] at hx hy
  choose a ha hax using hx
  obtain ⟨c, hc, rfl⟩ := hy
  have hbox : ∀ {v}, v ∈ Behrend.sphere s D k → ∀ t, v t < D := fun hv t =>
    Behrend.mem_box.1 (Behrend.sphere_subset_box hv) t
  have hsq : ∀ {v}, v ∈ Behrend.sphere s D k → ∑ t, v t ^ 2 = k := fun hv =>
    (mem_filter.1 hv).2
  have e1 : Behrend.map b (∑ i, d i • a i) = Behrend.map b ((∑ i, d i) • c) := by
    rw [map_sum, map_nsmul]
    simp_rw [map_nsmul, smul_eq_mul]
    simp_rw [← hax, mul_add, sum_add_distrib, mul_one] at he
    omega
  have hlt : ∀ (t : Fin s) (z : ℕ), z ≤ (∑ i, d i) * (D - 1) → z < b := by
    intro t z hz
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hbox hc t)
    calc z ≤ (∑ i, d i) * (D - 1) := hz
      _ ≤ h * (D - 1) := Nat.mul_le_mul_right _ hsum
      _ < h * D := Nat.mul_lt_mul_of_pos_left (by omega) hh
      _ ≤ b := hb
  have e2 : ∑ i, d i • a i = (∑ i, d i) • c := by
    refine Behrend.map_injOn (d := b) ?_ ?_ e1
    · intro t
      refine hlt t _ ?_
      rw [Finset.sum_apply, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hbox (ha i) t))
    · intro t
      refine hlt t _ ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hbox hc t))
  have e3 := sphere_mean d hd a c (fun i => hsq (ha i)) (hsq hc) (fun t => by
    have := congrFun e2 t
    simpa [Finset.sum_apply] using this) i
  rw [← hax i, e3]

theorem map_lt_pow {s b : ℕ} (a : Fin s → ℕ) (ha : ∀ i, a i < b) : Behrend.map b a < b ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Behrend.map_succ', pow_succ]
    have h1 := ih (a ∘ Fin.succ) fun i => ha _
    have h2 := ha 0
    calc a 0 + Behrend.map b (a ∘ Fin.succ) * b < b + Behrend.map b (a ∘ Fin.succ) * b := by omega
      _ = (Behrend.map b (a ∘ Fin.succ) + 1) * b := by ring
      _ ≤ b ^ s * b := Nat.mul_le_mul_right _ h1

/-- **Lemma 6.** There is `C = C(h)` such that for every `m ≥ 2` there is a set
`X ⊆ {1, …, m}` with at least `m e^{-C √(log m)}` elements in which no element is a non-trivial
weighted mean with positive integer weights of sum at most `h`. -/
theorem lemma_6 (h : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∃ X : Finset ℕ,
    X ⊆ Icc 1 m ∧ (m : ℝ) * Real.exp (-C * √(Real.log m)) ≤ X.card ∧ MeanFree h X := by
  wlog hh : 0 < h generalizing h
  · obtain ⟨C, hC, H⟩ := this 1 one_pos
    refine ⟨C, hC, fun m hm => ?_⟩
    obtain ⟨X, h1, h2, h3⟩ := H m hm
    exact ⟨X, h1, h2, fun j d x y hd hs => h3 j d x y hd (hs.trans (by omega))⟩
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hlog : 0 < Real.log (4 * h) := Real.log_pos (by linarith)
  refine ⟨5 + Real.log (4 * h), by linarith, fun m hm => ?_⟩
  set C := 5 + Real.log (4 * h) with hC
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  set L := Real.log m with hL
  have hR0 : 0 < √L := Real.sqrt_pos.2 hL0
  have hRR : √L * √L = L := Real.mul_self_sqrt hL0.le
  by_cases hsmall : √L ≤ C
  · refine ⟨{1}, by simp; omega, ?_, ?_⟩
    · have h1 : (m : ℝ) = Real.exp L := (Real.exp_log hm0).symm
      rw [h1, ← Real.exp_add]
      simp only [card_singleton, Nat.cast_one]
      rw [Real.exp_le_one_iff]
      nlinarith
    · intro j d x y _ _ hx hy _ i
      rw [mem_singleton.1 (hx i), mem_singleton.1 hy]
  push Not at hsmall
  set s := ⌊√L⌋₊ with hs
  have hs1 : (s : ℝ) ≤ √L := Nat.floor_le hR0.le
  have hs2 : √L < s + 1 := Nat.lt_floor_add_one _
  have hs3 : √L / 2 ≤ s := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hs0' : s ≠ 0 := by
    intro h0
    rw [h0] at hs0
    simp at hs0
  set u : ℝ := Real.exp (L / s) with hu
  have hus : u ^ s = m := by
    rw [hu, ← Real.exp_nat_mul, mul_div_cancel₀ _ hs0.ne', hL, Real.exp_log hm0]
  have hu1 : √L ≤ L / s := by rw [le_div_iff₀ hs0]; nlinarith
  have hu2 : L / s ≤ 2 * √L := by rw [div_le_iff₀ hs0]; nlinarith
  have hu3 : 4 * h ≤ u := by
    have : Real.log (4 * h) ≤ L / s := by linarith
    calc (4 : ℝ) * h = Real.exp (Real.log (4 * h)) := (Real.exp_log (by linarith)).symm
      _ ≤ u := Real.exp_le_exp.2 this
  set b := ⌊u⌋₊ with hb
  have hb1 : (b : ℝ) ≤ u := Nat.floor_le (Real.exp_pos _).le
  have hb2 : u < b + 1 := Nat.lt_floor_add_one _
  set D := b / h with hD
  have hD1 : h * D ≤ b := Nat.mul_div_le _ _
  have hD2 : b < h * (D + 1) := by
    have := Nat.lt_div_mul_add (a := b) hh
    rw [mul_add, mul_one, mul_comm]; exact this
  have hD3 : u / (4 * h) ≤ D := by
    have h1 : (b : ℝ) + 1 ≤ h * (D + 1) := by exact_mod_cast hD2
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hD4 : (D : ℝ) ≤ u := by
    refine le_trans ?_ hb1
    exact_mod_cast Nat.div_le_self _ _
  have hu0 : 0 < u := Real.exp_pos _
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD3
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere s D
  refine ⟨(Behrend.sphere s D k).image fun a => 1 + Behrend.map b a, ?_, ?_,
    meanFree_image hh hD1⟩
  · have hbox : ∀ {v}, v ∈ Behrend.sphere s D k → ∀ t, v t < b := fun hv t =>
      (Behrend.mem_box.1 (Behrend.sphere_subset_box hv) t).trans_le (Nat.div_le_self _ _)
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    have h1 := map_lt_pow a (hbox ha)
    have h2 : b ^ s ≤ m := by
      have : (b : ℝ) ^ s ≤ m := hus ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) hb1 s
      exact_mod_cast this
    rw [mem_Icc]
    omega
  · rw [card_image_of_injOn]
    swap
    · intro a ha a' ha' he
      have hbox : ∀ {v}, v ∈ Behrend.sphere s D k → ∀ t, v t < b := fun hv t =>
        (Behrend.mem_box.1 (Behrend.sphere_subset_box hv) t).trans_le (Nat.div_le_self _ _)
      exact Behrend.map_injOn (d := b) (hbox ha) (hbox ha') (by simpa using he)
    refine le_trans ?_ hk
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have e1 : (m : ℝ) * Real.exp (-(√L * Real.log (4 * h))) ≤ D ^ s := by
      calc (m : ℝ) * Real.exp (-(√L * Real.log (4 * h)))
          ≤ m * Real.exp (-(s * Real.log (4 * h))) := by gcongr
        _ = (u / (4 * h)) ^ s := by
            rw [div_pow, hus, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
            rfl
        _ ≤ D ^ s := by gcongr
    have e2 : (s : ℝ) * D ^ 2 ≤ Real.exp (5 * √L) := by
      calc (s : ℝ) * D ^ 2 ≤ Real.exp √L * u ^ 2 := by
            gcongr
            linarith [Real.add_one_le_exp √L]
        _ = Real.exp (√L + 2 * (L / s)) := by
            rw [Real.exp_add, hu, ← Real.exp_nat_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc (m : ℝ) * Real.exp (-C * √L) * (s * D ^ 2)
        ≤ m * Real.exp (-C * √L) * Real.exp (5 * √L) := by gcongr
      _ = m * Real.exp (-(√L * Real.log (4 * h))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          rw [hC]; ring
      _ ≤ _ := e1

end PolynomialRemovalThresholdsDense
