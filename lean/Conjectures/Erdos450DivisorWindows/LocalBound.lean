import Conjectures.Erdos450DivisorWindows.Sieve
import Conjectures.Erdos450DivisorWindows.SmoothPart
import Conjectures.Erdos450DivisorWindows.LogMeasure

/-!
# The local bound (6) for one specified smooth part

For `2 ≤ z`, `1 ≤ a`, `4 a z^100 ≤ n` and `2 a n z^100 ≤ y`, the number of marked `m` in
`(u, u+y]` whose `z`-smooth part is exactly `a` is at most `C₆ y L(a) / (a (log z)^2)`, with an
absolute constant `C₆` (`local_bound`).  In the application `H = min(n, y/n)`, `a ≤ H^{3/8}` and
`z ≤ H^{1/1000}`, so both conditions hold for large `H`.
-/

namespace Erdos450DivisorWindows

open Erdos301Density Finset

instance (n : ℕ) : DecidablePred (Marked n) := fun m =>
  decidable_of_iff ((Finset.Ioo n (2 * n)).filter (· ∣ m)).Nonempty (by
    simp [Marked, Finset.Nonempty, and_assoc])

theorem nat_div_sub_le (u y q : ℕ) (hq : 0 < q) :
    (((u + y) / q : ℕ) : ℝ) - ((u / q : ℕ) : ℝ) ≤ (y : ℝ) / q + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (((u + y) / q : ℕ) : ℝ) ≤ ((u + y : ℕ) : ℝ) / q := Nat.cast_div_le
  have h2 : (u : ℝ) < ((u / q : ℕ) : ℝ) * q + q := by
    have := Nat.lt_div_mul_add (a := u) hq
    exact_mod_cast this
  have h3 : (u : ℝ) / q - 1 < ((u / q : ℕ) : ℝ) := by
    rw [div_sub_one hq'.ne', div_lt_iff₀ hq']; linarith
  push_cast at h1
  rw [add_div] at h1
  linarith

/-- **The local bound (6).** -/
theorem local_bound : ∃ C6 : ℝ, 0 < C6 ∧ ∀ n y u z a : ℕ, 2 ≤ z → 1 ≤ a →
    4 * a * z ^ 100 ≤ n → 2 * a * n * z ^ 100 ≤ y →
    (((Finset.Ioc u (u + y)).filter (fun m => Marked n m ∧ sm z m = a)).card : ℝ) ≤
      C6 * y * divisorLogLength a / (a * Real.log z ^ 2) := by
  classical
  obtain ⟨Cr, hCr, hrc⟩ := rough_count_le
  obtain ⟨Cw, hCw, hws⟩ := window_sum_le
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * Cr * Cw / Real.log 2, by positivity, fun n y u z a hz ha hn hy => ?_⟩
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hL : 0 < Real.log z := Real.log_pos hz'
  have hz100 : 1 ≤ z ^ 100 := Nat.one_le_pow _ _ (by omega)
  have hn0 : 0 < n := by nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  set W := (Finset.Ioc u (u + y)).filter (fun m => Marked n m ∧ sm z m = a) with hW
  -- the witness divisor
  let dOf : ℕ → ℕ := fun m => if h : Marked n m then Classical.choose h else 0
  have hdOf : ∀ m, Marked n m → n < dOf m ∧ dOf m < 2 * n ∧ dOf m ∣ m := by
    intro m hm
    simp only [dOf, hm, ↓reduceDIte]
    exact Classical.choose_spec hm
  let Dof : ℕ → ℕ := fun m => dOf m / sm z (dOf m)
  let Kof : ℕ → ℕ := fun m => (m / dOf m) / sm z (m / dOf m)
  set SD := (Finset.Icc 1 (2 * n)).filter (fun D => rough z D ∧
    ∃ s ∈ a.divisors, Real.log n - Real.log D ∈ Set.Ioo (Real.log s - Real.log 2) (Real.log s))
    with hSD
  set Kset : ℕ → Finset ℕ := fun D => (Finset.Ioc (u / (a * D)) ((u + y) / (a * D))).filter
    (rough z) with hKset
  -- the structure of a counted integer
  have hstr : ∀ m ∈ W, Dof m ∈ SD ∧ Kof m ∈ Kset (Dof m) ∧ m = a * Dof m * Kof m := by
    intro m hm
    rw [hW, Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hum, hmy⟩, hmk, hsm⟩ := hm
    obtain ⟨hd1, hd2, hdm⟩ := hdOf m hmk
    set d := dOf m with hd
    have hm0 : m ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    set k := m / d with hk
    have hmdk : m = d * k := (Nat.mul_div_cancel' hdm).symm
    have hk0 : k ≠ 0 := by rintro h; rw [h, mul_zero] at hmdk; exact hm0 hmdk
    have hsplit : a = sm z d * sm z k := by rw [← hsm, hmdk, sm_mul hd0 hk0]
    have hdD : d = sm z d * Dof m := (sm_mul_div hd0).symm
    have hkK : k = sm z k * Kof m := (sm_mul_div hk0).symm
    have hmaDK : m = a * Dof m * Kof m := by
      rw [hsplit]
      calc m = d * k := hmdk
        _ = (sm z d * Dof m) * (sm z k * Kof m) := by rw [← hdD, ← hkK]
        _ = _ := by ring
    have hD0 : Dof m ≠ 0 := by rintro h; rw [h, mul_zero] at hdD; exact hd0 hdD
    have hK0 : Kof m ≠ 0 := by rintro h; rw [h, mul_zero] at hkK; exact hk0 hkK
    have hsa : sm z d ∈ a.divisors := Nat.mem_divisors.2 ⟨⟨sm z k, hsplit⟩, by omega⟩
    refine ⟨?_, ?_, hmaDK⟩
    · rw [hSD, Finset.mem_filter, Finset.mem_Icc]
      have hDd : Dof m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) ⟨sm z d, by rw [mul_comm]; exact hdD⟩
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 hD0, by omega⟩, rough_div_sm hd0, sm z d, hsa, ?_⟩
      have hsR : (0 : ℝ) < sm z d := by exact_mod_cast sm_pos z d
      have hDR : (0 : ℝ) < Dof m := by exact_mod_cast Nat.pos_of_ne_zero hD0
      have e1 : (n : ℝ) < sm z d * Dof m := by rw [← Nat.cast_mul, ← hdD]; exact_mod_cast hd1
      have e2 : (sm z d : ℝ) * Dof m < 2 * n := by
        rw [← Nat.cast_mul, ← hdD]; exact_mod_cast hd2
      have l1 := Real.log_lt_log hnR e1
      have l2 := Real.log_lt_log (by positivity) e2
      rw [Real.log_mul hsR.ne' hDR.ne'] at l1 l2
      rw [Real.log_mul two_ne_zero hnR.ne'] at l2
      constructor <;> linarith
    · rw [hKset, Finset.mem_filter, Finset.mem_Ioc]
      have hq : 0 < a * Dof m := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hD0)
      refine ⟨⟨?_, ?_⟩, rough_div_sm hk0⟩
      · rw [Nat.div_lt_iff_lt_mul hq]
        calc u < m := hum
          _ = Kof m * (a * Dof m) := by rw [mul_comm]; exact hmaDK
      · rw [Nat.le_div_iff_mul_le hq]
        calc Kof m * (a * Dof m) = m := by rw [mul_comm]; exact hmaDK.symm
          _ ≤ u + y := hmy
  -- injection into pairs
  have hcard : W.card ≤ (SD.sigma Kset).card := by
    apply Finset.card_le_card_of_injOn (fun m => (⟨Dof m, Kof m⟩ : Σ _ : ℕ, ℕ))
    · intro m hm
      have := hstr m hm
      rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨this.1, this.2.1⟩
    · intro m1 hm1 m2 hm2 he
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at he
      rw [(hstr m1 hm1).2.2, (hstr m2 hm2).2.2, he.1, he.2]
  rw [Finset.card_sigma] at hcard
  -- each fibre over `D`
  have hK : ∀ D ∈ SD, ((Kset D).card : ℝ) ≤ (2 * Cr * y / (a * Real.log z)) * (1 / (D : ℝ)) := by
    intro D hD
    rw [hSD, Finset.mem_filter, Finset.mem_Icc] at hD
    have hD1 := hD.1.1
    have hD2 := hD.1.2
    have hq : 0 < a * D := Nat.mul_pos (by omega) (by omega)
    have hqR : (0 : ℝ) < a * D := by exact_mod_cast hq
    have hzq : z ^ 100 ≤ y / (a * D) := by
      rw [Nat.le_div_iff_mul_le hq]
      calc z ^ 100 * (a * D) ≤ z ^ 100 * (a * (2 * n)) := by gcongr
        _ = 2 * a * n * z ^ 100 := by ring
        _ ≤ y := hy
    have huv : u / (a * D) + z ^ 100 ≤ (u + y) / (a * D) :=
      le_trans (by omega) ((Nat.div_add_div_le_add_div (x := u) (y := y) (z := a * D)))
    have h1 := hrc z hz _ _ huv
    have h2 := nat_div_sub_le u y (a * D) hq
    have hyq : (1 : ℝ) ≤ (y : ℝ) / (a * D) := by
      have : (1 : ℝ) ≤ ((y / (a * D) : ℕ) : ℝ) := by exact_mod_cast le_trans hz100 hzq
      refine this.trans ?_
      have := Nat.cast_div_le (α := ℝ) (m := y) (n := a * D)
      push_cast at this; exact this
    push_cast at h2
    calc ((Kset D).card : ℝ) ≤ Cr * ((((u + y) / (a * D) : ℕ) : ℝ) - ((u / (a * D) : ℕ) : ℝ)) /
          Real.log z := h1
      _ ≤ Cr * (2 * ((y : ℝ) / (a * D))) / Real.log z := by gcongr; linarith
      _ = (2 * Cr * y / (a * Real.log z)) * (1 / (D : ℝ)) := by field_simp
  -- the sum over `D`
  have hsumD : ∑ D ∈ SD, 1 / (D : ℝ) ≤
      (2 / Real.log 2) * (Cw / Real.log z) * (MeasureTheory.volume (openLogUnion a)).toReal := by
    apply sum_le_of_local SD (fun D => 1 / (D : ℝ)) (fun D _ => by positivity)
      (fun D => Real.log n - Real.log D) (openLogUnion a) (volume_openLogUnion_ne_top a) hl2
    · intro D hD
      rw [hSD, Finset.mem_filter] at hD
      obtain ⟨s, hs, hsI⟩ := hD.2.2
      refine ⟨Real.log s - Real.log 2, by rw [sub_add_cancel]; exact hsI, ?_⟩
      intro t ht
      rw [sub_add_cancel] at ht
      simp only [openLogUnion, Set.mem_iUnion]
      exact ⟨s, hs, ht⟩
    · positivity
    · intro t
      set F := SD.filter (fun D : ℕ => |Real.log n - Real.log D - t| ≤ Real.log 2 / 2) with hF
      rcases F.eq_empty_or_nonempty with h | ⟨D0, hD0⟩
      · rw [h, Finset.sum_empty]; positivity
      set R := Real.exp (Real.log n - t - Real.log 2 / 2) with hR
      have h2R : 2 * R = Real.exp (Real.log n - t + Real.log 2 / 2) := by
        rw [hR, show Real.log n - t + Real.log 2 / 2 = Real.log 2 + (Real.log n - t - Real.log 2 / 2)
          by ring, Real.exp_add, Real.exp_log two_pos]
      have hmemF : ∀ D ∈ F, rough z D ∧ R ≤ D ∧ (D : ℝ) ≤ 2 * R := by
        intro D hDF
        rw [hF, Finset.mem_filter, hSD, Finset.mem_filter, Finset.mem_Icc] at hDF
        have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
        rw [abs_le] at hDF
        refine ⟨hDF.1.2.1, ?_, ?_⟩
        · rw [hR, ← Real.exp_log hDR]; apply Real.exp_le_exp.2; linarith [hDF.2.2]
        · rw [h2R, ← Real.exp_log hDR]; apply Real.exp_le_exp.2; linarith [hDF.2.1]
      have hR2 : 2 * (z : ℝ) ^ 100 ≤ R := by
        have hD0F := hD0
        rw [hF, Finset.mem_filter, hSD, Finset.mem_filter, Finset.mem_Icc] at hD0F
        obtain ⟨⟨⟨hD01, _⟩, _, s, hs, hsI⟩, _⟩ := hD0F
        have hD0R : (0 : ℝ) < D0 := by exact_mod_cast (show 0 < D0 by omega)
        have hsa : (s : ℝ) ≤ a := by
          exact_mod_cast Nat.le_of_dvd (by omega) (Nat.mem_divisors.1 hs).1
        have hs0 : (0 : ℝ) < s := by
          exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hs).1 (by omega)
        -- `n < s D0 ≤ a D0`
        have hlt : (n : ℝ) < s * D0 := by
          have := hsI.2
          rw [sub_lt_iff_lt_add, ← Real.log_mul hs0.ne' hD0R.ne'] at this
          exact (Real.log_lt_log_iff hnR (by positivity)).1 this
        have hle := (hmemF D0 hD0).2.2
        have hnz : (4 * a * z ^ 100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at hnz
        have : (n : ℝ) < a * (2 * R) := by
          calc (n : ℝ) < s * D0 := hlt
            _ ≤ a * D0 := by gcongr
            _ ≤ a * (2 * R) := by gcongr
        nlinarith
      exact hws z hz R hR2 F hmemF
  have hvol := volume_openLogUnion_toReal_le a
  have hsum2 : ∑ D ∈ SD, 1 / (D : ℝ) ≤ (2 / Real.log 2) * (Cw / Real.log z) * divisorLogLength a :=
    hsumD.trans (by gcongr)
  calc (W.card : ℝ) ≤ ∑ D ∈ SD, ((Kset D).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ D ∈ SD, (2 * Cr * y / (a * Real.log z)) * (1 / (D : ℝ)) := Finset.sum_le_sum hK
    _ = (2 * Cr * y / (a * Real.log z)) * ∑ D ∈ SD, 1 / (D : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (2 * Cr * y / (a * Real.log z)) *
          ((2 / Real.log 2) * (Cw / Real.log z) * divisorLogLength a) := by gcongr
    _ = 4 * Cr * Cw / Real.log 2 * y * divisorLogLength a / (a * Real.log z ^ 2) := by
        field_simp; ring

end Erdos450DivisorWindows
