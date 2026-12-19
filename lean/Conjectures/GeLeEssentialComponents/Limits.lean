import Conjectures.GeLeEssentialComponents.Main
import Conjectures.GeLeEssentialComponents.Asymptotics

/-!
# Passing to the limit

With the gap `g ≈ n^{1/4}`, the window `D ≈ n^{1/2 - η/4}` and the variance proxy
`s ≈ k K n^{1-η}`, every error term in `card_Afin_le`, `card_Afin_ge` and `card_sum_le`
is `o(q^n)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GeLeEssentialComponents

open Polynomial Finset Filter Topology Pointwise

attribute [local instance 10] Classical.propDecidable

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The gap `g = ⌊n^{1/4}⌋`. -/
noncomputable def gN (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊

theorem gN_le_rpow (n : ℕ) : (gN n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
  Nat.floor_le (by positivity)

theorem rpow_lt_gN (n : ℕ) : (n : ℝ) ^ (1 / 4 : ℝ) < gN n + 1 := Nat.lt_floor_add_one _

theorem one_le_rpow_nat {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) : (1 : ℝ) ≤ (n : ℝ) ^ a :=
  Real.one_le_rpow (by exact_mod_cast hn) ha

theorem gN_le (n : ℕ) : gN n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gN]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ^ (1 / 4 : ℝ) ≤ n := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = n := Real.rpow_one _
    exact_mod_cast (gN_le_rpow n).trans this

theorem qR_ge_two : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast q_ge_two (F := F)

theorem qR_pos : (0 : ℝ) < Fintype.card F := by linarith [qR_ge_two (F := F)]

theorem inv_pow_gN_le (n : ℕ) :
    ((Fintype.card F : ℝ) ^ gN n)⁻¹ ≤ (Fintype.card F : ℝ) *
      Real.exp (-Real.log (Fintype.card F) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
  set Q := (Fintype.card F : ℝ)
  have hQ : 0 < Q := qR_pos
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by linarith [qR_ge_two (F := F)])
  have e1 : Q ^ gN n = Real.exp (gN n * Real.log Q) := by
    rw [Real.exp_nat_mul, Real.exp_log hQ]
  rw [e1, ← Real.exp_neg]
  rw [show Q * Real.exp (-Real.log Q * (n : ℝ) ^ (1 / 4 : ℝ)) =
    Real.exp (Real.log Q + -Real.log Q * (n : ℝ) ^ (1 / 4 : ℝ)) by
      rw [Real.exp_add, Real.exp_log hQ]]
  apply Real.exp_le_exp.mpr
  have := rpow_lt_gN n
  nlinarith

theorem tendsto_inv_pow_gN (P : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ P * ((Fintype.card F : ℝ) ^ gN n)⁻¹) atTop (𝓝 0) := by
  set Q := (Fintype.card F : ℝ)
  have hL : 0 < Real.log Q := Real.log_pos (by linarith [qR_ge_two (F := F)])
  have hlim := (tendsto_poly_exp P (Real.log Q) (1 / 4) hL (by norm_num)).const_mul Q
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n; have := qR_pos (F := F); positivity
  · filter_upwards with n
    have := inv_pow_gN_le (F := F) n
    calc (n : ℝ) ^ P * (Q ^ gN n)⁻¹ ≤ (n : ℝ) ^ P *
          (Q * Real.exp (-Real.log Q * (n : ℝ) ^ (1 / 4 : ℝ))) := by gcongr
      _ = _ := by ring

theorem tendsto_gN_sqrt :
    Tendsto (fun n : ℕ => ((gN n : ℝ) + 1) * √((Fintype.card F : ℝ) / (2 * (n + 1))))
      atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_sqrt (1 / 4) (by norm_num) (Fintype.card F : ℝ)
    (Nat.cast_nonneg _)).const_mul 2
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := one_le_rpow_nat hn (a := 1 / 4) (by norm_num)
    have h2 := gN_le_rpow n
    have h3 : (0 : ℝ) ≤ √((Fintype.card F : ℝ) / (2 * (n + 1))) := Real.sqrt_nonneg _
    nlinarith

theorem pow_sub_div_pow {Q : ℝ} (hQ : 0 < Q) {n g : ℕ} (h : g ≤ n) :
    Q ^ (n - g) = Q ^ n * (Q ^ g)⁻¹ := pow_sub₀ Q hQ.ne' h

theorem atomBd_eq (n : ℕ) : atomBd F n =
    (Fintype.card F : ℝ) ^ n * √((Fintype.card F : ℝ) / (2 * (n + 1))) := rfl

/-- The witness has density exactly `α`. -/
theorem tendsto_card_Afin {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Tendsto (fun n => (#(Afin F α n) : ℝ) / (Fintype.card F : ℝ) ^ n) atTop (𝓝 α) := by
  set Q := (Fintype.card F : ℝ)
  have hQ : 0 < Q := qR_pos
  set e := fun n : ℕ => ((gN n : ℝ) + 1) * √(Q / (2 * (n + 1))) + (Q ^ gN n)⁻¹
  have he : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_gN_sqrt (F := F)).add (by simpa using tendsto_inv_pow_gN (F := F) 0)
    rw [add_zero] at this; exact this
  have hup : Tendsto (fun n => α + e n) atTop (𝓝 α) := by simpa using he.const_add α
  have hlo : Tendsto (fun n => α - e n) atTop (𝓝 α) := by simpa using he.const_sub α
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup ?_ ?_
  · intro n
    have h := card_Afin_ge (F := F) hα1 n (gN n)
    rw [atomBd_eq, pow_sub_div_pow hQ (gN_le n)] at h
    have hQn : 0 < Q ^ n := pow_pos hQ n
    rw [le_div_iff₀ hQn]
    have h3 : (0 : ℝ) ≤ √(Q / (2 * (n + 1))) := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ (Q ^ gN n)⁻¹ := by positivity
    simp only [e]
    nlinarith
  · intro n
    have h := card_Afin_le (F := F) hα0 hα1 n (gN n)
    rw [atomBd_eq, pow_sub_div_pow hQ (gN_le n)] at h
    have hQn : 0 < Q ^ n := pow_pos hQ n
    rw [div_le_iff₀ hQn]
    simp only [e]
    nlinarith

theorem coe_Hfin (H : Set F[X]) (n : ℕ) : (Hfin F H n : Set F[X]) = H ∩ V F n := by
  ext x; simp [Hfin, mem_Vfin, V, and_comm]

theorem sumsUpTo_mono {k : ℕ} {S T : Set F[X]} (h : S ⊆ T) : sumsUpTo k S ⊆ sumsUpTo k T := by
  rintro x ⟨m, hm, f, hf, rfl⟩
  exact ⟨m, hm, f, fun l => h (hf l), rfl⟩

/-- The truncated sumset `A_n + H_n` also has density exactly `α`. -/
theorem tendsto_card_sum {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i k : ℕ} {H : Set F[X]}
    (hne : H.Nonempty) (hH : H ⊆ sumsUpTo k (Sset F i)) :
    Tendsto (fun n => (#(Afin F α n + Hfin F H n) : ℝ) / (Fintype.card F : ℝ) ^ n)
      atTop (𝓝 α) := by
  set Q := (Fintype.card F : ℝ)
  have hQ : 0 < Q := qR_pos
  obtain ⟨K, η, hη0, hη1, hK0, hsp⟩ := sparse (F := F) i
  set a : ℝ := 1 / 2 - η / 4
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a < 1 / 2 := by simp only [a]; linarith
  set P : ℕ := (Ngen F i + 1) * k
  set c : ℝ := 1 / (2 * (k * K + 2))
  have hkK : 0 ≤ (k : ℝ) * K := mul_nonneg (Nat.cast_nonneg k) hK0
  have hc : 0 < c := by simp only [c]; positivity
  set Dn : ℕ → ℕ := fun n => ⌈(n : ℝ) ^ a⌉₊
  set sN : ℕ → ℕ := fun n => ⌈(k : ℝ) * (K * (n : ℝ) ^ (1 - η))⌉₊ + 1
  -- the error terms
  set e := fun n : ℕ => ((gN n : ℝ) + 1) * √(Q / (2 * (n + 1))) +
    2 * ((n : ℝ) ^ a * √(Q / (2 * (n + 1)))) +
    Q ^ P * ((n : ℝ) ^ P * Real.exp (-c * (n : ℝ) ^ (η / 2))) +
    Q ^ P * ((n : ℝ) ^ P * (Q ^ gN n)⁻¹)
  have he : Tendsto e atTop (𝓝 0) := by
    have t1 := tendsto_gN_sqrt (F := F)
    have t2 := (tendsto_rpow_mul_sqrt a ha1 Q (Nat.cast_nonneg _)).const_mul 2
    have t3 := (tendsto_poly_exp P c (η / 2) hc (by linarith)).const_mul (Q ^ P)
    have t4 := (tendsto_inv_pow_gN (F := F) P).const_mul (Q ^ P)
    rw [mul_zero] at t2 t3 t4
    have := ((t1.add t2).add t3).add t4
    simp only [add_zero] at this
    exact this
  have e0 : Tendsto (fun n => ((gN n : ℝ) + 1) * √(Q / (2 * (n + 1))) + (Q ^ gN n)⁻¹) atTop
      (𝓝 0) := by
    have := (tendsto_gN_sqrt (F := F)).add (by simpa using tendsto_inv_pow_gN (F := F) 0)
    rw [add_zero] at this; exact this
  have hup : Tendsto (fun n => α + e n) atTop (𝓝 α) := by simpa using he.const_add α
  have hlo : Tendsto (fun n => α - (((gN n : ℝ) + 1) * √(Q / (2 * (n + 1))) + (Q ^ gN n)⁻¹))
      atTop (𝓝 α) := by simpa using e0.const_sub α
  obtain ⟨h0, hh0⟩ := hne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_gt_atTop h0.natDegree] with n hn
    have hnem : (Hfin F H n).Nonempty := by
      refine ⟨h0, ?_⟩
      rw [Hfin, mem_filter, mem_Vfin]
      exact ⟨(degree_le_natDegree).trans_lt (by exact_mod_cast hn), hh0⟩
    have hle : (#(Afin F α n) : ℝ) ≤ #(Afin F α n + Hfin F H n) := by
      exact_mod_cast card_le_card_add_right hnem
    have h := card_Afin_ge (F := F) hα1 n (gN n)
    rw [atomBd_eq, pow_sub_div_pow hQ (gN_le n)] at h
    have hQn : 0 < Q ^ n := pow_pos hQ n
    rw [le_div_iff₀ hQn]
    have h3 : (0 : ℝ) ≤ √(Q / (2 * (n + 1))) := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ (Q ^ gN n)⁻¹ := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hna : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_rpow_nat hn ha0.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - η) := one_le_rpow_nat hn (by linarith)
    -- the window `D`
    have hD1 : (n : ℝ) ^ a ≤ Dn n := Nat.le_ceil _
    have hD2 : (Dn n : ℝ) < (n : ℝ) ^ a + 1 := Nat.ceil_lt_add_one (by positivity)
    have hDpos : 0 < Dn n := by exact_mod_cast (show (0 : ℝ) < Dn n by linarith)
    -- the variance proxy `s`
    have hs1 : (k : ℝ) * (K * (n : ℝ) ^ (1 - η)) ≤ sN n := by
      simp only [sN]; push_cast; linarith [Nat.le_ceil ((k : ℝ) * (K * (n : ℝ) ^ (1 - η)))]
    have hs2 : (sN n : ℝ) ≤ (k * K + 2) * (n : ℝ) ^ (1 - η) := by
      simp only [sN]; push_cast
      have := Nat.ceil_lt_add_one (show 0 ≤ (k : ℝ) * (K * (n : ℝ) ^ (1 - η)) by positivity)
      nlinarith
    have hwt : ∀ u ∈ Uset F i k n, wt u ≤ sN n := by
      intro u hu
      have := wt_Uset_le (hsp n hn) hu
      exact_mod_cast this.trans hs1
    have h := card_sum_le (F := F) hα0 hα1 hn hH (gN n) (Dn n) (sN n) (by simp [sN])
      hDpos hwt
    rw [atomBd_eq, pow_sub_div_pow hQ (gN_le n)] at h
    -- the exponential factor
    have hexp : Real.exp (-((Dn n : ℝ) ^ 2) / (2 * (sN n : ℝ))) ≤
        Real.exp (-c * (n : ℝ) ^ (η / 2)) := by
      apply Real.exp_le_exp.mpr
      have hspos : (0 : ℝ) < sN n := by simp only [sN]; positivity
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have e1 : ((n : ℝ) ^ a) ^ 2 = (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (1 - η) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        congr 1; simp only [a]; push_cast; ring
      have e2 : c * (2 * (sN n : ℝ)) ≤ (n : ℝ) ^ (1 - η) := by
        simp only [c]
        rw [show 1 / (2 * ((k : ℝ) * K + 2)) * (2 * (sN n : ℝ)) = sN n / (k * K + 2) by
          field_simp]
        rw [div_le_iff₀ (by positivity)]; linarith
      have e3 : ((n : ℝ) ^ a) ^ 2 ≤ (Dn n : ℝ) ^ 2 := by gcongr
      have hη : (0 : ℝ) ≤ (n : ℝ) ^ (η / 2) := by positivity
      calc c * (n : ℝ) ^ (η / 2) * (2 * (sN n : ℝ)) = (n : ℝ) ^ (η / 2) * (c * (2 * sN n)) := by
            ring
        _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (1 - η) := by gcongr
        _ ≤ _ := by rw [← e1]; exact e3
    have hU : (#(Uset F i k n) : ℝ) ≤ Q ^ P * (n : ℝ) ^ P := by
      have := card_Uset_le (F := F) i k n hn
      have h' : (#(Uset F i k n) : ℝ) ≤ ((((Fintype.card F * n) ^ (Ngen F i + 1)) ^ k : ℕ) : ℝ) := by
        exact_mod_cast this
      refine h'.trans (le_of_eq ?_)
      push_cast
      rw [← pow_mul, mul_pow]
    have hQn : 0 < Q ^ n := pow_pos hQ n
    rw [div_le_iff₀ hQn]
    have h3 : (0 : ℝ) ≤ √(Q / (2 * (n + 1))) := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ (Q ^ gN n)⁻¹ := by positivity
    have h5 : 0 ≤ Real.exp (-((Dn n : ℝ) ^ 2) / (2 * (sN n : ℝ))) := (Real.exp_pos _).le
    have h6 : (0 : ℝ) ≤ #(Uset F i k n) := Nat.cast_nonneg _
    have hDb : (Dn n : ℝ) ≤ 2 * (n : ℝ) ^ a := by linarith
    have k1 : (#(Uset F i k n) : ℝ) * Real.exp (-((Dn n : ℝ) ^ 2) / (2 * (sN n : ℝ))) ≤
        Q ^ P * (n : ℝ) ^ P * Real.exp (-c * (n : ℝ) ^ (η / 2)) := by
      apply mul_le_mul hU hexp h5 (by positivity)
    have k2 : (#(Uset F i k n) : ℝ) * (Q ^ gN n)⁻¹ ≤ Q ^ P * (n : ℝ) ^ P * (Q ^ gN n)⁻¹ :=
      mul_le_mul_of_nonneg_right hU h4
    have k3 : (Dn n : ℝ) * √(Q / (2 * (n + 1))) ≤ 2 * (n : ℝ) ^ a * √(Q / (2 * (n + 1))) :=
      mul_le_mul_of_nonneg_right hDb h3
    simp only [e]
    nlinarith
