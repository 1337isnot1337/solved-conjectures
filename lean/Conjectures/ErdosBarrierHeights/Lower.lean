import Conjectures.ErdosBarrierHeights.SuccessMoments

/-!
# The lower bound in probability for the divisor barrier height
-/

namespace ErdosBarrierHeights

open Filter Finset
open scoped Classical

variable {b C : ℝ} {f : ℕ → ℝ}

theorem DivisorLike.pow_omega_le (hf : DivisorLike b C f) (hb : 1 < b) {m : ℕ} (hm : m ≠ 0) :
    b ^ m.primeFactors.card ≤ f m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    rw [Nat.primeFactors_prime_pow hn.ne' hp, card_singleton, pow_one]
    exact (hf.pow p hp n hn).1
  | zero => exact absurd rfl hm
  | one => simp [hf.one]
  | coprime x y hx hy hxy ihx ihy =>
    rw [Nat.Coprime.primeFactors_mul hxy, card_union_of_disjoint hxy.disjoint_primeFactors,
      pow_add, hf.mul hxy]
    have := ihx (by omega)
    have := ihy (by omega)
    have := hf.nonneg x
    gcongr

/-- A successful shift forces a large barrier height. -/
theorem barrierHeight_ge_of_success (hf : DivisorLike b C f) (hb : 1 < b) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {t N h n : ℕ} {Q : ℝ} (hh : h ∈ Icc 1 N) (hn : N < n)
    (hbt : (2 * N : ℝ) ≤ b ^ t) (hs : hits P h n ∈ goodSets P t Q) :
    (N : ℝ) ≤ barrierHeight f n := by
  rw [mem_Icc] at hh
  have hcard := (mem_powersetCard.1 (mem_filter.1 hs).1).2
  have hsub : hits P h n ⊆ (n - h).primeFactors := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨hP p h1, (Nat.modEq_iff_dvd' (by omega)).1 h2.symm, by omega⟩
  have h1 : t ≤ (n - h).primeFactors.card := hcard ▸ card_le_card hsub
  have h2 := hf.pow_omega_le hb (m := n - h) (by omega)
  have h3 : b ^ t ≤ b ^ (n - h).primeFactors.card := pow_le_pow_right₀ hb.le h1
  have h4 := (barrierHeight_isGreatest f (show 2 ≤ n by omega)).2 ⟨h, hh.1, by omega, rfl⟩
  have h5 : (h : ℝ) ≤ N := by exact_mod_cast hh.2
  linarith

/-- The elementary optimization after the Cauchy–Schwarz inequality. -/
theorem second_moment_ratio {δ a X G : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 1 / δ ≤ a) (hX : 0 < X)
    (hG : ((1 - δ) * a * X) ^ 2 ≤ G * ((1 - δ) * a * X + (1 + δ) * a ^ 2 * X)) :
    (1 - 4 * δ) * X ≤ G := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h1 : 1 ≤ δ * a := by rw [div_le_iff₀ hδ] at ha; linarith
  have hpos : 0 < (1 + 2 * δ) * a ^ 2 * X := by positivity
  have h2 : (1 - δ) * a * X + (1 + δ) * a ^ 2 * X ≤ (1 + 2 * δ) * a ^ 2 * X := by
    have : (1 - δ) * a ≤ δ * a * a := by
      have h3 : (1 - δ) * a ≤ 1 * a := by gcongr; linarith
      have h4 : 1 * a ≤ δ * a * a := by gcongr
      linarith
    nlinarith
  have h0 : 0 ≤ 1 - δ := by linarith
  have hG0 : 0 ≤ G := by
    by_contra hneg
    have h3 : 0 < (1 - δ) * a * X + (1 + δ) * a ^ 2 * X := by positivity
    nlinarith [mul_pos_of_neg_of_neg (not_le.1 hneg) (neg_neg_of_pos h3), sq_nonneg ((1 - δ) * a * X)]
  have h3 : ((1 - δ) * a * X) ^ 2 ≤ G * ((1 + 2 * δ) * a ^ 2 * X) :=
    hG.trans (by gcongr)
  refine le_of_mul_le_mul_right (le_trans ?_ h3) hpos
  have h5 : (1 - 4 * δ) * (1 + 2 * δ) ≤ (1 - δ) ^ 2 := by nlinarith
  calc (1 - 4 * δ) * X * ((1 + 2 * δ) * a ^ 2 * X) =
        ((1 - 4 * δ) * (1 + 2 * δ)) * (a * X) ^ 2 := by ring
    _ ≤ (1 - δ) ^ 2 * (a * X) ^ 2 := by gcongr
    _ = _ := by ring

/-- The lower half of (2). -/
theorem divisor_lower (hb : 1 < b) (hf : DivisorLike b C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, (((Icc 2 X).filter fun n =>
      barrierHeight f n < A * divisorScale b (Real.log (Real.log X))).card : ℝ) ≤
        ε * ((X : ℝ) - 1) := by
  set δ := min (1 / 2) (ε / 8) with hδd
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδε : 8 * δ ≤ ε := by have := min_le_right (1 / 2) (ε / 8); linarith
  have hr := one_lt_tailExp hb
  obtain ⟨P₀, U, c₀, -, -, hc₀, hmom⟩ := success_moments hb hδ hδ1
  obtain ⟨ξ, hξ, hξc⟩ : ∃ ξ : ℝ, 0 < ξ ∧ c₀ * ξ ^ (1 - tailExp b) = 1 / δ := by
    refine ⟨(1 / (δ * c₀)) ^ (1 / (1 - tailExp b)), by positivity, ?_⟩
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    field_simp
  refine ⟨ξ / 2, by positivity, ?_⟩
  filter_upwards [hmom ξ hξ, eventually_ge_atTop 2] with X h hX2
  obtain ⟨hq, hN1, hNX, hN2, hbt, h1, -, h3⟩ := h
  rw [hξc] at hq
  set T := divisorScale b (Real.log (Real.log X))
  set P := HallTenenbaumMinimum.pool P₀ ((X : ℝ) ^ (1 / U))
  set N := ⌊ξ * T⌋₊
  set t := ⌈Real.log (2 * N) / Real.log b⌉₊
  set a := (N : ℝ) * (Real.exp (-∑ p ∈ P, 1 / (p : ℝ)) * (∑ p ∈ P, 1 / (p : ℝ)) ^ t / t.factorial)
  have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hq
  set G := (Ioc N X).filter fun n => (N : ℝ) ≤ barrierHeight f n with hG
  have hPr : ∀ p ∈ P, p.Prime := fun p hp =>
    (Nat.mem_primesLE.1 (filter_subset _ _ hp)).2
  have hm0 : 0 ≤ (1 - δ) * a * X := by
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have hcs := success_card_ge hm0 (G := G) (filter_subset _ _) (fun n hn h hh hs =>
    mem_filter.2 ⟨hn, barrierHeight_ge_of_success hf hb hPr hh (mem_Ioc.1 hn).1 hbt hs⟩) h1 h3
  have hGX := second_moment_ratio hδ hδ1 hq (by linarith) hcs
  have hsub : (Icc 2 X).filter (fun n => barrierHeight f n < ξ / 2 * T) ⊆ Icc 1 X \ G := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [Finset.mem_sdiff, mem_Icc]
    refine ⟨⟨by omega, hn.1.2⟩, fun hnG => ?_⟩
    have := (mem_filter.1 hnG).2
    linarith
  have hGs : G ⊆ Icc 1 X := fun n hn => by
    have := mem_Ioc.1 (mem_filter.1 hn).1
    rw [mem_Icc]; omega
  have hle := card_le_card hsub
  rw [card_sdiff_of_subset hGs, Nat.card_Icc, Nat.add_sub_cancel] at hle
  have hGle : G.card ≤ X := by simpa using card_le_card hGs
  have hle' : (((Icc 2 X).filter (fun n => barrierHeight f n < ξ / 2 * T)).card : ℝ) ≤
      X - G.card := by
    rw [← Nat.cast_sub hGle]; exact_mod_cast hle
  calc _ ≤ (X : ℝ) - G.card := hle'
    _ ≤ 4 * δ * X := by linarith
    _ ≤ 8 * δ * ((X : ℝ) - 1) := by nlinarith
    _ ≤ _ := by gcongr; linarith

end ErdosBarrierHeights
