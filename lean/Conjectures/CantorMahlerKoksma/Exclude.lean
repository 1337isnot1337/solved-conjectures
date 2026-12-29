import Conjectures.CantorMahlerKoksma.Finite
import Conjectures.CantorMahlerKoksma.NearRoot
import Mathlib.Analysis.PSeries

/-!
# Excluding unwanted polynomials by counting

Between two stages the digits are free, so a random point avoids small neighbourhoods of the roots of
all polynomials in a long range of heights, except with small probability.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology Polynomial MeasureTheory
open scoped ENNReal

noncomputable section

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)} (P : Scheme b A c U Λ s R G)
  (h : DigitCondition b A c)
include h

/-- The probability that the point lies in a small interval. -/
theorem mass_ball (j : ℕ) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    (mu A).real {ω | |P.point ω - y| ≤ r} ≤ 6 * (b : ℝ) ^ 2 * (b : ℝ) ^ (sdim b A * P.a j) *
      (r ^ sdim b A + (b : ℝ) ^ (-(sdim b A * P.t (j + 1)))) := by
  have := mu_prob h
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast h.two_le
  have hs := sdim_pos h
  have hs1 := sdim_le_one h
  set σ := sdim b A with hσ
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have ha1 : (1 : ℝ) ≤ (b : ℝ) ^ (σ * P.a j) := Real.one_le_rpow hb1.le (by positivity)
  have ht0 : 0 < P.t (j + 1) := P.tpos _
  -- the bound at order `n`
  have key : ∀ n : ℕ, n < P.t (j + 1) → 2 * r ≤ ((b : ℝ) ^ n)⁻¹ →
      (mu A).real {ω | |P.point ω - y| ≤ r} ≤ 3 * (b : ℝ) * ((b : ℝ) ^ (σ * P.a j) *
        (b : ℝ) ^ (-(σ * n))) := by
    intro n hn hrn
    have h1 := P.mass_interval h n (y - r)
    have h2 : (mu A).real {ω | |P.point ω - y| ≤ r} ≤
        3 * (b : ℝ) ^ (-(σ * (P.freeSet n).card)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (measure_mono ?_) h1)
      intro ω hω
      have := abs_le.1 (show |P.point ω - y| ≤ r from hω)
      exact ⟨by linarith, by linarith⟩
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h3 := P.card_ge_block j n 0 hn (by omega) (by omega)
    have h4 : (0 : ℝ) ≤ (P.freeSet 0).card := by positivity
    calc _ ≤ (b : ℝ) ^ (1 + (σ * P.a j + -(σ * n))) := mono (by nlinarith)
      _ = _ := by rw [Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_one]
  have hrs : 0 < r ^ σ := by positivity
  have hts : 0 < (b : ℝ) ^ (-(σ * P.t (j + 1))) := by positivity
  rcases le_or_gt (2 * r) 1 with hr1 | hr1
  · obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one (by linarith : 0 < 2 * r) hr1
      (y := (b : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hb1)
    rw [inv_pow] at n1 n2
    rcases lt_or_ge n (P.t (j + 1)) with hn | hn
    · refine (key n hn n2).trans ?_
      have h5 : (b : ℝ) ^ (-(σ * n)) ≤ 2 * b * r ^ σ := by
        have e : (b : ℝ) ^ (-(σ * n)) = ((b : ℝ) * ((b : ℝ) ^ (n + 1))⁻¹) ^ σ := by
          have e1 : (b : ℝ) * ((b : ℝ) ^ (n + 1))⁻¹ = (b : ℝ) ^ (-(n : ℝ)) := by
            rw [Real.rpow_neg hb0.le, Real.rpow_natCast, pow_succ]; field_simp
          rw [e1, ← Real.rpow_mul hb0.le]; congr 1; ring
        rw [e]
        calc _ ≤ ((2 * b) * r) ^ σ :=
              Real.rpow_le_rpow (by positivity) (by nlinarith) hs.le
          _ = (2 * b) ^ σ * r ^ σ := Real.mul_rpow (by positivity) hr.le
          _ ≤ (2 * b) ^ (1 : ℝ) * r ^ σ := by gcongr; linarith
          _ = _ := by rw [Real.rpow_one]
      calc _ ≤ 3 * (b : ℝ) * ((b : ℝ) ^ (σ * P.a j) * (2 * b * r ^ σ)) := by gcongr
        _ = 6 * (b : ℝ) ^ 2 * (b : ℝ) ^ (σ * P.a j) * r ^ σ := by ring
        _ ≤ _ := by gcongr; linarith
    · refine (key (P.t (j + 1) - 1) (by omega) (n2.trans ?_)).trans ?_
      · gcongr
        · exact hb1.le
        · omega
      have h5 : (b : ℝ) ^ (-(σ * ((P.t (j + 1) - 1 : ℕ) : ℝ))) ≤
          b * (b : ℝ) ^ (-(σ * P.t (j + 1))) := by
        rw [Nat.cast_sub ht0]
        calc _ ≤ (b : ℝ) ^ (1 + -(σ * P.t (j + 1))) := mono (by push_cast; linarith)
          _ = _ := by rw [Real.rpow_add hb0, Real.rpow_one]
      calc _ ≤ 3 * (b : ℝ) * ((b : ℝ) ^ (σ * P.a j) * (b * (b : ℝ) ^ (-(σ * P.t (j + 1))))) := by
            gcongr
        _ = 3 * (b : ℝ) ^ 2 * (b : ℝ) ^ (σ * P.a j) * (b : ℝ) ^ (-(σ * P.t (j + 1))) := by ring
        _ ≤ _ := by gcongr <;> linarith
  · refine measureReal_le_one.trans ?_
    have h6 : 1 / 2 ≤ r ^ σ := by
      rcases le_or_gt 1 r with h7 | h7
      · linarith [Real.one_le_rpow h7 hs.le]
      · have := Real.rpow_le_rpow_of_exponent_ge hr h7.le hs1
        rw [Real.rpow_one] at this; linarith
    have h7 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1.le
    calc (1 : ℝ) ≤ 6 * 1 * 1 * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr; linarith

/-- The points with an unexpectedly good approximation of degree `m` and height in `[H0, H1)`. -/
def Bad (_ : DigitCondition b A c) (m : ℕ) (V H0 H1 : ℝ) : Set (ℕ → A) :=
  {ω | ∃ F : ℤ[X], Irreducible F ∧ F.natDegree = m ∧ H0 ≤ height F ∧ (height F : ℝ) < H1 ∧
    ¬ Beaten V (P.point ω) F}

/-- **The counting bound.** -/
theorem bad_le (m : ℕ) (hm : m ≠ 0) : ∃ K : ℝ, 0 < K ∧ ∀ P : Scheme b A c U Λ s R G,
    ∀ (j : ℕ) (V H0 H1 : ℝ), 1 ≤ H0 → 0 ≤ H1 → m + 3 - sdim b A * (V - 2 * m) ≤ 0 →
    (mu A).real (P.Bad h m V H0 H1) ≤ K * (b : ℝ) ^ (sdim b A * P.a j) *
      (H0 ^ (m + 3 - sdim b A * (V - 2 * m)) +
        H1 ^ (m + 2) * (b : ℝ) ^ (-(sdim b A * P.t (j + 1)))) := by
  classical
  have := mu_prob h
  obtain ⟨C, hC, hnear⟩ := near_root m hm
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := sdim_pos h
  have hs1 := sdim_le_one h
  set σ := sdim b A with hσ
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  set S := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  set K1 : ℝ := 3 ^ (m + 1) * (m * (6 * (b : ℝ) ^ 2 * C)) with hK1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hK10 : 0 < K1 := by positivity
  refine ⟨K1 * (S + 1), by positivity, fun P j V H0 H1 hH0 hH1 he => ?_⟩
  set e := (m : ℝ) + 3 - σ * (V - 2 * m) with hedef
  set τ := (b : ℝ) ^ (-(σ * P.t (j + 1))) with hτ
  have hτ0 : 0 < τ := by positivity
  set N := (Ico 1 ⌈H1⌉₊).filter fun n : ℕ => H0 ≤ n with hN
  let near : ℕ → Set (ℕ → A) := fun n => {ω | ∃ F : ℤ[X], Irreducible F ∧ F.natDegree = m ∧
    height F = n ∧ ¬ Beaten V (P.point ω) F}
  have hcover : P.Bad h m V H0 H1 ⊆ ⋃ n ∈ N, near n := by
    rintro ω ⟨F, h1, h2, h3, h4, h5⟩
    simp only [Set.mem_iUnion, exists_prop]
    have h6 : 1 ≤ height F := by exact_mod_cast one_le_height h1.ne_zero
    exact ⟨height F, mem_filter.2 ⟨mem_Ico.2 ⟨h6, Nat.lt_ceil.2 h4⟩, h3⟩, F, h1, h2, rfl, h5⟩
  have hlayer : ∀ n ∈ N, (mu A).real (near n) ≤ K1 * (b : ℝ) ^ (σ * P.a j) *
      (H0 ^ e * (1 / (n : ℝ) ^ 2) + H1 ^ (m + 1) * τ) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.1 hn
    obtain ⟨hn3, hn4⟩ := mem_Ico.1 hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn0 : (0 : ℝ) < n := by linarith
    have hnH : (n : ℝ) ≤ H1 := (Nat.lt_ceil.1 hn4).le
    set r := C * (n : ℝ) ^ (-V + 2 * m) with hr
    have hr0 : 0 < r := by positivity
    set B := (box_finite m n).toFinset with hB
    have hsub : near n ⊆ ⋃ F ∈ B, ⋃ γ ∈ (F.map (Int.castRingHom ℂ)).roots.toFinset.filter
        (fun _ => F.natDegree = m), {ω | |P.point ω - γ.re| ≤ r} := by
      rintro ω ⟨F, h1, h2, h3, h4⟩
      obtain ⟨γ, g1, g2⟩ := hnear V _ F h1 h2 h4
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨F, (box_finite m n).mem_toFinset.2 ⟨h2.le, by exact_mod_cast h3.le⟩, γ, mem_filter.2
        ⟨Multiset.mem_toFinset.2 g1, h2⟩, ?_⟩
      rw [h3] at g2; exact g2
    have hone : ∀ y, (mu A).real {ω | |P.point ω - y| ≤ r} ≤ 6 * (b : ℝ) ^ 2 * C *
        (b : ℝ) ^ (σ * P.a j) * ((n : ℝ) ^ (σ * (-V + 2 * m)) + τ) := by
      intro y
      refine (P.mass_ball h j y hr0).trans ?_
      have h1 : r ^ σ ≤ C * (n : ℝ) ^ (σ * (-V + 2 * m)) := by
        rw [hr, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
          mul_comm (-V + 2 * (m : ℝ))]
        gcongr
        calc C ^ σ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hs1
          _ = C := Real.rpow_one _
      calc _ ≤ 6 * (b : ℝ) ^ 2 * (b : ℝ) ^ (σ * P.a j) *
            (C * (n : ℝ) ^ (σ * (-V + 2 * m)) + C * τ) := by
            gcongr; exact le_mul_of_one_le_left hτ0.le hC
        _ = _ := by ring
    set W := 6 * (b : ℝ) ^ 2 * C * (b : ℝ) ^ (σ * P.a j) * ((n : ℝ) ^ (σ * (-V + 2 * m)) + τ) with hW
    have hW0 : 0 ≤ W := by positivity
    have hBc : (B.card : ℝ) ≤ (3 * (n : ℝ)) ^ (m + 1) := by
      have h1 := box_ncard (n := m) (B := n)
      rw [Set.ncard_eq_toFinset_card _ (box_finite m n)] at h1
      calc (B.card : ℝ) ≤ (2 * n + 1) ^ (m + 1) := by exact_mod_cast h1
        _ ≤ _ := by gcongr; linarith
    calc (mu A).real (near n) ≤ ∑ F ∈ B, ∑ γ ∈ (F.map (Int.castRingHom ℂ)).roots.toFinset.filter
          (fun _ => F.natDegree = m), (mu A).real {ω | |P.point ω - γ.re| ≤ r} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
            (sum_le_sum fun F _ => measureReal_biUnion_finset_le _ _))
      _ ≤ ∑ F ∈ B, m * W := by
          refine sum_le_sum fun F _ => ?_
          refine (sum_le_card_nsmul _ _ W fun γ _ => hone _).trans ?_
          rw [nsmul_eq_mul]
          gcongr
          by_cases hd : F.natDegree = m
          · rw [← hd]
            exact (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
              ((card_roots' _).trans natDegree_map_le))
          · simp [hd]
      _ = B.card * (m * W) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (3 * (n : ℝ)) ^ (m + 1) * (m * W) := by gcongr
      _ = K1 * (b : ℝ) ^ (σ * P.a j) * ((n : ℝ) ^ (m + 1) * (n : ℝ) ^ (σ * (-V + 2 * m)) +
            (n : ℝ) ^ (m + 1) * τ) := by rw [hW, hK1, mul_pow]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by gcongr)) (by positivity)
          have e1 : (n : ℝ) ^ (m + 1) * (n : ℝ) ^ (σ * (-V + 2 * m)) =
              (n : ℝ) ^ e * (1 / (n : ℝ) ^ 2) := by
            have : 1 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by
              rw [Real.rpow_neg hn0.le, one_div]; norm_cast
            rw [this, ← Real.rpow_natCast, ← Real.rpow_add hn0, ← Real.rpow_add hn0, hedef]
            congr 1; push_cast; ring
          rw [e1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by linarith) hn2 he
  have hNc : (N.card : ℝ) ≤ H1 := by
    have h1 : N.card ≤ ⌈H1⌉₊ - 1 := (card_filter_le _ _).trans (by rw [Nat.card_Ico])
    rcases Nat.eq_zero_or_pos ⌈H1⌉₊ with h0 | h0
    · have : N.card = 0 := by omega
      rw [this]; simpa using hH1
    · have h2 : (N.card : ℝ) + 1 ≤ ⌈H1⌉₊ := by exact_mod_cast (by omega : N.card + 1 ≤ ⌈H1⌉₊)
      linarith [Nat.ceil_lt_add_one hH1]
  have hHe : 0 ≤ H0 ^ e := by positivity
  calc _ ≤ ∑ n ∈ N, (mu A).real (near n) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ n ∈ N, K1 * (b : ℝ) ^ (σ * P.a j) *
          (H0 ^ e * (1 / (n : ℝ) ^ 2) + H1 ^ (m + 1) * τ) := sum_le_sum hlayer
    _ = K1 * (b : ℝ) ^ (σ * P.a j) *
          (H0 ^ e * ∑ n ∈ N, 1 / (n : ℝ) ^ 2 + N.card * (H1 ^ (m + 1) * τ)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ K1 * (b : ℝ) ^ (σ * P.a j) * (H0 ^ e * S + H1 * (H1 ^ (m + 1) * τ)) := by
        gcongr
        exact hsum.sum_le_tsum _ fun n _ => by positivity
    _ ≤ K1 * (b : ℝ) ^ (σ * P.a j) * ((S + 1) * (H0 ^ e + H1 ^ (m + 2) * τ)) := by
        gcongr
        have h1 : 0 ≤ H1 ^ (m + 2) * τ := by positivity
        have h2 : H1 * (H1 ^ (m + 1) * τ) = H1 ^ (m + 2) * τ := by ring
        rw [h2]; nlinarith
    _ = _ := by ring

end Scheme

end

end CantorMahlerKoksma
