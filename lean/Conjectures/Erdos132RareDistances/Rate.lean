import Conjectures.Erdos132RareDistances.Surplus
import Conjectures.Erdos132RareDistances.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The power lower bound for the number of rare distances

The numerical choices in the argument and the final estimate for finite subsets of `ℂ`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The `k` largest elements of a finite set. -/
theorem exists_top (D : Finset ℝ) (k : ℕ) (hk : k ≤ D.card) :
    ∃ Λ ⊆ D, Λ.card = k ∧ ∀ d ∈ Λ, ∀ d' ∈ D, d' ∉ Λ → d' < d := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨Λ, h1, h2, h3⟩ := ih (by omega)
    have hne : (D \ Λ).Nonempty := by
      obtain ⟨d, hd, hd'⟩ := exists_mem_notMem_of_card_lt_card (show Λ.card < D.card by omega)
      exact ⟨d, mem_sdiff.2 ⟨hd, hd'⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_image _ id hne
    obtain ⟨hm1, hm2⟩ := mem_sdiff.1 hm
    refine ⟨insert m Λ, insert_subset hm1 h1, by rw [card_insert_of_notMem hm2, h2], fun d hd d' hd' hn => ?_⟩
    rw [mem_insert, not_or] at hn
    have h4 : d' < m := lt_of_le_of_ne (hmax d' (mem_sdiff.2 ⟨hd', hn.2⟩)) hn.1
    rcases mem_insert.1 hd with rfl | hd
    · exact h4
    · exact h4.trans (h3 d hd m hm1 hm2)

/-- The chain bound with explicit numbers. -/
theorem chainBd_of_circle (P : Finset ℂ) {y : ℝ} (hy : 1 ≤ y) (hn : (P.card : ℝ) = y ^ 672)
    (hD : (distances P).card + 1 ≤ P.card)
    (hM : ∀ e : ℂ, ∀ r : ℝ, 0 < r → ((P.filter fun p => dist p e = r).card : ℝ) ≤ y ^ 630) :
    ChainBd P ⌊10 ^ 5 * y ^ 670⌋₊ := by
  intro Q hQP hch s hs hsep hw
  choose! f hf using hw
  refine Nat.le_floor ?_
  have hy0 : 0 < y := by linarith
  rcases chain_bound P Q hQP hch hs hsep f hf hD hM with h | h
  · refine le_of_pow_le_pow_left₀ (show 17 ≠ 0 by norm_num) (by positivity) (h.trans ?_)
    rw [hn, mul_pow, ← pow_mul y 672 16, ← pow_mul y 670 17]
    have : y ^ (672 * 16) ≤ y ^ (670 * 17) := pow_le_pow_right₀ hy (by norm_num)
    refine mul_le_mul (by norm_num) this (by positivity) (by positivity)
  · refine le_of_pow_le_pow_left₀ (show 21 ≠ 0 by norm_num) (by positivity) (h.trans ?_)
    rw [hn, mul_pow, mul_assoc, ← pow_mul y 672 20, ← pow_mul y 670 21, ← pow_add]
    exact mul_le_mul (by norm_num) (le_of_eq (by norm_num)) (by positivity) (by positivity)

private theorem term_one {J X K x y : ℝ} (hJ : 0 ≤ J) (hX : 0 ≤ X) (hx : 1 ≤ x)
    (hJx : J ≤ x) (hK : K ^ 2 ≤ x) (hXy : X ≤ 10 ^ 5 * y ^ 670) (hxy : 30000 * x ^ 24 ≤ y) :
    J ^ 2 * X * (1 + K ^ 2) ≤ y ^ 672 := by
  have h3 : x ^ 3 ≤ x ^ 24 := pow_le_pow_right₀ hx (by norm_num)
  have h1 : 1 ≤ x ^ 24 := one_le_pow₀ hx
  have hy : 30000 ≤ y := by linarith
  calc J ^ 2 * X * (1 + K ^ 2) ≤ x ^ 2 * (10 ^ 5 * y ^ 670) * (2 * x) := by
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hJ hJx 2) hXy hX (by positivity)) (by linarith)
          (by positivity) (by positivity)
    _ = (2 * 10 ^ 5 * x ^ 3) * y ^ 670 := by ring
    _ ≤ y ^ 2 * y ^ 670 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = y ^ 672 := by rw [← pow_add]

private theorem term_two {J M x y : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (hx : 1 ≤ x)
    (hJx : J ≤ x) (hMy : M ≤ y ^ 630) (hxy : 30000 * x ^ 24 ≤ y) :
    J ^ 4 * (J * M + 1) ≤ y ^ 672 := by
  have h3 : x ^ 5 ≤ x ^ 24 := pow_le_pow_right₀ hx (by norm_num)
  have h4 : 1 ≤ x ^ 24 := one_le_pow₀ hx
  have hy : 1 ≤ y := by linarith
  have h2 : 1 ≤ x * y ^ 630 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hy)
  calc J ^ 4 * (J * M + 1) ≤ x ^ 4 * (2 * (x * y ^ 630)) := by
        refine mul_le_mul (pow_le_pow_left₀ hJ hJx 4) ?_ (by positivity) (by positivity)
        have := mul_le_mul hJx hMy hM (by linarith); linarith
    _ = (2 * x ^ 5) * y ^ 630 := by ring
    _ ≤ y * y ^ 630 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = y ^ 631 := by rw [← pow_succ']
    _ ≤ y ^ 672 := pow_le_pow_right₀ hy (by norm_num)

private theorem term_three {J T x y : ℝ} (hJ : 0 ≤ J) (hT : 0 ≤ T) (hx : 1 ≤ x)
    (hJx : J ≤ x) (hTy : T ≤ 28000 * (x ^ 2 * y ^ 671)) (hxy : 30000 * x ^ 24 ≤ y) :
    J ^ 22 * T ≤ y ^ 672 := by
  have hx0 : 0 < x := by linarith
  have h4 : 1 ≤ x ^ 24 := one_le_pow₀ hx
  have hy : 1 ≤ y := by linarith
  calc J ^ 22 * T ≤ x ^ 22 * (28000 * (x ^ 2 * y ^ 671)) :=
        mul_le_mul (pow_le_pow_left₀ hJ hJx 22) hTy hT (by positivity)
    _ = (28000 * x ^ 24) * y ^ 671 := by ring
    _ ≤ y * y ^ 671 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = y ^ 672 := by rw [← pow_succ']

private theorem T_large {J X T x y : ℝ} (hJ : 0 ≤ J) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hJx : J ≤ x) (hXy : X ≤ 10 ^ 5 * y ^ 670) (hT : 28000 * (x ^ 2 * y ^ 671) < T + 1) :
    7692 * X * J ^ 4 * y ^ 672 ≤ T ^ 2 := by
  have hz : 1 ≤ x ^ 2 * y ^ 671 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ hy)
  have h1 : 27900 * (x ^ 2 * y ^ 671) ≤ T := by linarith
  calc 7692 * X * J ^ 4 * y ^ 672 ≤ 7692 * (10 ^ 5 * y ^ 670) * x ^ 4 * y ^ 672 := by gcongr
    _ = 7692 * 10 ^ 5 * (x ^ 2 * y ^ 671) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (27900 * (x ^ 2 * y ^ 671)) ^ 2 := by
        rw [mul_pow (27900 : ℝ)]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h1 2

private theorem final_contra {c x J K n : ℝ} (hc : 1 ≤ c) (hn : 0 < n) (hJ : x < J + 1)
    (hKx : 100 * c * K ^ 2 ≤ x) (hxc : 100 * c ≤ x)
    (h : (J - K) * (2 * n) ≤ c * (1 + K ^ 2) * (4 * n)) : False := by
  have h1 : (J - K) * 2 ≤ c * (1 + K ^ 2) * 4 := by
    refine le_of_mul_le_mul_right ?_ hn
    linarith
  have h2 : K ≤ x / 10 := by nlinarith [sq_nonneg (K - 1)]
  nlinarith

/-- The main estimate with independent scales. -/
theorem exists_rate_aux : ∃ c : ℝ, 1 ≤ c ∧ ∀ (P : Finset ℂ) (x y : ℝ), (P.card : ℝ) = y ^ 672 → c ≤ x →
    30000 * x ^ 24 ≤ y → x < c * ((rare P).card : ℝ) ^ 2 := by
  obtain ⟨c, hc1, hsur⟩ := exists_surplus
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  refine ⟨100 * c, by linarith, fun P x y hn hcx hxy => ?_⟩
  by_contra hK
  push Not at hK
  set K := (rare P).card with hKdef
  have hx : 100 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx24 : x ≤ x ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have hy : 30000 * x ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hK2 : (K : ℝ) ^ 2 ≤ x := by nlinarith [sq_nonneg (K : ℝ)]
  have hKx : (K : ℝ) ≤ x := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h]; push_cast; linarith
    · have : (1 : ℝ) ≤ K := by exact_mod_cast h
      nlinarith
  have yp : ∀ i : ℕ, 1 ≤ i → y ≤ y ^ i := fun i hi => le_self_pow₀ hy1 (by omega)
  have hny : y ^ 2 ≤ (P.card : ℝ) := by rw [hn]; exact pow_le_pow_right₀ hy1 (by norm_num)
  have hny' : 30000 * x ^ 2 + 30000 * y ≤ 2 * (P.card : ℝ) := by nlinarith
  have hcirc : ∀ e : ℂ, ∀ r : ℝ, 0 < r → ((P.filter fun p => dist p e = r).card : ℝ) ≤ y ^ 630 := by
    intro e r hr
    have h1 : 40000 ≤ y ^ 14 := by
      have := yp 14 (by norm_num); linarith
    have := circle_bound P h1 (by rw [hn, ← pow_mul]) (by
      rw [← pow_mul]; exact hKx.trans ((by linarith : x ≤ y).trans (yp _ (by norm_num)))) e hr
    rw [← pow_mul] at this
    exact this
  -- the numbers
  set J := ⌊x⌋₊ with hJ
  set M := ⌊y ^ 630⌋₊ with hM
  set X := ⌊10 ^ 5 * y ^ 670⌋₊ with hX
  set T := ⌊28000 * (x ^ 2 * y ^ 671)⌋₊ with hT
  have hJx : (J : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hJx' : x < J + 1 := Nat.lt_floor_add_one x
  have hMy : (M : ℝ) ≤ y ^ 630 := Nat.floor_le (by positivity)
  have hXy : (X : ℝ) ≤ 10 ^ 5 * y ^ 670 := Nat.floor_le (by positivity)
  have hTy : (T : ℝ) ≤ 28000 * (x ^ 2 * y ^ 671) := Nat.floor_le (by positivity)
  have hKJ : K < J := by
    have : (K : ℝ) < J := by nlinarith [sq_nonneg ((K : ℝ) - 1)]
    exact_mod_cast this
  have hP6 : 6 ≤ P.card := by
    have : (6 : ℝ) ≤ P.card := by nlinarith
    exact_mod_cast this
  have hdist := two_mul_card_distances_le P
  have hD1 : (distances P).card + 1 ≤ P.card := by
    have : 2 * (K : ℝ) + 2 ≤ P.card := by nlinarith
    have : 2 * K + 2 ≤ P.card := by exact_mod_cast this
    omega
  have hJD : J ≤ (distances P).card := by
    by_contra hlt
    have h1 := card_le_of_distances P (distances P) fun a ha b hb h => dist_mem_distances ha hb h
    have h2 : ((distances P).card : ℝ) ≤ J := by exact_mod_cast (not_le.1 hlt).le
    have h3 : (P.card : ℝ) ≤ 2 + 2 * ((distances P).card : ℝ) ^ 2 := by exact_mod_cast h1
    have h4 : ((distances P).card : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (h2.trans hJx) 2
    nlinarith
  obtain ⟨Λ, hΛD, hΛc, htop⟩ := exists_top (distances P) J hJD
  have hJ0 : 0 < J := by omega
  have hΛne : Λ.Nonempty := card_pos.1 (by omega)
  obtain ⟨r, hrΛ, hrmin⟩ := exists_min_image Λ id hΛne
  obtain ⟨D, hDΛ, hDmax⟩ := exists_max_image Λ id hΛne
  have hr0 : 0 < r := distances_pos (hΛD hrΛ)
  have hmem : ∀ d ∈ distances P, r ≤ d → d ∈ Λ := by
    intro d hd hrd
    by_contra h; exact absurd hrd (not_le.2 (htop r hrΛ d hd h))
  have hmem' : ∀ a ∈ P, ∀ b ∈ P, r ≤ dist a b → dist a b ∈ Λ := fun a ha b hb h =>
    hmem _ (dist_mem_distances ha hb (dist_pos.1 (hr0.trans_le h))) h
  have hcircN : ∀ e a, 0 < a → (P.filter fun p => dist p e = a).card ≤ M := fun e a ha => Nat.le_floor (hcirc e a ha)
  have hhalf : D < 2 * r := by
    by_contra hge
    push Not at hge
    obtain ⟨a, ha, b, hb, hab, hd⟩ := mem_distances.1 (hΛD hDΛ)
    have hcov : P ⊆ Λ.biUnion fun d => (P.filter fun p => dist p a = d) ∪ P.filter fun p => dist p b = d := by
      intro p hp
      have h1 := dist_triangle_left a b p
      rcases le_or_gt r (dist p a) with h | h
      · exact mem_biUnion.2 ⟨_, hmem' p hp a ha h, mem_union_left _ (mem_filter.2 ⟨hp, rfl⟩)⟩
      · exact mem_biUnion.2 ⟨_, hmem' p hp b hb (by linarith), mem_union_right _ (mem_filter.2 ⟨hp, rfl⟩)⟩
    have h1 : P.card ≤ Λ.card * (2 * M) := (card_le_card hcov).trans (card_biUnion_le_card_mul _ _ _ fun d hd => by
      have h0 := hr0.trans_le (hrmin d hd)
      refine (card_union_le _ _).trans ((Nat.add_le_add (hcircN a d h0) (hcircN b d h0)).trans (by omega)))
    rw [hΛc] at h1
    have h2 : (P.card : ℝ) ≤ J * (2 * M) := by exact_mod_cast h1
    have h3 : (J : ℝ) * (2 * M) ≤ x * (2 * y ^ 630) := by gcongr
    have h4 : x * (2 * y ^ 630) < y * y ^ 630 := by
      have : 0 < y ^ 630 := by positivity
      nlinarith
    have h5 : y * y ^ 630 ≤ y ^ 672 := by rw [← pow_succ']; exact pow_le_pow_right₀ hy1 (by norm_num)
    linarith
  have hL : Long P Λ r D M := ⟨hr0, fun d hd => ⟨hrmin d hd, hDmax d hd⟩, hmem', hhalf, hcircN⟩
  have hTN : 7692 * X * Λ.card ^ 4 * P.card ≤ T ^ 2 := by
    have := T_large (Nat.cast_nonneg J) hx1 hy1 hJx hXy (Nat.lt_floor_add_one _)
    rw [hΛc, ← hn] at *
    exact_mod_cast this
  have hfin := hsur P Λ r D M X T hL hmem hΛD (by rw [hΛc]; exact hKJ) hP6 (chainBd_of_circle P hy1 hn hD1 hcirc) hTN
  rw [hΛc, ← hKdef] at hfin
  have hfin' : ((J : ℝ) - K) * (2 * P.card) ≤ c * (1 + (K : ℝ) ^ 2) *
      ((J : ℝ) ^ 2 * X * (1 + (K : ℝ) ^ 2) + P.card + (J : ℝ) ^ 4 * (J * M + 1) + (J : ℝ) ^ 22 * T) := by
    rw [← Nat.cast_sub hKJ.le]; exact_mod_cast hfin
  have t1 := term_one (Nat.cast_nonneg J) (Nat.cast_nonneg X) hx1 hJx hK2 hXy hxy
  have t2 := term_two (Nat.cast_nonneg J) (Nat.cast_nonneg M) hx1 hJx hMy hxy
  have t3 := term_three (Nat.cast_nonneg J) (Nat.cast_nonneg T) hx1 hJx hTy hxy
  rw [← hn] at t1 t2 t3
  refine final_contra hc1' (by linarith [sq_nonneg x]) hJx' hK hcx (hfin'.trans ?_)
  refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The power lower bound in the complex plane. -/
theorem exists_rate_complex : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
    c * (P.card : ℝ) ^ (1 / 32768 : ℝ) ≤ (rare P).card := by
  obtain ⟨c, hc, h⟩ := exists_rate_aux
  have h1 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 16384 by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 43008 by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((h1.eventually_ge_atTop c).and (h2.eventually_ge_atTop 30000)).and (Filter.eventually_ge_atTop 1))
  refine ⟨1 / c, by positivity, N, fun P hP => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := hN P.card hP
  simp only [Function.comp_apply] at g1 g2
  have hn : (0 : ℝ) < P.card := by exact_mod_cast g3
  have h3 := h P ((P.card : ℝ) ^ (1 / 16384 : ℝ)) ((P.card : ℝ) ^ (1 / 672 : ℝ))
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num) g1 (by
      have e : (P.card : ℝ) ^ (1 / 672 : ℝ) = (P.card : ℝ) ^ (1 / 43008 : ℝ) * ((P.card : ℝ) ^ (1 / 16384 : ℝ)) ^ 24 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]; norm_num
      rw [e]; exact mul_le_mul_of_nonneg_right g2 (by positivity))
  have e2 : (P.card : ℝ) ^ (1 / 16384 : ℝ) = ((P.card : ℝ) ^ (1 / 32768 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  rw [e2] at h3
  have hc0 : 0 < c := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc0]
  have h4 : ((P.card : ℝ) ^ (1 / 32768 : ℝ)) ^ 2 ≤ ((rare P).card * c) ^ 2 := by
    refine h3.le.trans ?_
    rw [mul_pow]; nlinarith [sq_nonneg ((rare P).card : ℝ)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h4

end

end Erdos132RareDistances
