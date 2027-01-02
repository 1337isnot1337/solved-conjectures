import Conjectures.Erdos295UnitFractionLength.Bound9
import Conjectures.Erdos295UnitFractionLength.Height

/-!
# Display (10): `H(s(B) - s(B')) ≤ C₀ (F(d) + H*)`

* `core_symmDiff_subset`: the symmetric difference of two cores lies in the lower difference
  `[N, N')`, the upper difference between `M` and `M'`, and the edits `B △ J`, `B' △ J'`.
* `logDen_le_lcm_lcm_prod`: the height of `s(B) - s(B')` is at most the logarithms of the lcms of
  the two intervals plus the logarithm of the product of the edits.
* `core_edits_card`: `|B \ J|, |J \ B| ≤ t`.
* `bound10`: **display (10)** with `C₀ = 200 (A + 1)`.
-/

namespace Erdos295UnitFractionLength

open Finset Real Filter Asymptotics

/-- The symmetric difference of the cores lies in the two interval differences and the edits. -/
lemma core_symmDiff_subset {N N' M M' : ℕ} (hNN : N ≤ N') (B B' : Finset ℕ) :
    B \ B' ∪ B' \ B ⊆ Ico N N' ∪ Ioc (min M M') (max M M') ∪
      ((B \ Icc N M ∪ Icc N M \ B) ∪ (B' \ Icc N' M' ∪ Icc N' M' \ B')) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨hxB, hxB'⟩ := Finset.mem_sdiff.1 h
    by_cases hJ : x ∈ Icc N M
    · by_cases hJ' : x ∈ Icc N' M'
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (Finset.mem_sdiff.2 ⟨hJ', hxB'⟩)))
      · apply mem_union_left
        rw [Finset.mem_Icc] at hJ hJ'
        by_cases hx' : x < N'
        · exact mem_union_left _ (Finset.mem_Ico.2 ⟨hJ.1, hx'⟩)
        · exact mem_union_right _ (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (Finset.mem_sdiff.2 ⟨hxB, hJ⟩)))
  · obtain ⟨hxB', hxB⟩ := Finset.mem_sdiff.1 h
    by_cases hJ' : x ∈ Icc N' M'
    · by_cases hJ : x ∈ Icc N M
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (Finset.mem_sdiff.2 ⟨hJ, hxB⟩)))
      · apply mem_union_left
        rw [Finset.mem_Icc] at hJ hJ'
        exact mem_union_right _ (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (Finset.mem_sdiff.2 ⟨hxB', hJ'⟩)))

lemma lcm_pos_of_pos {S : Finset ℕ} (hS : ∀ b ∈ S, 0 < b) : 0 < S.lcm id := by
  rcases Nat.eq_zero_or_pos (S.lcm id) with h | h
  · obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff).1 h
    exact absurd hx0 (hS x hx).ne'
  · exact h

/-- The height of a difference of reciprocal sums, bounded through a covering of the symmetric
difference by two sets (counted by their lcm) and a third (counted by its product). -/
theorem logDen_le_lcm_lcm_prod {B B' S1 S2 E : Finset ℕ} (hB : ∀ b ∈ B, 0 < b)
    (hB' : ∀ b ∈ B', 0 < b) (h1 : ∀ b ∈ S1, 0 < b) (h2 : ∀ b ∈ S2, 0 < b) (hE : ∀ b ∈ E, 0 < b)
    (hsub : B \ B' ∪ B' \ B ⊆ S1 ∪ S2 ∪ E) :
    logDen (recip B - recip B') ≤
      Real.log ((S1.lcm id : ℕ) : ℝ) + Real.log ((S2.lcm id : ℕ) : ℝ) +
        ∑ b ∈ E, Real.log b := by
  have hd1 := den_sub_dvd_lcm hB hB'
  have hd2 : (B \ B' ∪ B' \ B).lcm id ∣ (S1 ∪ S2 ∪ E).lcm id := Finset.lcm_mono hsub
  have hd3 : (S1 ∪ S2 ∪ E).lcm id ∣ S1.lcm id * S2.lcm id * ∏ b ∈ E, b := by
    rw [Finset.lcm_union, Finset.lcm_union]
    refine lcm_dvd (lcm_dvd ?_ ?_) ?_
    · exact (dvd_mul_right (S1.lcm id) (S2.lcm id)).trans (dvd_mul_right _ _)
    · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact (Finset.lcm_dvd_prod E id).trans (dvd_mul_left _ _)
  have hp1 := lcm_pos_of_pos h1
  have hp2 := lcm_pos_of_pos h2
  have hp3 : 0 < ∏ b ∈ E, b := Finset.prod_pos hE
  have h := log_le_log_of_dvd (Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3) (hd1.trans (hd2.trans hd3))
  unfold logDen
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Nat.cast_prod,
    Real.log_prod (fun b hb => by have := hE b hb; positivity)] at h
  exact h

/-- The edits of a core: `|B \ J| ≤ t` and `|J \ B| ≤ t`, with `t = |J \ D|`. -/
lemma core_edits_card {N M : ℕ} (hN : 3 ≤ N) {D : Finset ℕ} (hk1 : 1 ≤ D.card)
    (hM : M = N + D.card - 1) (hM3 : M ≤ 3 * N) :
    (core N D \ Icc N M).card ≤ (Icc N M \ D).card ∧
      (Icc N M \ core N D).card ≤ (Icc N M \ D).card := by
  have hcard : D.card = (Icc N M).card := by rw [Nat.card_Icc]; omega
  constructor
  · have hc1 := card_sdiff_add_card_inter (Icc N M) D
    have hc2 := card_sdiff_add_card_inter D (Icc N M)
    rw [inter_comm] at hc2
    have : (D \ Icc N M).card = (Icc N M \ D).card := by omega
    rw [← this]
    apply card_le_card
    intro x hx
    simp only [core, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  · apply card_le_card
    intro x hx
    simp only [core, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hx ⊢
    refine ⟨hx.1, fun hxD => ?_⟩
    have := hx.2 hxD
    have h3N : 3 * N ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right N hN
    omega

/-- The numerical part of display (10): the interval terms and the edit term are
`O(F(d) + √X (log X)^{3/2})`. -/
lemma bound10_numeric {A X : ℝ} {d c t t' : ℕ} (hA : 0 < A) (hX20 : (20 : ℝ) ≤ X)
    (hlogX : 2 ≤ Real.log X) (hdX : (d : ℝ) ≤ X) (hAlog : A * Real.log X ≤ X / 4)
    (ht2 : (t : ℝ) ^ 2 ≤ 144 * X * (A * Real.log X + 1))
    (ht2' : (t' : ℝ) ^ 2 ≤ 144 * X * (A * Real.log X + 1)) (hc : c ≤ 2 * t + 2 * t') {H : ℝ}
    (hH : H ≤ 2 * ((3 * (d : ℝ) + (A * Real.log X + 2)) *
        Real.log (6 * Real.exp 1 * X / (3 * (d : ℝ) + (A * Real.log X + 2))) +
        (Real.log 4 + 5) * (3 * (d : ℝ) + (A * Real.log X + 2))) + c * (3 * Real.log X)) :
    H ≤ 200 * (A + 1) * (F X d + Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog0 : 0 ≤ A * Real.log X := by positivity
  have hlogleX : Real.log X ≤ X := by
    have := Real.log_le_sub_one_of_pos hX0; linarith
  have he1 := Real.exp_one_gt_d9
  set L := A * Real.log X + 2 with hL
  set v := 3 * (d : ℝ) + L with hv
  set K := 6 * Real.exp 1 * X with hK
  have hvpos : 0 < v := by positivity
  have hvK : v ≤ K := by
    have : 6 * X ≤ K := by
      rw [hK, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX0.le (by linarith)) (by norm_num)
    linarith
  -- the numerical conclusion
  set R := Real.sqrt X * Real.log X ^ (3 / 2 : ℝ) with hRdef
  have hR2 : R ^ 2 = X * Real.log X ^ 3 := by
    rw [hRdef, mul_pow, Real.sq_sqrt hX0.le, ← Real.rpow_natCast (Real.log X ^ (3 / 2 : ℝ)),
      ← Real.rpow_mul (by linarith)]
    norm_num
  have hRpos : 0 ≤ R := by positivity
  have hlogsqR : Real.log X ^ 2 ≤ R := by
    have h1 : (Real.log X ^ 2) ^ 2 ≤ R ^ 2 := by
      rw [hR2]
      have : Real.log X ^ 4 = Real.log X * Real.log X ^ 3 := by ring
      rw [← pow_mul, this]
      exact mul_le_mul_of_nonneg_right hlogleX (by positivity)
    exact (pow_le_pow_iff_left₀ (by positivity) hRpos two_ne_zero).1 h1
  have hEterm : (c : ℝ) * (3 * Real.log X) ≤ 144 * (A + 1) * R := by
    have hc : (c : ℝ) ≤ 2 * t + 2 * t' := by exact_mod_cast hc
    have hA1 : A * Real.log X + 1 ≤ (A + 1) * Real.log X := by
      linarith [show (A + 1) * Real.log X = A * Real.log X + Real.log X by ring]
    have hsq : ((c : ℝ) * (3 * Real.log X)) ^ 2 ≤ (144 * (A + 1) * R) ^ 2 := by
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have hE2 : (c : ℝ) ^ 2 ≤ 8 * ((t : ℝ) ^ 2 + (t' : ℝ) ^ 2) := by
        have : (0 : ℝ) ≤ 2 * t + 2 * t' := by positivity
        nlinarith [sq_nonneg ((t : ℝ) - t')]
      have hT : (t : ℝ) ^ 2 + (t' : ℝ) ^ 2 ≤ 288 * X * ((A + 1) * Real.log X) := by
        have := mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ 144 * X)
        linarith
      have e1 : ((c : ℝ) * (3 * Real.log X)) ^ 2 = (c : ℝ) ^ 2 * (9 * Real.log X ^ 2) := by
        ring
      have e2 : (144 * (A + 1) * R) ^ 2 = 20736 * (A + 1) ^ 2 * (X * Real.log X ^ 3) := by
        rw [← hR2]; ring
      rw [e1, e2]
      have h3 : (c : ℝ) ^ 2 * (9 * Real.log X ^ 2) ≤
          (8 * (288 * X * ((A + 1) * Real.log X))) * (9 * Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e3 : (8 * (288 * X * ((A + 1) * Real.log X))) * (9 * Real.log X ^ 2) =
          20736 * (A + 1) * (X * Real.log X ^ 3) := by ring
      have h4 : 20736 * (A + 1) * (X * Real.log X ^ 3) ≤
          20736 * (A + 1) ^ 2 * (X * Real.log X ^ 3) := by
        have : (A + 1) ≤ (A + 1) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  -- the interval terms
  have hlogK : Real.log K ≤ 4 * Real.log X := by
    rw [hK, Real.log_mul (by positivity) hX0.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_exp]
    have : Real.log 6 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos 1, show Real.exp 2 = Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add]; norm_num]
    linarith
  have hKv : 1 ≤ K / v := by rw [le_div_iff₀ hvpos]; linarith
  have hlogKv0 : 0 ≤ Real.log (K / v) := Real.log_nonneg hKv
  have hFnn : 0 ≤ F X d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [F, h]
    · have hdR : (0 : ℝ) < d := by exact_mod_cast h
      unfold F
      apply mul_nonneg hdR.le (Real.log_nonneg _)
      rw [le_div_iff₀ hdR, one_mul]
      have : X ≤ Real.exp 1 * X := le_mul_of_one_le_left hX0.le (by linarith)
      linarith
  have hdF : (d : ℝ) ≤ F X d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [F, h]
    · have hdR : (0 : ℝ) < d := by exact_mod_cast h
      unfold F
      have : 1 ≤ Real.log (Real.exp 1 * X / d) := by
        rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hdR]
        exact mul_le_mul_of_nonneg_left hdX (Real.exp_pos 1).le
      exact le_mul_of_one_le_right hdR.le this
  have h3d : 3 * (d : ℝ) * Real.log (K / v) ≤ 6 * F X d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · have h0 : (d : ℝ) = 0 := by exact_mod_cast h
      rw [h0] at hFnn ⊢; rw [mul_zero, zero_mul]; linarith
    · have hdR : (0 : ℝ) < d := by exact_mod_cast h
      have hL0 : (0 : ℝ) ≤ L := by positivity
      have h1 : Real.log (K / v) ≤ Real.log (K / (3 * d)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (by linarith))
      have e : K / (3 * d) = 2 * (Real.exp 1 * X / d) := by rw [hK]; field_simp; ring
      have h2 : Real.log (K / (3 * d)) ≤ 2 * Real.log (Real.exp 1 * X / d) := by
        rw [e, Real.log_mul (by norm_num) (by positivity)]
        have : 1 ≤ Real.log (Real.exp 1 * X / d) := by
          rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hdR]
          exact mul_le_mul_of_nonneg_left hdX (Real.exp_pos 1).le
        have : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; linarith
        linarith
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 3 * d)
      unfold F
      linarith
  have hLlog : L * Real.log (K / v) ≤ L * (4 * Real.log X) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (Real.log_le_log (by positivity) ?_) hlogK
    rw [div_le_iff₀ hvpos]
    have : (1 : ℝ) ≤ v := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    exact le_mul_of_one_le_right (by positivity) this
  have hLle : L ≤ (A + 1) * Real.log X := by
    linarith [show (A + 1) * Real.log X = A * Real.log X + Real.log X by ring]
  have hl4 : Real.log 4 + 5 ≤ 7 := by
    have : Real.log 4 < 2 := by
      have := Real.log_two_lt_d9
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  have hT : v * Real.log (K / v) + (Real.log 4 + 5) * v ≤
      27 * F X d + 8 * (A + 1) * R := by
    have e : v * Real.log (K / v) = 3 * (d : ℝ) * Real.log (K / v) + L * Real.log (K / v) := by
      rw [hv]; ring
    have h7 : (Real.log 4 + 5) * v ≤ 7 * v := mul_le_mul_of_nonneg_right hl4 hvpos.le
    have h8 : 7 * L ≤ L * (4 * Real.log X) := by
      rw [mul_comm 7 L]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : L * (4 * Real.log X) ≤ (A + 1) * Real.log X * (4 * Real.log X) :=
      mul_le_mul_of_nonneg_right hLle (by positivity)
    have h10 : (A + 1) * Real.log X * (4 * Real.log X) = 4 * (A + 1) * Real.log X ^ 2 := by ring
    have h11 : 4 * (A + 1) * Real.log X ^ 2 ≤ 4 * (A + 1) * R :=
      mul_le_mul_of_nonneg_left hlogsqR (by positivity)
    rw [e]
    linarith
  have h54 := mul_le_mul_of_nonneg_right (show (54 : ℝ) ≤ 200 * (A + 1) by linarith) hFnn
  have h160 := mul_le_mul_of_nonneg_right (show (160 : ℝ) * (A + 1) ≤ 200 * (A + 1) by linarith)
    hRpos
  have e : 200 * (A + 1) * (F X d + R) = 200 * (A + 1) * F X d + 200 * (A + 1) * R := by ring
  linarith

/-- The edits of the two cores are positive and have logarithm at most `3 log X`. -/
lemma edits_log_sum {N d M M' : ℕ} {X : ℝ} (hN : 20 ≤ N) (hX20 : (20 : ℝ) ≤ X)
    (hN2X : ((N + d : ℕ) : ℝ) < 2 * X) {D D' : Finset ℕ} (hR : IsRep N D)
    (hR' : IsRep (N + d) D') (hM3 : M ≤ 3 * N) (hM3' : M' ≤ 3 * (N + d)) :
    let E := (core N D \ Icc N M ∪ Icc N M \ core N D) ∪
      (core (N + d) D' \ Icc (N + d) M' ∪ Icc (N + d) M' \ core (N + d) D')
    (∀ b ∈ E, 0 < b) ∧ ∑ b ∈ E, Real.log b ≤ E.card * (3 * Real.log X) := by
  intro E
  have hX0 : (0 : ℝ) < X := by linarith
  have hN'sq : ((N + d : ℕ) : ℝ) ^ 2 < 4 * X ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((N + d : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hEmem : ∀ b ∈ E, 0 < b ∧ (b : ℝ) ≤ ((N + d : ℕ) : ℝ) ^ 2 := by
    intro b hb
    have hsq : N ^ 2 ≤ (N + d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3N : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ n ^ 2 := fun n hn => by
      rw [sq]; exact Nat.mul_le_mul_right n hn
    have h1 := h3N N (by omega)
    have h2 := h3N (N + d) (by omega)
    have hle : b ≤ (N + d) ^ 2 ∧ 0 < b := by
      simp only [E, core, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_Icc] at hb
      rcases hb with ((hb | hb) | (hb | hb))
      · have := hR.1 b hb.1.1; omega
      · omega
      · have := hR'.1 b hb.1.1; omega
      · omega
    exact ⟨hle.2, by exact_mod_cast hle.1⟩
  have hlog4X : Real.log (4 * X ^ 2) ≤ 3 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    push_cast; linarith
  refine ⟨fun b hb => (hEmem b hb).1, ?_⟩
  have : ∀ b ∈ E, Real.log b ≤ 3 * Real.log X := by
    intro b hb
    obtain ⟨hb0, hbsq⟩ := hEmem b hb
    have hb1 : (0 : ℝ) < b := by exact_mod_cast hb0
    exact (Real.log_le_log hb1 (by linarith)).trans hlog4X
  have := sum_le_sum this
  simpa using this

/-- The upper difference between `M = N + k - 1` and `M' = N + d + k' - 1` has length at most
`3d + A log X + 2`. -/
lemma upper_gap {N d k k' : ℕ} {A X : ℝ} (hk1 : 1 ≤ k) (hk1' : 1 ≤ k')
    (hk : (k : ℝ) ≤ (Real.exp 1 - 1) * N + A * Real.log X)
    (hk' : (k' : ℝ) ≤ (Real.exp 1 - 1) * (N + d) + A * Real.log X)
    (hkl : (Real.exp 1 - 1) * ((N : ℝ) - 1 / 2) ≤ k)
    (hkl' : (Real.exp 1 - 1) * ((N : ℝ) + d - 1 / 2) ≤ k') :
    ((max (N + k - 1) (N + d + k' - 1) - min (N + k - 1) (N + d + k' - 1) : ℕ) : ℝ) ≤
      3 * d + (A * Real.log X + 2) := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hed : Real.exp 1 * d ≤ 3 * d := mul_le_mul_of_nonneg_right (by linarith) hd0
  have hed2 : 2 * (d : ℝ) ≤ Real.exp 1 * d := mul_le_mul_of_nonneg_right (by linarith) hd0
  have hMR : ((N + k - 1 : ℕ) : ℝ) = N + k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hM'R : ((N + d + k' - 1 : ℕ) : ℝ) = N + d + k' - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rcases le_total (N + k - 1) (N + d + k' - 1) with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, hMR, hM'R]
    linarith
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, hMR, hM'R]
    linarith

/-- The height bound at one pair of starts, before the numerical estimate. -/
lemma bound10_height {A X : ℝ} (hA : 0 < A) (hX20 : (20 : ℝ) ≤ X) (hlogX : 2 ≤ Real.log X)
    (hAlog : A * Real.log X ≤ X / 4) {N d : ℕ} (hXN : X ≤ N)
    (hN2X : ((N + d : ℕ) : ℝ) < 2 * X) {D D' : Finset ℕ} (hSR : ShortRep A X N D)
    (hSR' : ShortRep A X (N + d) D') :
    ∃ c t t' : ℕ, c ≤ 2 * t + 2 * t' ∧ (t : ℝ) ^ 2 ≤ 144 * X * (A * Real.log X + 1) ∧
      (t' : ℝ) ^ 2 ≤ 144 * X * (A * Real.log X + 1) ∧
      logDen (recip (core N D) - recip (core (N + d) D')) ≤
        2 * ((3 * (d : ℝ) + (A * Real.log X + 2)) *
          Real.log (6 * Real.exp 1 * X / (3 * (d : ℝ) + (A * Real.log X + 2))) +
          (Real.log 4 + 5) * (3 * (d : ℝ) + (A * Real.log X + 2))) + c * (3 * Real.log X) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hNd : ((N + d : ℕ) : ℝ) = N + d := by push_cast; ring
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hN2X' : (N : ℝ) < 2 * X := by linarith
  have hXN' : X ≤ ((N + d : ℕ) : ℝ) := by rw [hNd]; linarith
  have hNR : (20 : ℝ) ≤ N := by linarith
  have hNR' : (20 : ℝ) ≤ ((N + d : ℕ) : ℝ) := by linarith
  have hN20 : 20 ≤ N := by exact_mod_cast hNR
  obtain ⟨hR, hk⟩ := hSR
  obtain ⟨hR', hk'⟩ := hSR'
  obtain ⟨hk1, -, hM3, ht2⟩ := omissions_bound hA hNR hXN hN2X' hAlog hlogX hR hk rfl
  obtain ⟨hk1', -, hM3', ht2'⟩ := omissions_bound hA hNR' hXN' hN2X hAlog hlogX hR' hk' rfl
  have hkl : (Real.exp 1 - 1) * ((N : ℝ) - 1 / 2) ≤ D.card :=
    le_trans (h_lower (by omega)) (by exact_mod_cast h_le_card (by omega) hR)
  have hkl' : (Real.exp 1 - 1) * (((N + d : ℕ) : ℝ) - 1 / 2) ≤ D'.card :=
    le_trans (h_lower (by omega)) (by exact_mod_cast h_le_card (by omega) hR')
  have hM3n : N + D.card - 1 ≤ 3 * N := by exact_mod_cast hM3
  have hM3n' : N + d + D'.card - 1 ≤ 3 * (N + d) := by
    have : ((N + d + D'.card - 1 : ℕ) : ℝ) ≤ 3 * ((N + d : ℕ) : ℝ) := hM3'
    exact_mod_cast this
  rw [hNd] at hk' hkl'
  have hupper := upper_gap hk1 hk1' hk hk' hkl hkl'
  set M := N + D.card - 1 with hMdef
  set M' := N + d + D'.card - 1 with hM'def
  obtain ⟨hE1, hE2⟩ := core_edits_card (by omega) hk1 hMdef hM3n
  obtain ⟨hE3, hE4⟩ := core_edits_card (N := N + d) (by omega) hk1' hM'def hM3n'
  obtain ⟨hEpos, hEsum⟩ := edits_log_sum (X := X) hN20 hX20 hN2X hR hR' hM3n hM3n'
  set B := core N D with hB
  set B' := core (N + d) D' with hB'
  set t := (Icc N M \ D).card with ht
  set t' := (Icc (N + d) M' \ D').card with ht'
  set E := (B \ Icc N M ∪ Icc N M \ B) ∪ (B' \ Icc (N + d) M' ∪ Icc (N + d) M' \ B') with hE
  refine ⟨E.card, t, t', ?_, ht2, ht2', ?_⟩
  · refine (card_union_le _ _).trans ?_
    have := card_union_le (B \ Icc N M) (Icc N M \ B)
    have := card_union_le (B' \ Icc (N + d) M') (Icc (N + d) M' \ B')
    omega
  set L := A * Real.log X + 2 with hL
  set v := 3 * (d : ℝ) + L with hv
  set K := 6 * Real.exp 1 * X with hK
  have hvpos : 0 < v := by positivity
  have he1 := Real.exp_one_gt_d9
  have h6K : 6 * X ≤ K := by
    rw [hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX0.le (by linarith)) (by norm_num)
  have hvK : v ≤ K := by linarith
  have hsub := core_symmDiff_subset (M := M) (M' := M') (show N ≤ N + d by omega) B B'
  have hlow : Ico N (N + d) = Ioc ((N + d - 1) - d) (N + d - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  have hup : Ioc (min M M') (max M M') = Ioc (max M M' - (max M M' - min M M')) (max M M') := by
    congr 1; omega
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb => by
    have := hR.1 b (Finset.mem_filter.1 hb).1; omega
  have hB'pos : ∀ b ∈ B', 0 < b := fun b hb => by
    have := hR'.1 b (Finset.mem_filter.1 hb).1; omega
  have hmain := logDen_le_lcm_lcm_prod hBpos hB'pos
    (fun b hb => by have := (Finset.mem_Ico.1 hb).1; omega)
    (fun b hb => by have := (Finset.mem_Ioc.1 hb).1; omega) hEpos hsub
  rw [hlow, hup] at hmain
  have heK : ∀ y : ℝ, y ≤ 6 * X → Real.exp 1 * y ≤ K := fun y hy => by
    rw [hK, mul_comm 6 (Real.exp 1), mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (Real.exp_pos 1).le
  have hI1 := log_lcm_interval_le (m := d) (b := N + d - 1) (v := v) (K := K) (by omega)
    (by have : (0 : ℝ) ≤ L := by positivity
        linarith) hvpos hvK (heK _ (by
      have : ((N + d - 1 : ℕ) : ℝ) ≤ ((N + d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      linarith))
  have hI2 := log_lcm_interval_le (m := max M M' - min M M') (b := max M M') (v := v) (K := K)
    (by omega) hupper hvpos hvK (heK _ (by
      have : max M M' ≤ 3 * (N + d) := max_le (by omega) hM3n'
      have : ((max M M' : ℕ) : ℝ) ≤ 3 * ((N + d : ℕ) : ℝ) := by exact_mod_cast this
      linarith))
  linarith

/-- **Display (10)** with `C₀ = 200 (A + 1)`. -/
theorem bound10 : Bound10 := by
  intro A hA
  obtain ⟨X2, hX2⟩ := eventually_atTop.1
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (4 * A) by positivity))
  refine ⟨200 * (A + 1), max X2 (max 20 (Real.exp 2)), ?_⟩
  intro X hX N d hXN hN2X D D' hSR hSR'
  have hX2' : X2 ≤ X := le_trans (le_max_left _ _) hX
  have hX20 : (20 : ℝ) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 2 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hXe
  have hAlog : A * Real.log X ≤ X / 4 := by
    have h := hX2 X hX2'
    rw [Real.norm_of_nonneg (by linarith), id, Real.norm_of_nonneg hX0.le] at h
    have := mul_le_mul_of_nonneg_left h hA.le
    have e : A * (1 / (4 * A) * X) = X / 4 := by field_simp
    linarith
  have hdX : (d : ℝ) ≤ X := by
    have : ((N + d : ℕ) : ℝ) = N + d := by push_cast; ring
    linarith
  obtain ⟨c, t, t', hc, ht2, ht2', hH⟩ := bound10_height hA hX20 hlogX hAlog hXN hN2X hSR hSR'
  exact bound10_numeric hA hX20 hlogX hdX hAlog ht2 ht2' hc hH

end Erdos295UnitFractionLength
