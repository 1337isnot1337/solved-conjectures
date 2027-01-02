import Conjectures.Erdos132RareDistances.LongEdges

/-!
# Lengths followed by a gap are rare

If no distance of a finite planar set lies in `(a, 2a]`, then `a` occurs on at most as many pairs as there
are points.  For the diameter this is the theorem of Hopf and Pannwitz.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- A neighbour between two others has no second neighbour. -/
theorem middle_neighbour {x a b c z : ℂ} {d : ℝ} (hxa : dist x a = d) (hxb : dist x b = d) (hxc : dist x c = d)
    (h1 : 0 < cr x a b) (h2 : 0 < cr x b c) (hab : dist a b ≤ d) (hbc : dist b c ≤ d) (hzb : dist b z = d)
    (hza : dist a z ≤ d) (hzc : dist c z ≤ d) : z = x := by
  by_contra hne
  have e1 := hxa.trans hxb.symm; have e2 := hxc.trans hxb.symm; have e3 := hzb.trans hxb.symm
  have l1 := hab.trans hxb.ge; have l2 := hbc.trans hxb.ge
  have l3 := hza.trans hxb.ge; have l4 := hzc.trans hxb.ge
  have hz := ne_iff_sq_pos.1 hne
  rw [dist_eq_iff] at e1 e2 e3
  rw [dist_le_iff] at l1 l2 l3 l4
  unfold cr at h1 h2
  set a1 := a.re - x.re with ha1; set a2 := a.im - x.im with ha2
  set b1 := b.re - x.re with hb1; set b2 := b.im - x.im with hb2
  set c1 := c.re - x.re with hc1; set c2 := c.im - x.im with hc2
  set z1 := z.re - x.re with hz1; set z2 := z.im - x.im with hz2
  have f1 : a1 ^ 2 + a2 ^ 2 = b1 ^ 2 + b2 ^ 2 := by simp only [a1, a2, b1, b2]; linarith
  have f2 : c1 ^ 2 + c2 ^ 2 = b1 ^ 2 + b2 ^ 2 := by simp only [c1, c2, b1, b2]; linarith
  have f3 : z1 ^ 2 + z2 ^ 2 = 2 * (b1 * z1 + b2 * z2) := by simp only [z1, z2, b1, b2]; linarith
  have g3 : z1 ^ 2 + z2 ^ 2 ≤ 2 * (a1 * z1 + a2 * z2) := by
    have : z1 ^ 2 + z2 ^ 2 - 2 * (a1 * z1 + a2 * z2) + (a1 ^ 2 + a2 ^ 2) ≤ b1 ^ 2 + b2 ^ 2 := by
      simp only [z1, z2, a1, a2, b1, b2]; linarith
    linarith
  have g4 : z1 ^ 2 + z2 ^ 2 ≤ 2 * (c1 * z1 + c2 * z2) := by
    have : z1 ^ 2 + z2 ^ 2 - 2 * (c1 * z1 + c2 * z2) + (c1 ^ 2 + c2 ^ 2) ≤ b1 ^ 2 + b2 ^ 2 := by
      simp only [z1, z2, c1, c2, b1, b2]; linarith
    linarith
  have hB : 0 < b1 ^ 2 + b2 ^ 2 := by
    rcases eq_or_ne b1 0 with h | h
    · have : b2 ≠ 0 := by rintro h'; rw [h, h'] at h1; simp at h1
      positivity
    · positivity
  have hzb0 : 0 < b1 * z1 + b2 * z2 := by linarith
  -- positions relative to `b`
  have i1 : (b1 ^ 2 + b2 ^ 2) * (a1 * z1 + a2 * z2) = (b1 * a1 + b2 * a2) * (b1 * z1 + b2 * z2)
      - (a1 * b2 - a2 * b1) * (b1 * z2 - b2 * z1) := by ring
  have i2 : (b1 ^ 2 + b2 ^ 2) * (c1 * z1 + c2 * z2) = (b1 * c1 + b2 * c2) * (b1 * z1 + b2 * z2)
      + (b1 * c2 - b2 * c1) * (b1 * z2 - b2 * z1) := by ring
  have k1 : b1 * a1 + b2 * a2 ≤ b1 ^ 2 + b2 ^ 2 := by linarith [sq_nonneg (b1 - a1), sq_nonneg (b2 - a2)]
  have k2 : b1 * c1 + b2 * c2 ≤ b1 ^ 2 + b2 ^ 2 := by linarith [sq_nonneg (b1 - c1), sq_nonneg (b2 - c2)]
  have k1' : b1 * a1 + b2 * a2 < b1 ^ 2 + b2 ^ 2 := by
    refine lt_of_le_of_ne k1 fun h => ?_
    have : (a1 * b2 - a2 * b1) ^ 2 = 0 := by
      have : (a1 * b2 - a2 * b1) ^ 2 = (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) - (b1 * a1 + b2 * a2) ^ 2 := by ring
      rw [this, h, f1]; ring
    exact h1.ne' (pow_eq_zero_iff two_ne_zero |>.1 this)
  have m1 := mul_le_mul_of_nonneg_left (by linarith : b1 * z1 + b2 * z2 ≤ a1 * z1 + a2 * z2) hB.le
  have m2 := mul_le_mul_of_nonneg_left (by linarith : b1 * z1 + b2 * z2 ≤ c1 * z1 + c2 * z2) hB.le
  have n1 := mul_lt_mul_of_pos_right k1' hzb0
  have n2 := mul_le_mul_of_nonneg_right k2 hzb0.le
  have p1 : (a1 * b2 - a2 * b1) * (b1 * z2 - b2 * z1) < 0 := by linarith
  have p2 : 0 ≤ (b1 * c2 - b2 * c1) * (b1 * z2 - b2 * z1) := by linarith
  have q1 := neg_of_mul_neg_right p1 h1.le
  have q2 := nonneg_of_mul_nonneg_right p2 h2
  linarith

/-- A length `a` with no distance in `(a, 2a]` occurs on at most `#P` unordered pairs. -/
theorem card_opairs_of_gap (P : Finset ℂ) {a : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ 2 * a → dist x y ≤ a) : (opairs P a).card ≤ 2 * P.card := by
  obtain ⟨C, hC, h2, hc⟩ := exists_core a ha P
  have h3 : ∀ x ∈ C, (nbr C a x).card ≤ 2 := by
    intro x hx
    by_contra hlt
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.1 (not_le.1 hlt)
    have hN : ∀ y ∈ nbr C a x, y ∈ C ∧ dist x y = a := fun y hy => mem_filter.1 hy
    have hnear : ∀ y ∈ nbr C a x, ∀ z ∈ nbr C a x, dist y z ≤ a := by
      intro y hy z hz
      refine h y (hC (hN y hy).1) z (hC (hN z hz).1) ?_
      have := dist_triangle_left y z x; rw [(hN y hy).2, (hN z hz).2] at this; linarith
    have hfin : ∀ p ∈ nbr C a x, ∀ q ∈ nbr C a x, ∀ t ∈ nbr C a x, 0 < cr x p q → 0 < cr x q t → False := by
      intro p hp q hq t ht h1 h4
      obtain ⟨z, hz, hzx⟩ := exists_mem_ne (Nat.lt_of_succ_le (h2 q (hN q hq).1)) x
      obtain ⟨hzC, hzq⟩ := mem_filter.1 hz
      refine hzx (middle_neighbour (hN p hp).2 (hN q hq).2 (hN t ht).2 h1 h4 (hnear p hp q hq) (hnear q hq t ht) hzq ?_ ?_)
      · refine h p (hC (hN p hp).1) z (hC hzC) ?_
        have := dist_triangle p q z; have := hnear p hp q hq; linarith
      · refine h t (hC (hN t ht).1) z (hC hzC) ?_
        have := dist_triangle t q z; have := hnear t ht q hq; linarith
    have hne : ∀ y ∈ nbr C a x, ∀ z ∈ nbr C a x, y ≠ z → 0 < cr x y z ∨ 0 < cr x z y := by
      intro y hy z hz hyz
      have hs : cr x z y = -cr x y z := by unfold cr; ring
      rcases lt_trichotomy (cr x y z) 0 with h0 | h0 | h0
      · right; linarith
      · exfalso
        have e1 := (hN y hy).2.trans (hN z hz).2.symm
        have l1 := (hnear y hy z hz).trans (hN z hz).2.ge
        have n1 := ne_iff_sq_pos.1 hyz
        have n2 := ne_iff_sq_pos.1 (dist_pos.1 (by rw [(hN z hz).2]; exact ha) : x ≠ z)
        rw [dist_eq_iff] at e1; rw [dist_le_iff] at l1
        unfold cr at h0
        set p := y.re - x.re; set q := y.im - x.im; set s := z.re - x.re; set t := z.im - x.im
        have f1 : p ^ 2 + q ^ 2 = s ^ 2 + t ^ 2 := by simp only [p, q, s, t]; linarith
        have f2 : s ^ 2 + t ^ 2 ≤ 2 * (p * s + q * t) := by simp only [p, q, s, t]; linarith
        have f3 : 2 * (p * s + q * t) < p ^ 2 + q ^ 2 + (s ^ 2 + t ^ 2) := by simp only [p, q, s, t]; linarith
        have f4 : 0 < s ^ 2 + t ^ 2 := by simp only [s, t]; linarith
        have f5 : (p * s + q * t) ^ 2 = (s ^ 2 + t ^ 2) ^ 2 := by
          have : (p * s + q * t) ^ 2 = (p ^ 2 + q ^ 2) * (s ^ 2 + t ^ 2) - (p * t - q * s) ^ 2 := by ring
          rw [this, h0, f1]; ring
        have := (sq_eq_sq₀ (by linarith) f4.le).1 f5
        linarith
      · left; exact h0
    rcases hne u hu v hv huv with h1 | h1 <;> rcases hne v hv w hw hvw with h4 | h4 <;>
      rcases hne u hu w hw huw with h5 | h5
    · exact hfin u hu v hv w hw h1 h4
    · exact hfin u hu v hv w hw h1 h4
    · exact hfin u hu w hw v hv h5 h4
    · exact hfin w hw u hu v hv h5 h1
    · exact hfin v hv u hu w hw h1 h5
    · exact hfin v hv w hw u hu h4 h5
    · exact hfin w hw v hv u hu h4 h1
    · exact hfin w hw v hv u hu h4 h1
  have h4 : (opairs C a).card ≤ C.card * 2 := by
    rw [card_opairs, ← smul_eq_mul, ← sum_const]; exact sum_le_sum h3
  omega

theorem rare_of_gap {P : Finset ℂ} {a : ℝ} (ha : a ∈ distances P)
    (h : ∀ d ∈ distances P, d ≤ 2 * a → d ≤ a) : a ∈ rare P := by
  have ha0 := distances_pos ha
  refine mem_rare.2 ⟨ha, card_opairs_of_gap P ha0 fun x hx y hy hxy => ?_⟩
  by_cases hne : x = y
  · rw [hne, dist_self]; exact ha0.le
  · exact h _ (dist_mem_distances hx hy hne) hxy

/-- The theorem of Hopf and Pannwitz: the diameter is rare. -/
theorem diameter_rare {P : Finset ℂ} {a : ℝ} (ha : a ∈ distances P) (h : ∀ d ∈ distances P, d ≤ a) :
    a ∈ rare P := rare_of_gap ha fun d hd _ => h d hd

/-- If `[l, u]` with `2 l ≤ u` contains no distance but some distance is shorter, then there is a rare
length below `l`. -/
theorem exists_rare_below {P : Finset ℂ} {l u : ℝ} (hlu : 2 * l ≤ u) (hno : ∀ d ∈ distances P, ¬ (l ≤ d ∧ d ≤ u))
    (hex : ∃ d ∈ distances P, d < l) : ∃ c ∈ rare P, c < l := by
  obtain ⟨d, hd, hdl⟩ := hex
  obtain ⟨c, hc, hmax⟩ := exists_max_image ((distances P).filter (· < l)) id ⟨d, mem_filter.2 ⟨hd, hdl⟩⟩
  obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
  refine ⟨c, rare_of_gap hc1 fun e he h2 => hmax e (mem_filter.2 ⟨he, ?_⟩), hc2⟩
  by_contra h3
  exact hno e he ⟨not_lt.1 h3, by linarith⟩

end

end Erdos132RareDistances
