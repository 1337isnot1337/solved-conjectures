import Conjectures.LetacUnfairDice.CaseBExact

/-!
# A second weight class forces a contradiction
-/

namespace LetacUnfairDice

open Finset

set_option linter.unusedSectionVars false

lemma alg_H (a b : ℝ) (ha : 44 / 125 < a) (hab : a ≤ b) (hb : b < 1) :
    (1 - a * b) ^ 2 < 1 - b + b ^ 2 := by
  have e : 1 - b + b ^ 2 - (1 - a * b) ^ 2 = b * (2 * a + b - 1 - a ^ 2 * b) := by ring
  have h1 : 0 < 2 * a + b - 1 - a ^ 2 * b := by nlinarith [sq_nonneg (a - 44 / 125)]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < b) h1]

namespace Setup

variable (W : Setup)

section CaseB

variable (hF : W.HasFrac) (hle : W.amin ≤ W.bmin) (hlt : W.amin + W.bmin < 1)
include hF hle hlt

/-- Numerical facts in the strict case. -/
lemma B_num : 44 / 125 < W.amin ∧ W.M ^ 2 < 1 - W.amin * W.Cc ∧
    2 * W.Cc * (1 - W.amin * W.Cc) < 1 := by
  obtain ⟨ha, ha2, hbC, hCM, hM1, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  have h2C := (W.caseB_count hF hle hlt).1
  have h44 : 44 / 125 < W.amin := alg44 W.amin ha (by unfold Cc at h2C; linarith)
  refine ⟨h44, ?_, h2C⟩
  unfold M Cc; exact algM2 W.amin W.bmin h44 hle (by linarith)

/-- The first fractional row is not in `F`, and its weights are `1 - b` and `b`. -/
lemma second_first : W.a W.dS = 1 - W.bmin ∧ W.b W.dT = W.bmin ∧ W.a W.dS ≠ W.amin := by
  obtain ⟨hS, hT, hsum, hlt1, hlt2⟩ := W.first_frac hF
  obtain ⟨-, E1, -, LG, -⟩ := W.caseB_count hF hle hlt
  have hne : W.a W.dS ≠ W.amin := by
    intro h
    obtain ⟨k, hk, hk2⟩ := E1 W.dS (W.mem_A.mpr ⟨hS, h⟩) (W.T.max' W.hT)
      (W.mem_B.mpr ⟨W.T.max'_mem W.hT, W.a_max.2⟩)
    rcases e : W.pt (W.dS, k) with ⟨p, h'⟩
    rw [W.phi_eq e] at hk2
    exact W.omit_row hF (W.mem_J.mp hk).1 e hk2
  have hgt : W.amin < W.a W.dS := lt_of_le_of_ne (W.amin_le hS) (Ne.symm hne)
  have hbT : W.b W.dT = W.bmin := LG W.dT hT (by unfold Cc; linarith)
  exact ⟨by linarith, hbT, hne⟩

/-- Inequality (9). -/
lemma ineq9 : W.bmin ≤ W.amin * (1 + W.bmin ^ 2) := by
  obtain ⟨ha, ha2, hbC, hCM, hM1, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨h44, hM2, h2C⟩ := W.B_num hF hle hlt
  obtain ⟨hS, hT, -, hlt1, -⟩ := W.first_frac hF
  obtain ⟨hdS, hdT, hne⟩ := W.second_first hF hle hlt
  obtain ⟨-, -, E2, LG, hGV⟩ := W.caseB_count hF hle hlt
  set H := 1 - W.bmin + W.bmin ^ 2 with hH
  have hHM : W.M ^ 2 < H := by unfold M; exact LetacUnfairDice.alg_H W.amin W.bmin h44 hle (by linarith)
  -- row dS is injective on G
  have hinj : Set.InjOn (W.phi W.dS) (W.B W.bmin) := by
    intro j hj k hk hjk
    by_contra hne'
    rw [mem_coe, mem_B] at hj hk
    rcases e1 : W.pt (W.dS, j) with ⟨p, h⟩
    rcases e2 : W.pt (W.dS, k) with ⟨q, h'⟩
    rw [W.phi_eq e1, W.phi_eq e2] at hjk; subst hjk
    obtain ⟨-, -, -, -, hb, -⟩ := W.collision hS hlt1 hj.1 hk.1 hne' e1 e2
    exact hb (by rw [hj.2, hk.2])
  -- some image is fractional
  have hfrac : ∃ j ∈ W.B W.bmin, W.b (W.phi W.dS j) < 1 := by
    by_contra hcon
    push Not at hcon
    have hmaps : Set.MapsTo (W.phi W.dS) (W.B W.bmin) ((W.B 1).erase (W.T.max' W.hT)) := by
      intro j hj
      rw [mem_coe] at hj ⊢
      obtain ⟨hjT, -⟩ := W.mem_B.mp hj
      rcases e : W.pt (W.dS, j) with ⟨p, h⟩
      obtain ⟨-, hh, -, -, -, -⟩ := W.pt_row hS hjT (W.lt_one_of_ne hS hjT hlt1) e
      have h1 := hcon j hj
      rw [W.phi_eq e] at h1 ⊢
      refine mem_erase.mpr ⟨W.omit_row hF hjT e, W.mem_B.mpr ⟨hh, le_antisymm (W.hb1 h hh) h1⟩⟩
    have := card_le_card_of_injOn _ hmaps hinj
    rw [card_erase_of_mem (W.mem_B.mpr ⟨W.T.max'_mem W.hT, W.a_max.2⟩)] at this
    have : 0 < (W.B 1).card := card_pos.mpr (W.V_nonempty hF hle)
    omega
  obtain ⟨j, hj, hjfrac⟩ := hfrac
  obtain ⟨hjT, hjb⟩ := W.mem_B.mp hj
  rcases e : W.pt (W.dS, j) with ⟨p, h'⟩
  rw [W.phi_eq e] at hjfrac
  obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hS hjT (W.lt_one_of_ne hS hjT hlt1) e
  rw [hdS, hjb] at hw
  have hwH : W.a p * W.b h' = H := by rw [hw]; ring
  have hp1 : W.a p = 1 := by
    rcases W.big_prod hF hle hp hh (by rw [hwH]; exact hHM) (by rw [hwH]; nlinarith) with h1 | h1
    · exact h1
    · exact absurd h1 (ne_of_lt hjfrac)
  rw [hp1, one_mul] at hwH
  have hH34 : 3 / 4 ≤ H := by nlinarith [sq_nonneg (W.bmin - 1 / 2)]
  have hCH : W.Cc ≤ H := by unfold Cc; linarith
  by_contra hcon
  push Not at hcon
  have hHMC : H * W.M < W.Cc := by
    have e9 : W.M * H - W.Cc = (1 - W.bmin) * (W.amin * (1 + W.bmin ^ 2) - W.bmin) := by
      unfold M Cc; rw [hH]; ring
    have : (1 - W.bmin) * (W.amin * (1 + W.bmin ^ 2) - W.bmin) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hN : h' ∈ W.N := W.mem_N.mpr ⟨hh, by rw [hwH]; exact hCH, by rw [hwH]; exact hHMC⟩
  have hback := W.pt_back hS hjT (W.lt_one_of_ne hS hjT hlt1) e
  have hE := E2 (p, h') (mem_product.mpr ⟨W.mem_A.mpr ⟨hp, hp1⟩, hN⟩) (by rw [hback]; exact hne)
  simp only at hE
  rw [hwH] at hE
  have := formula6 W.amin W.bmin H ha ha2 hle (by linarith) hE
  nlinarith

/-- `|Q| < |G|`. -/
lemma card_Q_lt_G : (W.B W.M).card < (W.B W.bmin).card := by
  obtain ⟨hS, hT, -, -, hbT⟩ := W.first_frac hF
  obtain ⟨-, hdT, -⟩ := W.second_first hF hle hlt
  have hM := (W.M_bounds hF hle).2
  have hdG : W.dT ∈ W.B W.bmin := W.mem_B.mpr ⟨hT, hdT⟩
  have hmax : W.S.max' W.hS ∈ W.A 1 := W.mem_A.mpr ⟨W.S.max'_mem W.hS, W.a_max.1⟩
  have hinj : (W.A 1 ×ˢ W.B W.M).card ≤ ((W.A 1 ×ˢ W.B W.bmin).erase (W.S.max' W.hS, W.dT)).card := by
    apply card_le_card_of_injOn (fun y => (y.1, (W.pt y).2))
    · rintro ⟨p, h⟩ hy
      rw [mem_coe, mem_product] at hy
      rw [mem_coe, mem_erase, mem_product]
      obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
      have hw : W.a p * W.b h = W.M := by rw [hpa, hhb, one_mul]
      have hpt := W.pt_M hF hle hp hh hw
      rcases e : W.pt (p, h) with ⟨i, j⟩
      rw [e, mem_product] at hpt
      simp only [e]
      refine ⟨?_, hy.1, hpt.2⟩
      intro heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      subst h1
      have hback := W.pt_back hp hh (by rw [hw]; exact hM) e
      rw [h2] at hback
      exact W.omit_col hF (W.mem_A.mp hpt.1).1 hback rfl
    · rintro ⟨p, h⟩ hy ⟨p', h'⟩ hy' heq
      rw [mem_coe, mem_product] at hy hy'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      subst h1
      obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
      obtain ⟨hh', hhb'⟩ := W.mem_B.mp hy'.2
      have hw : W.a p * W.b h = W.M := by rw [hpa, hhb, one_mul]
      have hw' : W.a p * W.b h' = W.M := by rw [hpa, hhb', one_mul]
      have m1 := W.pt_M hF hle hp hh hw
      have m2 := W.pt_M hF hle hp hh' hw'
      rcases e1 : W.pt (p, h) with ⟨i, j⟩
      rcases e2 : W.pt (p, h') with ⟨i', j'⟩
      rw [e1, e2] at h2; rw [e1] at m1; rw [e2] at m2
      simp only at h2; subst h2
      obtain ⟨-, -, s1, -, -, -⟩ := W.pt_row hp hh (by rw [hw]; exact hM) e1
      obtain ⟨-, -, s2, -, -, -⟩ := W.pt_row hp hh' (by rw [hw']; exact hM) e2
      rw [mem_product] at m1 m2
      have := W.class_diff (W.mem_A.mp m1.1).1 hh (W.mem_A.mp m2.1).1 hh'
        (by rw [(W.mem_A.mp m1.1).2, (W.mem_A.mp m2.1).2]) (by rw [hhb, hhb']) (by linarith)
      simp only at this; rw [this.2]
  rw [card_erase_of_mem (mem_product.mpr ⟨hmax, hdG⟩), card_product, card_product] at hinj
  have hU : 0 < (W.A 1).card := card_pos.mpr (W.U_nonempty hF hle)
  by_contra hcon
  push Not at hcon
  have := Nat.mul_le_mul_left (W.A 1).card hcon
  have : 0 < (W.A 1).card * (W.B W.bmin).card := Nat.mul_pos hU (card_pos.mpr (W.G_nonempty hF hle))
  omega

/-- `b_k = K` at a collision with a low input at a unit image of a row of `F`. -/
lemma high_K {i j k : ℤ} (hi : i ∈ W.A W.amin) (hj : j ∈ W.B W.bmin) (hk : k ∈ W.J)
    (hkj : W.phi i k = W.phi i j) (h1 : W.b (W.phi i j) = 1) :
    W.b k * (1 - 2 * W.amin * W.bmin) = 1 - W.bmin ∧ ∃ q, W.pt ((W.pt (i, j)).1, k) = (q, j) := by
  obtain ⟨ha, ha2, hbC, -, -, -, -, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
  obtain ⟨hjT, hjb⟩ := W.mem_B.mp hj
  obtain ⟨hkT, hkC⟩ := W.mem_J.mp hk
  have hjk : j ≠ k := by rintro rfl; linarith
  rcases e1 : W.pt (i, j) with ⟨p, h⟩
  rcases e2 : W.pt (i, k) with ⟨q, h'⟩
  rw [W.phi_eq e1] at hkj h1; rw [W.phi_eq e2] at hkj
  subst hkj
  obtain ⟨-, hpt, -, hform, -, -⟩ := W.collision hiS hlt1 hjT hkT hjk e1 e2
  rw [h1, hjb, (W.mem_A.mp hi).2] at hform
  exact ⟨by linarith, q, hpt⟩

/-- The second weight `K = (1 - b) / (1 - 2ab)`. -/
noncomputable def Kc' : ℝ := (1 - W.bmin) / (1 - 2 * W.amin * W.bmin)

lemma Kc_eq : W.Kc' * (1 - 2 * W.amin * W.bmin) = 1 - W.bmin := by
  obtain ⟨ha, ha2, hbC, -, hM1, -, -, hb0⟩ := W.B_ineq hF hle hlt
  have hb1 : W.bmin < 1 := by unfold Cc at hbC; linarith
  have : 0 < 1 - 2 * W.amin * W.bmin := by nlinarith
  unfold Kc'; exact div_mul_cancel₀ _ this.ne'

lemma eq_Kc {x : ℝ} (hx : x * (1 - 2 * W.amin * W.bmin) = 1 - W.bmin) : x = W.Kc' := by
  obtain ⟨ha, ha2, hbC, -, hM1, -, -, hb0⟩ := W.B_ineq hF hle hlt
  have hb1 : W.bmin < 1 := by unfold Cc at hbC; linarith
  have : 0 < 1 - 2 * W.amin * W.bmin := by nlinarith
  have := W.Kc_eq hF hle hlt
  have h2 : (x - W.Kc') * (1 - 2 * W.amin * W.bmin) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · linarith
  · linarith

/-- `|G| ≤ |B_K|`. -/
lemma card_G_le_BK : (W.B W.bmin).card ≤ (W.B W.Kc').card := by
  obtain ⟨-, -, -, -, hM1, -, -, -⟩ := W.B_ineq hF hle hlt
  obtain ⟨-, E1, -, -, hGV⟩ := W.caseB_count hF hle hlt
  obtain ⟨p, hp⟩ := (W.PQ_nonempty hF hle).1
  obtain ⟨hpS, hpa⟩ := W.mem_A.mp hp
  have hw : ∀ h ∈ W.B 1, W.a p * W.b h = W.M := by
    intro h hh; rw [hpa, (W.mem_B.mp hh).2, mul_one]
  -- the map `V → G`
  have hmaps : Set.MapsTo (fun h => (W.pt (p, h)).2) (W.B 1) (W.B W.bmin) := by
    intro h hh
    rw [mem_coe] at hh ⊢
    exact (mem_product.mp (W.pt_M hF hle hpS (W.mem_B.mp hh).1 (hw h hh))).2
  have hinj : Set.InjOn (fun h => (W.pt (p, h)).2) (W.B 1) := by
    intro h hh h' hh' heq
    rw [mem_coe] at hh hh'
    have m1 := W.pt_M hF hle hpS (W.mem_B.mp hh).1 (hw h hh)
    have m2 := W.pt_M hF hle hpS (W.mem_B.mp hh').1 (hw h' hh')
    rcases e1 : W.pt (p, h) with ⟨i, j⟩
    rcases e2 : W.pt (p, h') with ⟨i', j'⟩
    simp only at heq
    rw [e1, e2] at heq; rw [e1] at m1; rw [e2] at m2
    simp only at heq; subst heq
    rw [mem_product] at m1 m2
    obtain ⟨-, -, s1, -, -, -⟩ := W.pt_row hpS (W.mem_B.mp hh).1 (by rw [hw h hh]; exact hM1) e1
    obtain ⟨-, -, s2, -, -, -⟩ := W.pt_row hpS (W.mem_B.mp hh').1 (by rw [hw h' hh']; exact hM1) e2
    have := W.class_diff (W.mem_A.mp m1.1).1 (W.mem_B.mp hh).1 (W.mem_A.mp m2.1).1
      (W.mem_B.mp hh').1 (by rw [(W.mem_A.mp m1.1).2, (W.mem_A.mp m2.1).2])
      (by rw [(W.mem_B.mp hh).2, (W.mem_B.mp hh').2]) (by linarith)
    exact this.2
  have hsurj := surjOn_of_injOn_of_card_le _ hmaps hinj (by rw [hGV])
  apply card_le_card_of_surjOn (fun k => (W.pt (p, k)).2)
  intro j hj
  obtain ⟨h, hh, hhj⟩ := hsurj hj
  rw [mem_coe] at hh hj
  simp only at hhj
  have m1 := W.pt_M hF hle hpS (W.mem_B.mp hh).1 (hw h hh)
  rcases e1 : W.pt (p, h) with ⟨i, j'⟩
  rw [e1] at hhj m1; simp only at hhj; subst hhj
  rw [mem_product] at m1
  have hback := W.pt_back hpS (W.mem_B.mp hh).1 (by rw [hw h hh]; exact hM1) e1
  have hphi : W.phi i j' = h := W.phi_eq hback
  obtain ⟨k, hk, hkh⟩ := E1 i m1.1 h hh
  have hK := W.high_K hF hle hlt m1.1 m1.2 hk (by rw [hkh, hphi])
    (by rw [hphi]; exact (W.mem_B.mp hh).2)
  obtain ⟨hKe, q, hq⟩ := hK
  rw [hback] at hq
  refine ⟨k, mem_coe.mpr (W.mem_B.mpr ⟨(W.mem_J.mp hk).1, W.eq_Kc hF hle hlt hKe⟩), ?_⟩
  simp only [hq]

/-- `K < M`, i.e. inequality (10). -/
lemma Kc_lt_M : W.Kc' < W.M := by
  obtain ⟨ha, ha2, hbC, -, hM1, -, -, hb0⟩ := W.B_ineq hF hle hlt
  have hcard := W.card_G_le_BK hF hle hlt
  have hQ := W.card_Q_lt_G hF hle hlt
  obtain ⟨k, hk⟩ : (W.B W.Kc').Nonempty :=
    card_pos.mp (lt_of_lt_of_le (card_pos.mpr (W.G_nonempty hF hle)) hcard)
  obtain ⟨hkT, hkb⟩ := W.mem_B.mp hk
  have hKe := W.Kc_eq hF hle hlt
  have hK1 : W.Kc' < 1 := by
    rw [← hkb]
    refine lt_of_le_of_ne (W.hb1 k hkT) ?_
    intro h1; rw [← hkb, h1] at hKe; nlinarith
  have hKM : W.Kc' ≤ W.M := by rw [← hkb]; exact W.frac_b_le_M hF hle hkT (by rw [hkb]; exact hK1)
  rcases lt_or_eq_of_le hKM with h | h
  · exact h
  · rw [h] at hcard; omega

lemma ineq10 : 0 < 1 - 3 * W.amin + 2 * W.amin ^ 2 * W.bmin := by
  obtain ⟨ha, ha2, hbC, -, hM1, -, -, hb0⟩ := W.B_ineq hF hle hlt
  have hK := W.Kc_lt_M hF hle hlt
  have hKe := W.Kc_eq hF hle hlt
  have hb1 : W.bmin < 1 := by unfold Cc at hbC; linarith
  have hpos : 0 < 1 - 2 * W.amin * W.bmin := by nlinarith
  have h1 : 1 - W.bmin < W.M * (1 - 2 * W.amin * W.bmin) := by
    rw [← hKe]; exact mul_lt_mul_of_pos_right hK hpos
  have e : W.M * (1 - 2 * W.amin * W.bmin) - (1 - W.bmin) =
      W.bmin * (1 - 3 * W.amin + 2 * W.amin ^ 2 * W.bmin) := by unfold M; ring
  have : 0 < W.bmin * (1 - 3 * W.amin + 2 * W.amin ^ 2 * W.bmin) := by linarith
  exact pos_of_mul_pos_right this hb0.le

lemma b_lt_half : W.amin < 2 / 5 ∧ W.bmin < 1 / 2 := by
  obtain ⟨ha, ha2, hbC, -, hM1, -, -, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨h44, -, -⟩ := W.B_num hF hle hlt
  have h10 := W.ineq10 hF hle hlt
  have h9 := W.ineq9 hF hle hlt
  have hbC' : W.bmin < 1 - W.amin := by unfold Cc at hbC; linarith
  have h25 : W.amin < 2 / 5 := by
    by_contra hc; push Not at hc
    have : 2 * W.amin ^ 2 * W.bmin < 2 * W.amin ^ 2 * (1 - W.amin) := by
      have : 0 < 2 * W.amin ^ 2 := by positivity
      exact mul_lt_mul_of_pos_left hbC' this
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ha2.le)]
  refine ⟨h25, ?_⟩
  have : W.bmin < 2 / 5 * (1 + W.bmin ^ 2) := by
    have : W.amin * (1 + W.bmin ^ 2) < 2 / 5 * (1 + W.bmin ^ 2) :=
      mul_lt_mul_of_pos_right h25 (by positivity)
    linarith
  nlinarith

lemma Kc_big : 1 - W.amin * W.Cc < W.Kc' ∧ W.M ^ 2 < W.Kc' ∧ W.Kc' < 1 := by
  obtain ⟨ha, ha2, hbC, -, hM1, hC2, -, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨-, hM2, h2C⟩ := W.B_num hF hle hlt
  obtain ⟨-, hb2⟩ := W.b_lt_half hF hle hlt
  have hKe := W.Kc_eq hF hle hlt
  have hK := W.Kc_lt_M hF hle hlt
  have hpos : 0 < 1 - 2 * W.amin * W.bmin := by nlinarith
  have h1 : 1 < 2 * W.Cc * W.Kc' := by
    have : 1 - 2 * W.amin * W.bmin < 2 * W.Cc * (1 - W.bmin) := by
      unfold Cc; nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - 2 * W.amin) (by linarith : (0:ℝ) < 1 - 2 * W.bmin)]
    rw [← hKe] at this
    nlinarith
  have h2 : 1 - W.amin * W.Cc < W.Kc' := by
    by_contra hc; push Not at hc
    have : 2 * W.Cc * W.Kc' ≤ 2 * W.Cc * (1 - W.amin * W.Cc) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    linarith
  exact ⟨h2, by linarith, by linarith [(W.M_bounds hF hle).2]⟩

/-- A pair of product `1 - K` uses a low label on the second die. -/
lemma partner_low {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T)
    (hw : W.a i * W.b j = 1 - W.Kc') : W.b j = W.bmin := by
  obtain ⟨-, -, -, LG, -⟩ := W.caseB_count hF hle hlt
  obtain ⟨hK, -, -⟩ := W.Kc_big hF hle hlt
  apply LG j hj
  by_contra hc; push Not at hc
  have : W.amin * W.Cc ≤ W.a i * W.b j :=
    mul_le_mul (W.amin_le hi) hc (by unfold Cc; linarith [(W.B_ineq hF hle hlt).2.1]) (W.ha0 i hi).le
  linarith

lemma t_facts {t : ℝ} (ht : t * W.bmin = 1 - W.Kc') :
    W.amin < t ∧ t < 1 / 2 ∧ t * W.Cc < 1 - 2 * W.amin ∧ t * (1 - 2 * W.amin * W.bmin) = 1 - 2 * W.amin := by
  obtain ⟨ha, ha2, hbC, -, hM1, hC2, -, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨h44, -, -⟩ := W.B_num hF hle hlt
  obtain ⟨-, hb2⟩ := W.b_lt_half hF hle hlt
  have hKe := W.Kc_eq hF hle hlt
  have hK := W.Kc_lt_M hF hle hlt
  have e1 : t * (1 - 2 * W.amin * W.bmin) = 1 - 2 * W.amin := by
    have : W.bmin * (t * (1 - 2 * W.amin * W.bmin)) = W.bmin * (1 - 2 * W.amin) := by
      linear_combination (1 - 2 * W.amin * W.bmin) * ht - hKe
    exact mul_left_cancel₀ hb0.ne' this
  have hat : W.amin < t := by
    have : W.amin * W.bmin < t * W.bmin := by rw [ht]; unfold M at hK; linarith
    exact lt_of_mul_lt_mul_right this hb0.le
  have hpos : 0 < 1 - 2 * W.amin * W.bmin := by nlinarith
  have ht2 : t < 1 / 2 := by
    by_contra hc; push Not at hc
    have : 1 / 2 * (1 - 2 * W.amin * W.bmin) ≤ t * (1 - 2 * W.amin * W.bmin) :=
      mul_le_mul_of_nonneg_right hc hpos.le
    nlinarith
  refine ⟨hat, ht2, ?_, e1⟩
  have : t * W.Cc < t * (1 - 2 * W.amin * W.bmin) := by
    apply mul_lt_mul_of_pos_left _ (by linarith)
    unfold Cc; nlinarith
  linarith

/-- The count in a row of weight `t`: a unit image of a low input has a high input. -/
lemma row_high {i : ℤ} (hi : i ∈ W.S) (ht : W.a i * W.bmin = 1 - W.Kc') {j : ℤ}
    (hj : j ∈ W.B W.bmin) (h1 : W.b (W.phi i j) = 1) : ∃ k ∈ W.J, W.phi i k = W.phi i j := by
  obtain ⟨ha, ha2, hbC, hCM, hM1, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨h44, -, -⟩ := W.B_num hF hle hlt
  obtain ⟨-, -, E2, LG, hGV⟩ := W.caseB_count hF hle hlt
  obtain ⟨hat, ht2, htC, -⟩ := W.t_facts hF hle hlt ht
  obtain ⟨-, hKM2, hK1⟩ := W.Kc_big hF hle hlt
  obtain ⟨-, hb2⟩ := W.b_lt_half hF hle hlt
  set t := W.a i with htdef
  have hai : W.a i < 1 := by linarith
  -- images are high
  have himg : ∀ y ∈ W.T, W.phi i y ∈ W.J := by
    intro y hy
    rcases e : W.pt (i, y) with ⟨p, h⟩
    obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hi hy (W.lt_one_of_ne hi hy hai) e
    rw [W.phi_eq e, mem_J]
    refine ⟨hh, ?_⟩
    by_contra hc; push Not at hc
    have hbh := LG h hh hc
    have := W.ha1 p hp; have := W.hb1 y hy; have := W.hb0 y hy; have := W.ha0 p hp
    have : W.a p * W.b h ≤ W.bmin := by rw [hbh]; nlinarith
    nlinarith
  -- fibres have at most two elements
  have hfib : ∀ h, (W.J.filter (W.phi i · = h)).card ≤ 2 := by
    intro h
    by_contra hc
    push Not at hc
    obtain ⟨j, hj, k, hk, l, hl, hjk, hjl, hkl⟩ := two_lt_card.mp hc
    rw [mem_filter, mem_J] at hj hk hl
    rcases e1 : W.pt (i, j) with ⟨p, h1⟩
    rcases e2 : W.pt (i, k) with ⟨q, h2⟩
    rcases e3 : W.pt (i, l) with ⟨r, h3⟩
    rw [W.phi_eq e1] at hj; rw [W.phi_eq e2] at hk; rw [W.phi_eq e3] at hl
    rw [hj.2] at e1; rw [hk.2] at e2; rw [hl.2] at e3
    exact W.no_three hi hai hj.1.1 hk.1.1 hl.1.1 hjk hjl hkl e1 e2 e3
  have hcount := count_fib W.J (W.phi i) (fun x hx => himg x (W.mem_J.mp hx).1)
    (fun y _ => hfib y)
  set Mi := W.J.filter (fun y => (W.J.filter (W.phi i · = y)).card = 0) with hMi
  set Di := W.J.filter (fun y => 2 ≤ (W.J.filter (W.phi i · = y)).card) with hDi
  -- low inputs
  have hGJ : ∀ j ∈ W.B W.bmin, j ∉ W.J := by
    intro j hj hjJ
    have := (W.mem_J.mp hjJ).2; rw [(W.mem_B.mp hj).2] at this; linarith
  have hinj : Set.InjOn (W.phi i) (W.B W.bmin) := by
    intro j hj k hk hjk
    by_contra hne'
    rw [mem_coe, mem_B] at hj hk
    rcases e1 : W.pt (i, j) with ⟨p, h⟩
    rcases e2 : W.pt (i, k) with ⟨q, h'⟩
    rw [W.phi_eq e1, W.phi_eq e2] at hjk; subst hjk
    obtain ⟨-, -, -, -, hb, -⟩ := W.collision hi hai hj.1 hk.1 hne' e1 e2
    exact hb (by rw [hj.2, hk.2])
  set Lo := (W.B W.bmin).image (W.phi i) with hLo
  have hLocard : Lo.card = (W.B W.bmin).card := card_image_of_injOn hinj
  have hLoJ : Lo ⊆ W.J := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact himg j (W.mem_B.mp hj).1
  -- doubles are units, outside the low images
  have hDi : Di ⊆ W.B 1 \ Lo.filter (fun y => W.b y = 1) := by
    intro y hy
    rw [hDi, mem_filter] at hy
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp hy.2
    rw [mem_filter, mem_J] at hj hk
    rcases e1 : W.pt (i, j) with ⟨p, h1⟩
    rcases e2 : W.pt (i, k) with ⟨q, h2⟩
    rw [W.phi_eq e1] at hj; rw [W.phi_eq e2] at hk
    rw [hj.2] at e1; rw [hk.2] at e2
    obtain ⟨-, -, -, hform, hbne, -⟩ := W.collision hi hai hj.1.1 hk.1.1 hjk e1 e2
    have hgt := f_gt t W.Cc (W.b j) (W.b k) (by linarith) ht2 (by linarith) hj.1.2 hk.1.2
      (W.hb1 j hj.1.1) (W.hb1 k hk.1.1) hbne
    have hyT := (W.mem_J.mp hy.1).1
    have hy1 : W.b y = 1 := by
      by_contra hne
      have := W.frac_b_le_M hF hle hyT (lt_of_le_of_ne (W.hb1 _ hyT) hne)
      have h4 : 4 * W.amin * W.Cc < 2 * W.Cc * (1 - t * W.Cc) := by nlinarith
      have h5 : W.M ≤ 4 * W.amin * W.Cc := by unfold M Cc; unfold Cc at hC2; nlinarith
      linarith
    rw [mem_sdiff, mem_filter]
    refine ⟨W.mem_B.mpr ⟨hyT, hy1⟩, fun hc => ?_⟩
    obtain ⟨l, hl, hly⟩ := mem_image.mp hc.1
    rcases e3 : W.pt (i, l) with ⟨r, h3⟩
    rw [W.phi_eq e3] at hly; rw [hly] at e3
    have hlj : l ≠ j := by rintro rfl; exact hGJ l hl (W.mem_J.mpr hj.1)
    have hlk : l ≠ k := by rintro rfl; exact hGJ l hl (W.mem_J.mpr hk.1)
    exact W.no_three hi hai hj.1.1 hk.1.1 (W.mem_B.mp hl).1 hjk (Ne.symm hlj) (Ne.symm hlk) e1 e2 e3
  -- nonunit low images are missed by high inputs
  have hLoN : Lo.filter (fun y => ¬ W.b y = 1) ⊆ Mi := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy.1
    rw [hMi, mem_filter]
    refine ⟨hLoJ hy.1, ?_⟩
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k hk hkj
    obtain ⟨hkT, hkC⟩ := W.mem_J.mp hk
    obtain ⟨hjT, hjb⟩ := W.mem_B.mp hj
    have hjk : j ≠ k := by rintro rfl; exact hGJ j hj hk
    rcases e1 : W.pt (i, j) with ⟨p, h⟩
    rcases e2 : W.pt (i, k) with ⟨q, h'⟩
    have hyb := hy.2
    rw [W.phi_eq e1] at hkj hyb; rw [W.phi_eq e2] at hkj
    rw [hkj] at e2
    obtain ⟨-, hpt, -, hform, -, -⟩ := W.collision hi hai hjT hkT hjk e1 e2
    obtain ⟨hp, hh, -, hw1, -, -⟩ := W.pt_row hi hjT (W.lt_one_of_ne hi hjT hai) e1
    obtain ⟨hq, -, -, hw2, -, -⟩ := W.pt_row hi hkT (W.lt_one_of_ne hi hkT hai) e2
    rw [hjb, ht] at hw1
    have hw1' : W.a p * W.b h = W.Kc' := by linarith
    have hp1 : W.a p = 1 := by
      rcases W.big_prod hF hle hp hh (by rw [hw1']; exact hKM2) (by rw [hw1']; exact hK1) with h1 | h1
      · exact h1
      · exact absurd h1 hyb
    rw [hp1, one_mul] at hw1'
    rw [hjb, hw1'] at hform
    -- `b_k (1 - 2tb) = 1 - (1+t) b`
    have hbk : W.b k * (1 - 2 * t * W.bmin) = 1 - (1 + t) * W.bmin := by
      have : W.Kc' = 1 - t * W.bmin := by linarith
      rw [this] at hform; linarith
    have hbk1 : W.b k * (1 + W.amin) < 1 := by
      have hpos : 0 < 1 - 2 * t * W.bmin := by nlinarith
      have ht1a : t * (1 - W.amin) < 1 / 2 * (1 - W.amin) :=
        mul_lt_mul_of_pos_right ht2 (by linarith)
      have hd : 0 < W.amin - t * (1 - W.amin) := by linarith
      have : (1 - (1 + t) * W.bmin) * (1 + W.amin) < 1 - 2 * t * W.bmin := by
        nlinarith [mul_pos hd hb0, mul_nonneg (sub_nonneg.mpr hle) hd.le]
      rw [← hbk] at this
      have : W.b k * (1 + W.amin) * (1 - 2 * t * W.bmin) < 1 * (1 - 2 * t * W.bmin) := by
        linarith
      exact lt_of_mul_lt_mul_right this hpos.le
    have hkN : k ∈ W.N := by
      refine W.mem_N.mpr ⟨hkT, hkC, ?_⟩
      have hbk0 := W.hb0 k hkT
      have i1 : W.b k * W.M ≤ W.b k * (W.Cc * (1 + W.amin)) := mul_le_mul_of_nonneg_left hMC hbk0.le
      have i2 : W.Cc * (W.b k * (1 + W.amin)) < W.Cc * 1 := mul_lt_mul_of_pos_left hbk1 (by linarith)
      have e : W.b k * (W.Cc * (1 + W.amin)) = W.Cc * (W.b k * (1 + W.amin)) := by ring
      linarith
    have hq_ne : W.a q ≠ W.amin := by
      rw [hw1'] at hw2
      have hbk1' := W.hb1 k hkT
      intro hqa; rw [hqa] at hw2
      have i1 : t * W.b k ≤ t := mul_le_of_le_one_right (by linarith) hbk1'
      have i2 : W.amin * W.Kc' ≤ W.amin := mul_le_of_le_one_right ha.le hK1.le
      linarith
    have hE := E2 (p, k) (mem_product.mpr ⟨W.mem_A.mpr ⟨hp, hp1⟩, hkN⟩) (by rw [hpt]; exact hq_ne)
    simp only at hE
    have : (t - W.amin) * W.bmin * (1 - 2 * W.b k) = 0 := by linear_combination hbk - hE
    rcases mul_eq_zero.mp this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · linarith
      · linarith
    · linarith
  -- equality of counts
  have hcardD : Di.card ≤ Lo.card - (Lo.filter (fun y => W.b y = 1)).card := by
    have hsub : Lo.filter (fun y => W.b y = 1) ⊆ W.B 1 := by
      intro y hy
      rw [mem_filter] at hy
      exact W.mem_B.mpr ⟨(W.mem_J.mp (hLoJ hy.1)).1, hy.2⟩
    have := card_le_card hDi
    rw [card_sdiff_of_subset hsub, ← hGV, ← hLocard] at this
    exact this
  have hsplit := card_filter_add_card_filter_not (s := Lo) (fun y => W.b y = 1)
  have hEq : Lo.filter (fun y => ¬ W.b y = 1) = Mi :=
    eq_of_subset_of_card_le hLoN (by rw [hcount]; omega)
  -- conclusion
  have hyJ := himg j (W.mem_B.mp hj).1
  by_contra hcon
  push Not at hcon
  have hyM : W.phi i j ∈ Mi := by
    rw [hMi, mem_filter, card_eq_zero, filter_eq_empty_iff]
    exact ⟨hyJ, fun k hk => hcon k hk⟩
  rw [← hEq, mem_filter] at hyM
  exact hyM.2 h1

/-- The class `A_K` is nonempty, by the rectangle lemma. -/
lemma AK_nonempty : (W.A W.Kc').Nonempty := by
  obtain ⟨hK, hKM2, hK1⟩ := W.Kc_big hF hle hlt
  have hK0 : 0 < W.Kc' := lt_of_le_of_lt (sq_nonneg _) hKM2
  have hcard := W.card_G_le_BK hF hle hlt
  obtain ⟨k, hk⟩ : (W.B W.Kc').Nonempty :=
    card_pos.mp (lt_of_lt_of_le (card_pos.mpr (W.G_nonempty hF hle)) hcard)
  obtain ⟨hkT, hkb⟩ := W.mem_B.mp hk
  have hu := W.S.max'_mem W.hS
  have hua := W.a_max.1
  have hw : W.a (W.S.max' W.hS) * W.b k < 1 := by rw [hua, hkb, one_mul]; exact hK1
  rcases e : W.pt (W.S.max' W.hS, k) with ⟨i, j⟩
  obtain ⟨hi, hj, -, hw', -, -⟩ := W.pt_row hu hkT hw e
  rw [hua, hkb, one_mul] at hw'
  have hjb := W.partner_low hF hle hlt hi hj hw'
  rw [hjb] at hw'
  have ht1 : W.a i < 1 := by linarith [(W.t_facts hF hle hlt hw').2.1]
  by_contra hAK
  rw [not_nonempty_iff_eq_empty] at hAK
  apply W.rect ht1 ⟨i, W.mem_A.mpr ⟨hi, rfl⟩⟩ (W.G_nonempty hF hle) ⟨k, hk⟩
  intro m
  unfold r2
  apply W.rr_eq_of_pt
  · rintro ⟨x, y⟩ hxy
    rw [mem_product] at hxy
    obtain ⟨hx, hxa⟩ := W.mem_A.mp hxy.1
    obtain ⟨hy, hyb⟩ := W.mem_B.mp hxy.2
    have hw1 : W.a x * W.b y < 1 := by rw [hxa, hyb, hw']; linarith
    refine ⟨hx, hy, hw1, ?_⟩
    rcases e2 : W.pt (x, y) with ⟨p, h⟩
    obtain ⟨hp, hh, -, hw2, -, -⟩ := W.pt_row hx hy hw1 e2
    rw [hxa, hyb, hw'] at hw2
    have hw2' : W.a p * W.b h = W.Kc' := by linarith
    rcases W.big_prod hF hle hp hh (by rw [hw2']; exact hKM2) (by rw [hw2']; exact hK1) with h1 | h1
    · rw [h1, one_mul] at hw2'
      exact mem_product.mpr ⟨W.mem_A.mpr ⟨hp, h1⟩, W.mem_B.mpr ⟨hh, hw2'⟩⟩
    · rw [h1, mul_one] at hw2'
      have : p ∈ W.A W.Kc' := W.mem_A.mpr ⟨hp, hw2'⟩
      rw [hAK] at this; exact absurd this (Finset.notMem_empty p)
  · rintro ⟨x, y⟩ hxy
    rw [mem_product] at hxy
    obtain ⟨hx, hxa⟩ := W.mem_A.mp hxy.1
    obtain ⟨hy, hyb⟩ := W.mem_B.mp hxy.2
    have hw1 : W.a x * W.b y < 1 := by rw [hxa, hyb, one_mul]; exact hK1
    refine ⟨hx, hy, hw1, ?_⟩
    rcases e2 : W.pt (x, y) with ⟨p, h⟩
    obtain ⟨hp, hh, -, hw2, -, -⟩ := W.pt_row hx hy hw1 e2
    rw [hxa, hyb, one_mul] at hw2
    have hhb := W.partner_low hF hle hlt hp hh hw2
    rw [hhb, ← hw'] at hw2
    exact mem_product.mpr ⟨W.mem_A.mpr ⟨hp, mul_right_cancel₀ (W.bmin_pos).ne' hw2⟩,
      W.mem_B.mpr ⟨hh, hhb⟩⟩

/-- The strict case `a + b < 1` is impossible. -/
theorem caseB_false : False := by
  obtain ⟨ha, ha2, hbC, hCM, hM1, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  obtain ⟨hK, hKM2, hK1⟩ := W.Kc_big hF hle hlt
  have h10 := W.ineq10 hF hle hlt
  obtain ⟨p', hp'⟩ := W.AK_nonempty hF hle hlt
  obtain ⟨hp'S, hp'a⟩ := W.mem_A.mp hp'
  have hv := W.T.max'_mem W.hT
  have hvb := W.a_max.2
  have hw : W.a p' * W.b (W.T.max' W.hT) < 1 := by rw [hp'a, hvb, mul_one]; exact hK1
  rcases e : W.pt (p', W.T.max' W.hT) with ⟨i, j⟩
  obtain ⟨hi, hj, -, hw', -, -⟩ := W.pt_row hp'S hv hw e
  rw [hp'a, hvb, mul_one] at hw'
  have hjb := W.partner_low hF hle hlt hi hj hw'
  rw [hjb] at hw'
  obtain ⟨hat, ht2, htC, ht1⟩ := W.t_facts hF hle hlt hw'
  have hback := W.pt_back hp'S hv hw e
  have hphi : W.phi i j = W.T.max' W.hT := W.phi_eq hback
  obtain ⟨k, hk, hkj⟩ := W.row_high hF hle hlt hi hw' (W.mem_B.mpr ⟨hj, hjb⟩)
    (by rw [hphi]; exact hvb)
  obtain ⟨hkT, hkC⟩ := W.mem_J.mp hk
  have hjk : j ≠ k := by rintro rfl; rw [hjb] at hkC; linarith
  have hai : W.a i < 1 := by linarith
  rcases e2 : W.pt (i, k) with ⟨q, h'⟩
  rw [W.phi_eq e2, hphi] at hkj
  rw [hkj] at e2
  obtain ⟨-, -, -, hform, -, -⟩ := W.collision hi hai hj hkT hjk hback e2
  rw [hvb, hjb] at hform
  set t := W.a i
  have hbk1 : W.b k < 1 := by
    refine lt_of_le_of_ne (W.hb1 k hkT) ?_
    intro h1; rw [h1] at hform
    have : W.bmin * (1 - 2 * t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have hbkM := W.frac_b_le_M hF hle hkT hbk1
  have hpos : 0 < 1 - 2 * t * W.bmin := by nlinarith
  have h1 : 1 - W.bmin ≤ W.M * (1 - 2 * t * W.bmin) := by
    have : W.b k * (1 - 2 * t * W.bmin) = 1 - W.bmin := by linarith
    rw [← this]; exact mul_le_mul_of_nonneg_right hbkM hpos.le
  have e3 : (1 - W.bmin - W.M * (1 - 2 * t * W.bmin)) * (1 - 2 * W.amin * W.bmin) =
      W.bmin * (1 - 3 * W.amin + 2 * W.amin ^ 2 * W.bmin) := by
    unfold M; linear_combination (2 * W.bmin * (1 - W.amin * W.bmin)) * ht1
  have hpos2 : 0 < 1 - 2 * W.amin * W.bmin := by nlinarith
  have : 0 < (1 - W.bmin - W.M * (1 - 2 * t * W.bmin)) * (1 - 2 * W.amin * W.bmin) := by
    rw [e3]; positivity
  have := pos_of_mul_pos_left this hpos2.le
  linarith

end CaseB

end Setup

end LetacUnfairDice
