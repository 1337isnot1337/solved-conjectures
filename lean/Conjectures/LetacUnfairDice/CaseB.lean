import Conjectures.LetacUnfairDice.Common

/-!
# The case `a + b < 1`: counting missing and repeated images
-/

namespace LetacUnfairDice

open Finset

set_option linter.unusedSectionVars false

lemma f_gt (t c r s : ℝ) (ht : 0 ≤ t) (ht2 : t < 1 / 2) (_hc : 0 < c) (hr : c ≤ r) (hs : c ≤ s)
    (_hr1 : r ≤ 1) (hs1 : s ≤ 1) (hrs : r ≠ s) : 2 * c * (1 - t * c) < r + s - 2 * t * r * s := by
  have e : r + s - 2 * t * r * s - 2 * c * (1 - t * c) =
      (r - c) * (1 - 2 * t * s) + (s - c) * (1 - 2 * t * c) := by ring
  have h1 : 0 < 1 - 2 * t * s := by nlinarith
  have h2 : 0 < 1 - 2 * t * c := by nlinarith
  rcases lt_or_eq_of_le hr with hr' | hr'
  · nlinarith [mul_pos (sub_pos.mpr hr') h1, mul_nonneg (sub_nonneg.mpr hs) h2.le]
  · have hs' : c < s := lt_of_le_of_ne hs (by rw [hr']; exact hrs)
    nlinarith [mul_pos (sub_pos.mpr hs') h2, mul_nonneg (sub_nonneg.mpr hr) h1.le]

lemma f_lt (t c r s : ℝ) (ht : 0 ≤ t) (ht2 : t < 1 / 2) (hc1 : c ≤ 1) (hr : r < c) (hs : s < c)
    (_hs0 : 0 ≤ s) : r + s - 2 * t * r * s < 2 * c * (1 - t * c) := by
  have e : r + s - 2 * t * r * s - 2 * c * (1 - t * c) =
      (r - c) * (1 - 2 * t * s) + (s - c) * (1 - 2 * t * c) := by ring
  have h1 : 0 < 1 - 2 * t * s := by nlinarith
  have h2 : 0 < 1 - 2 * t * c := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hr) h1, mul_pos (sub_pos.mpr hs) h2]

lemma formula6 (a s bk : ℝ) (ha : 0 < a) (ha2 : a < 1 / 2) (hs : a ≤ s) (hs1 : s ≤ 1)
    (h : bk * (1 - 2 * a * s) = 1 - (1 + a) * s) : bk * (1 + a) < 1 := by
  have h1 : 0 < 1 - 2 * a * s := by nlinarith
  have h2 : (1 + a) * (1 - (1 + a) * s) < 1 - 2 * a * s := by nlinarith [mul_pos ha ha]
  have : bk * (1 + a) * (1 - 2 * a * s) < 1 * (1 - 2 * a * s) := by nlinarith
  exact lt_of_mul_lt_mul_right this h1.le

lemma alg44 (a : ℝ) (ha : 0 < a) (h : 2 * (1 - a) * (1 - a * (1 - a)) < 1) : 44 / 125 < a := by
  by_contra hc; push Not at hc
  nlinarith [mul_pos ha ha, sq_nonneg (a - 44 / 125), mul_nonneg ha.le (sub_nonneg.mpr hc)]

lemma algM2 (a b : ℝ) (ha : 44 / 125 < a) (hab : a ≤ b) (hb : b < 1) :
    (1 - a * b) ^ 2 < 1 - a * (1 - a) := by
  have e : 1 - a * (1 - a) - (1 - a * b) ^ 2 = a * (2 * b - a * b ^ 2 - (1 - a)) := by ring
  have ha1 : a < 1 := by linarith
  have h1 : 2 * a - a * a ^ 2 ≤ 2 * b - a * b ^ 2 := by
    have : 0 ≤ (b - a) * (2 - a * (b + a)) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have h2 : 0 < 3 * a - a ^ 3 - 1 := by
    have : 0 < (a - 44 / 125) * (3 - a ^ 2 - 44 / 125 * a - (44 / 125) ^ 2) := by
      apply mul_pos (by linarith); nlinarith
    nlinarith
  have h3 : 0 < 2 * b - a * b ^ 2 - (1 - a) := by nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < a) h3]

lemma count_fib (J : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ x ∈ J, f x ∈ J)
    (h2 : ∀ y ∈ J, (J.filter (f · = y)).card ≤ 2) :
    (J.filter (fun y => (J.filter (f · = y)).card = 0)).card =
      (J.filter (fun y => 2 ≤ (J.filter (f · = y)).card)).card := by
  have hsum : J.card = ∑ y ∈ J, (J.filter (f · = y)).card :=
    card_eq_sum_card_fiberwise (fun x hx => hf x hx)
  have key : ∀ y ∈ J, ((J.filter (f · = y)).card : ℤ) - 1 =
      (if 2 ≤ (J.filter (f · = y)).card then 1 else 0) -
        (if (J.filter (f · = y)).card = 0 then 1 else 0) := by
    intro y hy
    have := h2 y hy
    interval_cases (J.filter (f · = y)).card <;> simp
  have hz : ∑ y ∈ J, (((J.filter (f · = y)).card : ℤ) - 1) = 0 := by
    have : (∑ y ∈ J, ((J.filter (f · = y)).card : ℤ)) = J.card := by exact_mod_cast hsum.symm
    rw [sum_sub_distrib, this]; simp
  rw [sum_congr rfl key, sum_sub_distrib] at hz
  rw [card_filter, card_filter]
  have : (∑ y ∈ J, (if 2 ≤ (J.filter (f · = y)).card then (1 : ℤ) else 0)) =
      ∑ y ∈ J, (if (J.filter (f · = y)).card = 0 then (1 : ℤ) else 0) := by linarith
  exact_mod_cast this.symm

lemma card_prod_filter (F J : Finset ℤ) (P : ℤ → ℤ → Prop) [∀ i j, Decidable (P i j)] :
    ((F ×ˢ J).filter (fun x => P x.1 x.2)).card = ∑ i ∈ F, (J.filter (P i)).card := by
  rw [card_filter, sum_product]
  apply sum_congr rfl; intro i _
  rw [card_filter]

namespace Setup

variable (W : Setup)

/-- The row map. -/
noncomputable def phi (i j : ℤ) : ℤ := (W.pt (i, j)).2
/-- `C = 1 - a`. -/
noncomputable def Cc : ℝ := 1 - W.amin
/-- High labels. -/
noncomputable def J : Finset ℤ := W.T.filter (fun j => W.Cc ≤ W.b j)
/-- Low labels. -/
noncomputable def L : Finset ℤ := W.T.filter (fun j => W.b j < W.Cc)
/-- High labels below `C/M`. -/
noncomputable def N : Finset ℤ := W.T.filter (fun k => W.Cc ≤ W.b k ∧ W.b k * W.M < W.Cc)

lemma phi_eq {i j p h : ℤ} (e : W.pt (i, j) = (p, h)) : W.phi i j = h := by simp [phi, e]

lemma mem_J {j : ℤ} : j ∈ W.J ↔ j ∈ W.T ∧ W.Cc ≤ W.b j := by simp [J]
lemma mem_L {j : ℤ} : j ∈ W.L ↔ j ∈ W.T ∧ W.b j < W.Cc := by simp [L]
lemma mem_N {k : ℤ} : k ∈ W.N ↔ k ∈ W.T ∧ W.Cc ≤ W.b k ∧ W.b k * W.M < W.Cc := by simp [N]

/-- Missing high images in rows of `F`. -/
noncomputable def Miss : Finset (ℤ × ℤ) :=
  (W.A W.amin ×ˢ W.J).filter (fun x => ∀ j ∈ W.J, W.phi x.1 j ≠ x.2)
/-- Double high images in rows of `F`. -/
noncomputable def Dbl : Finset (ℤ × ℤ) :=
  (W.A W.amin ×ˢ W.J).filter
    (fun x => ∃ j ∈ W.J, ∃ k ∈ W.J, j ≠ k ∧ W.phi x.1 j = x.2 ∧ W.phi x.1 k = x.2)
/-- The set `R`. -/
noncomputable def Rset : Finset (ℤ × ℤ) :=
  (W.A 1 ×ˢ W.N).filter (fun y => W.pt y ∉ W.A W.amin ×ˢ W.J)

section CaseB

variable (hF : W.HasFrac) (hle : W.amin ≤ W.bmin) (hlt : W.amin + W.bmin < 1)
include hF hle hlt

lemma B_ineq : 0 < W.amin ∧ W.amin < 1 / 2 ∧ W.bmin < W.Cc ∧ W.Cc < W.M ∧ W.M < 1 ∧
    1 / 2 < W.Cc ∧ W.M ≤ W.Cc * (1 + W.amin) ∧ 0 < W.bmin := by
  obtain ⟨-, ha2, hb1, -⟩ := W.basic_ineq hF hle
  have ha := W.amin_pos; have hb := W.bmin_pos
  have hM1 := (W.M_bounds hF hle).2
  unfold Cc M at *
  refine ⟨ha, ha2, by linarith, by nlinarith, hM1, by linarith, by nlinarith, hb⟩

lemma frac_F {i : ℤ} (hi : i ∈ W.A W.amin) : i ∈ W.S ∧ W.a i < 1 := by
  obtain ⟨hiS, hia⟩ := W.mem_A.mp hi
  obtain ⟨-, ha2, -⟩ := W.B_ineq hF hle hlt
  exact ⟨hiS, by linarith⟩

lemma img_high {i j : ℤ} (hi : i ∈ W.A W.amin) (hj : j ∈ W.T) : W.phi i j ∈ W.J := by
  obtain ⟨hiS, hia⟩ := W.mem_A.mp hi
  obtain ⟨-, hlt1⟩ := W.frac_F hF hle hlt hi
  rcases e : W.pt (i, j) with ⟨p, h⟩
  obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hiS hj (W.lt_one_of_ne hiS hj hlt1) e
  rw [W.phi_eq e, mem_J]
  refine ⟨hh, ?_⟩
  rw [hia] at hw
  have := W.ha1 p hp; have := W.hb0 h hh; have := W.hb1 j hj; have := W.amin_pos
  unfold Cc; nlinarith

lemma fib_le2 {i : ℤ} (hi : i ∈ W.A W.amin) (h : ℤ) :
    (W.J.filter (W.phi i · = h)).card ≤ 2 := by
  obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
  by_contra hc
  push Not at hc
  obtain ⟨j, hj, k, hk, l, hl, hjk, hjl, hkl⟩ := two_lt_card.mp hc
  rw [mem_filter, mem_J] at hj hk hl
  rcases e1 : W.pt (i, j) with ⟨p, h1⟩
  rcases e2 : W.pt (i, k) with ⟨q, h2⟩
  rcases e3 : W.pt (i, l) with ⟨r, h3⟩
  rw [W.phi_eq e1] at hj; rw [W.phi_eq e2] at hk; rw [W.phi_eq e3] at hl
  rw [hj.2] at e1; rw [hk.2] at e2; rw [hl.2] at e3
  exact W.no_three hiS hlt1 hj.1.1 hk.1.1 hl.1.1 hjk hjl hkl e1 e2 e3

lemma card_Miss_eq_Dbl : W.Miss.card = W.Dbl.card := by
  unfold Miss Dbl
  rw [card_prod_filter _ _ (fun i h => ∀ j ∈ W.J, W.phi i j ≠ h),
    card_prod_filter _ _ (fun i h => ∃ j ∈ W.J, ∃ k ∈ W.J, j ≠ k ∧ W.phi i j = h ∧ W.phi i k = h)]
  apply sum_congr rfl
  intro i hi
  have hcount := count_fib W.J (W.phi i) (fun x hx => W.img_high hF hle hlt hi (W.mem_J.mp hx).1)
    (fun y _ => W.fib_le2 hF hle hlt hi y)
  convert hcount using 2
  · apply filter_congr
    intro h _
    rw [card_eq_zero, filter_eq_empty_iff]
  · apply filter_congr
    intro h _
    rw [show (2 ≤ (W.J.filter (W.phi i · = h)).card) ↔ 1 < (W.J.filter (W.phi i · = h)).card
      from Iff.rfl, one_lt_card]
    constructor
    · rintro ⟨j, hj, k, hk, hjk, h1, h2⟩
      exact ⟨j, mem_filter.mpr ⟨hj, h1⟩, k, mem_filter.mpr ⟨hk, h2⟩, hjk⟩
    · rintro ⟨j, hj, k, hk, hjk⟩
      rw [mem_filter] at hj hk
      exact ⟨j, hj.1, k, hk.1, hjk, hj.2, hk.2⟩

lemma two_C_ge_M : W.M < 2 * W.Cc * (1 - W.amin * W.Cc) := by
  obtain ⟨ha, ha2, -, -, -, hC2, hMC, -⟩ := W.B_ineq hF hle hlt
  have : 2 * W.Cc * (1 - W.amin * W.Cc) - W.Cc * (1 + W.amin) = W.Cc ^ 2 * (1 - 2 * W.amin) := by
    unfold Cc; ring
  have : 0 < W.Cc ^ 2 * (1 - 2 * W.amin) := by
    apply mul_pos (pow_pos (by linarith) 2) (by linarith)
  linarith

lemma dbl_unit {i h0 : ℤ} (hx : (i, h0) ∈ W.Dbl) : h0 ∈ W.T ∧ W.b h0 = 1 := by
  rw [Dbl, mem_filter, mem_product] at hx
  obtain ⟨⟨hi, hh⟩, j, hj, k, hk, hjk, h1, h2⟩ := hx
  obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
  obtain ⟨ha, ha2, -, -, -, hC2, -, -⟩ := W.B_ineq hF hle hlt
  rcases e1 : W.pt (i, j) with ⟨p, h⟩
  rcases e2 : W.pt (i, k) with ⟨q, h'⟩
  rw [W.phi_eq e1] at h1; rw [W.phi_eq e2] at h2
  simp only at h1 h2
  subst h1; subst h2
  rw [mem_J] at hj hk
  obtain ⟨-, -, -, hform, hbne, -⟩ := W.collision hiS hlt1 hj.1 hk.1 hjk e1 e2
  rw [(W.mem_A.mp hi).2] at hform
  have hgt := f_gt W.amin W.Cc (W.b j) (W.b k) ha.le ha2 (by linarith) hj.2 hk.2
    (W.hb1 j hj.1) (W.hb1 k hk.1) hbne
  have hM := W.two_C_ge_M hF hle hlt
  have hhT := (W.mem_J.mp hh).1
  refine ⟨hhT, ?_⟩
  by_contra hne
  have := W.frac_b_le_M hF hle hhT (lt_of_le_of_ne (W.hb1 _ hhT) hne)
  linarith

lemma N_unit {i j p h : ℤ} (hi : i ∈ W.A W.amin) (hj : j ∈ W.T) (e : W.pt (i, j) = (p, h))
    (hN : h ∈ W.N) : W.a p = 1 := by
  obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
  obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hiS hj (W.lt_one_of_ne hiS hj hlt1) e
  rw [(W.mem_A.mp hi).2] at hw
  obtain ⟨-, hC, hMlt⟩ := W.mem_N.mp hN
  by_contra hne
  have hpM := W.frac_a_le_M hF hle hp (lt_of_le_of_ne (W.ha1 p hp) hne)
  have := W.hb0 h hh; have := W.hb1 j hj; have := W.amin_pos
  have : W.a p * W.b h ≤ W.M * W.b h := mul_le_mul_of_nonneg_right hpM (W.hb0 h hh).le
  unfold Cc at hC hMlt
  nlinarith

lemma N_not_unit {k : ℤ} (hk : k ∈ W.N) : W.b k < 1 := by
  obtain ⟨hkT, hC, hMlt⟩ := W.mem_N.mp hk
  obtain ⟨-, -, -, hCM, hM1, hC2, -⟩ := W.B_ineq hF hle hlt
  by_contra hc; push Not at hc
  have : W.M ≤ W.b k * W.M := by nlinarith
  linarith

lemma N_sub_J {k : ℤ} (hk : k ∈ W.N) : k ∈ W.J := by
  obtain ⟨hkT, hC, -⟩ := W.mem_N.mp hk; exact W.mem_J.mpr ⟨hkT, hC⟩

lemma R_le : W.Rset.card ≤ (W.Miss.filter (fun x => x.2 ∈ W.N)).card := by
  set F := W.A W.amin; set U := W.A 1
  have hMN : W.Miss.filter (fun x => x.2 ∈ W.N) =
      (F ×ˢ W.N).filter (fun x => ∀ j ∈ W.J, W.phi x.1 j ≠ x.2) := by
    ext ⟨i, h⟩
    simp only [Miss, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hi, -⟩, hne⟩, hN⟩; exact ⟨⟨hi, hN⟩, hne⟩
    · rintro ⟨⟨hi, hN⟩, hne⟩; exact ⟨⟨⟨hi, W.N_sub_J hF hle hlt hN⟩, hne⟩, hN⟩
  rw [hMN]
  have hsplit := card_filter_add_card_filter_not (s := F ×ˢ W.N)
    (fun x => ∀ j ∈ W.J, W.phi x.1 j ≠ x.2)
  have hsub : (F ×ˢ W.N).filter (fun x => ¬ ∀ j ∈ W.J, W.phi x.1 j ≠ x.2) ⊆
      ((U ×ˢ W.N) \ W.Rset).image (fun y => ((W.pt y).1, y.2)) := by
    rintro ⟨i, k⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hi, hk⟩, hhigh⟩ := hx
    push Not at hhigh
    obtain ⟨j, hj, hjk⟩ := hhigh
    obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
    rcases e : W.pt (i, j) with ⟨p, h⟩
    rw [W.phi_eq e] at hjk
    simp only at hjk; subst hjk
    have hjT := (W.mem_J.mp hj).1
    have hp1 := W.N_unit hF hle hlt hi hjT e hk
    obtain ⟨hp, -, -, -, -, -⟩ := W.pt_row hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e
    have hback := W.pt_back hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e
    rw [mem_image]
    refine ⟨(p, h), ?_, by simp [hback]⟩
    rw [mem_sdiff, Rset, mem_filter, mem_product]
    refine ⟨⟨W.mem_A.mpr ⟨hp, hp1⟩, hk⟩, ?_⟩
    rintro ⟨-, hn⟩
    exact hn (by rw [hback]; exact mem_product.mpr ⟨hi, hj⟩)
  have h1 := (card_le_card hsub).trans card_image_le
  have hRsub : W.Rset ⊆ U ×ˢ W.N := filter_subset _ _
  rw [card_sdiff_of_subset hRsub] at h1
  have h2 := card_le_card hRsub
  have h3 : (U ×ˢ W.N).card ≤ (F ×ˢ W.N).card := by
    rw [card_product, card_product]
    exact Nat.mul_le_mul_right _ (W.card_U_le_F hF hle)
  omega

/-- Facts about a low input with unit first partner whose image also has a high input. -/
lemma c3_facts {i j k : ℤ} (hi : i ∈ W.A W.amin) (hj : j ∈ W.L) (hp1 : W.a (W.pt (i, j)).1 = 1)
    (hk : k ∈ W.J) (hkj : W.phi i k = W.phi i j) :
    W.pt ((W.pt (i, j)).1, k) = ((W.pt (i, k)).1, j) ∧ W.Cc ≤ W.a (W.pt (i, k)).1 ∧
    W.b k * (1 - 2 * W.amin * W.b j) = 1 - (1 + W.amin) * W.b j ∧ k ∈ W.N ∧
    (W.pt (i, j)).1 ∈ W.A 1 ∧ (W.pt (i, j)).1 ≠ (W.pt (i, k)).1 ∧
    (W.pt (i, j)).1 - j = i - W.phi i j ∧ (W.pt (i, k)).1 - k = i - W.phi i j := by
  obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
  obtain ⟨ha, ha2, hbC, -, -, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  have hia := (W.mem_A.mp hi).2
  obtain ⟨hjT, hjC⟩ := W.mem_L.mp hj
  obtain ⟨hkT, hkC⟩ := W.mem_J.mp hk
  have hjk : j ≠ k := by rintro rfl; linarith
  rcases e1 : W.pt (i, j) with ⟨p, h⟩
  rcases e2 : W.pt (i, k) with ⟨q, h'⟩
  rw [W.phi_eq e1, W.phi_eq e2] at hkj
  subst hkj
  rw [e1] at hp1; simp only at hp1 ⊢
  obtain ⟨hp, hh, hs1, hw1, -, -⟩ := W.pt_row hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e1
  obtain ⟨hq, -, hs2, hw2, -, -⟩ := W.pt_row hiS hkT (W.lt_one_of_ne hiS hkT hlt1) e2
  obtain ⟨hpq, hpt, -, hform, -, -⟩ := W.collision hiS hlt1 hjT hkT hjk e1 e2
  rw [hp1, one_mul, hia] at hw1
  rw [hia] at hform hw2
  have hbj0 := W.hb0 j hjT; have hbk1 := W.hb1 k hkT; have hbh1 := W.hb1 h' hh
  have hbj1 : W.b j ≤ 1 := W.hb1 j hjT
  have hqC : W.Cc ≤ W.a q := by
    have : W.a q * W.b h' ≤ W.a q := by
      have := W.ha0 q hq; nlinarith
    unfold Cc; nlinarith
  have hformula : W.b k * (1 - 2 * W.amin * W.b j) = 1 - (1 + W.amin) * W.b j := by
    linarith
  have hsa : W.amin ≤ W.b j := le_trans hle (W.bmin_le hjT)
  have h6 := formula6 W.amin (W.b j) (W.b k) ha ha2 hsa hbj1 hformula
  have hkN : k ∈ W.N := by
    rw [mem_N]
    refine ⟨hkT, hkC, ?_⟩
    have hM0 : 0 < W.M := by linarith [(W.M_bounds hF hle).1]
    have hk0 := W.hb0 k hkT
    have : W.b k * W.M ≤ W.b k * (W.Cc * (1 + W.amin)) := mul_le_mul_of_nonneg_left hMC hk0.le
    have hC0 : 0 < W.Cc := by linarith
    nlinarith
  refine ⟨hpt, hqC, hformula, hkN, W.mem_A.mpr ⟨hp, hp1⟩, hpq, ?_, ?_⟩ <;>
    simp only [phi, e1] <;> linarith

/-- The key counting inequality (4) and its equality case. -/
lemma count4 (Cs : Finset (ℤ × ℤ)) (hC : Cs ⊆ W.A W.amin ×ˢ W.L)
    (hU : ∀ x ∈ Cs, W.a (W.pt x).1 = 1) :
    Cs.card ≤ (W.Miss.filter (fun x => x.2 ∈ W.N)).card +
      (W.Miss.filter (fun x => x.2 ∉ W.N ∧ W.b x.2 ≠ 1)).card ∧
    ((W.Miss.filter (fun x => x.2 ∈ W.N)).card +
      (W.Miss.filter (fun x => x.2 ∉ W.N ∧ W.b x.2 ≠ 1)).card ≤ Cs.card →
      ∀ y ∈ W.Rset, W.a (W.pt y).1 ≠ W.amin →
        ∃ x ∈ Cs, W.b y.2 * (1 - 2 * W.amin * W.b x.2) = 1 - (1 + W.amin) * W.b x.2) := by
  classical
  obtain ⟨ha, ha2, hbC, hCM, hM1, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  set hasHi : ℤ × ℤ → Prop := fun x => ∃ k ∈ W.J, W.phi x.1 k = W.phi x.1 x.2
  set pN : ℤ × ℤ → Prop := fun x => W.phi x.1 x.2 ∈ W.N ∨ hasHi x
  set C2 := Cs.filter (fun x => ¬ pN x)
  set C13 := Cs.filter pN
  have hsplit : C13.card + C2.card = Cs.card := card_filter_add_card_filter_not _
  -- basic facts about elements of Cs
  have base : ∀ x ∈ Cs, x.1 ∈ W.A W.amin ∧ x.2 ∈ W.L ∧ x.1 ∈ W.S ∧ x.2 ∈ W.T ∧
      W.a x.1 < 1 ∧ W.b (W.phi x.1 x.2) < 1 ∧ W.phi x.1 x.2 ∈ W.J := by
    intro x hx
    have hx' := mem_product.mp (hC hx)
    obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hx'.1
    have hjT := (W.mem_L.mp hx'.2).1
    have hpx := hU x hx
    rcases e : W.pt (x.1, x.2) with ⟨p, h⟩
    have e' : W.pt x = (p, h) := by simpa using e
    rw [e'] at hpx; simp only at hpx
    obtain ⟨-, hh, -, hw, -, -⟩ := W.pt_row hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e
    rw [hpx, one_mul] at hw
    have := W.prod_pos hiS hjT
    refine ⟨hx'.1, hx'.2, hiS, hjT, hlt1, ?_, W.img_high hF hle hlt hx'.1 hjT⟩
    rw [W.phi_eq e]; linarith
  -- C2 injects into the missing images away from N and V
  have hC2le : C2.card ≤ (W.Miss.filter (fun x => x.2 ∉ W.N ∧ W.b x.2 ≠ 1)).card := by
    apply card_le_card_of_injOn (fun x => (x.1, W.phi x.1 x.2))
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      obtain ⟨hxC, hnp⟩ := hx
      obtain ⟨hi, -, -, -, -, hb1, hJ⟩ := base x hxC
      simp only [pN, not_or, hasHi] at hnp
      push Not at hnp
      rw [mem_coe, mem_filter, Miss, mem_filter, mem_product]
      exact ⟨⟨⟨hi, hJ⟩, hnp.2⟩, hnp.1, ne_of_lt hb1⟩
    · intro x hx x' hx' heq
      rw [mem_coe, mem_filter] at hx hx'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      rcases x with ⟨i, j⟩; rcases x' with ⟨i', j'⟩
      simp only at h1 h2; subst h1
      by_contra hne
      have hjj : j ≠ j' := by intro h; apply hne; rw [h]
      obtain ⟨hi, -, hiS, hjT, hlt1, -, -⟩ := base _ hx.1
      obtain ⟨-, -, -, hjT', -, -, -⟩ := base _ hx'.1
      have hp := hU _ hx.1; have hp' := hU _ hx'.1
      rcases e1 : W.pt (i, j) with ⟨p, h⟩
      rcases e2 : W.pt (i, j') with ⟨q, h'⟩
      rw [W.phi_eq e1, W.phi_eq e2] at h2; subst h2
      rw [e1] at hp; rw [e2] at hp'
      obtain ⟨-, -, -, -, -, hapq⟩ := W.collision hiS hlt1 hjT hjT' hjj e1 e2
      exact hapq (by simp only at hp hp'; rw [hp, hp'])
  -- C13 injects into R
  let kk : ℤ × ℤ → ℤ := fun x => if h : hasHi x then h.choose else 0
  have kk_spec : ∀ x, hasHi x → kk x ∈ W.J ∧ W.phi x.1 (kk x) = W.phi x.1 x.2 := by
    intro x hx
    simp only [kk, hx, dite_true]
    exact hx.choose_spec
  let g : ℤ × ℤ → ℤ × ℤ := fun x => if W.phi x.1 x.2 ∈ W.N then W.pt x else ((W.pt x).1, kk x)
  have g3 : ∀ x ∈ Cs, W.phi x.1 x.2 ∉ W.N → hasHi x →
      g x = ((W.pt x).1, kk x) ∧ W.pt ((W.pt x).1, kk x) = ((W.pt (x.1, kk x)).1, x.2) ∧
      W.Cc ≤ W.a (W.pt (x.1, kk x)).1 ∧
      W.b (kk x) * (1 - 2 * W.amin * W.b x.2) = 1 - (1 + W.amin) * W.b x.2 ∧ kk x ∈ W.N ∧
      (W.pt x).1 ∈ W.A 1 ∧ (W.pt x).1 ≠ (W.pt (x.1, kk x)).1 ∧
      (W.pt x).1 - x.2 = x.1 - W.phi x.1 x.2 ∧ (W.pt (x.1, kk x)).1 - kk x = x.1 - W.phi x.1 x.2 := by
    intro x hx hN hH
    obtain ⟨hi, hj, -⟩ := base x hx
    obtain ⟨hk, hkj⟩ := kk_spec x hH
    have hp := hU x hx
    have := W.c3_facts hF hle hlt hi hj (by simpa using hp) hk hkj
    simp only [Prod.mk.eta] at this
    exact ⟨by simp only [g, hN, ite_false], this⟩
  have g1 : ∀ x ∈ Cs, W.phi x.1 x.2 ∈ W.N → g x = W.pt x ∧ W.pt (W.pt x) = x := by
    intro x hx hN
    obtain ⟨-, -, hiS, hjT, hlt1, -⟩ := base x hx
    refine ⟨by simp only [g, hN, ite_true], ?_⟩
    have := W.pt_pt hiS hjT (W.lt_one_of_ne hiS hjT hlt1)
    simpa using this
  have hgR : ∀ x ∈ C13, g x ∈ W.Rset := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxC, hpN⟩ := hx
    obtain ⟨hi, hj, hiS, hjT, hlt1, hb1, hJ⟩ := base x hxC
    by_cases hN : W.phi x.1 x.2 ∈ W.N
    · obtain ⟨hg, hpp⟩ := g1 x hxC hN
      rw [hg, Rset, mem_filter, mem_product]
      have hp := hU x hxC
      rcases e : W.pt (x.1, x.2) with ⟨p, h⟩
      have e' : W.pt x = (p, h) := by simpa using e
      obtain ⟨hp', hh, -, -, -, -⟩ := W.pt_row hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e
      rw [e'] at hp hpp
      have hhN : h ∈ W.N := by rw [W.phi_eq e] at hN; exact hN
      refine ⟨⟨W.mem_A.mpr ⟨hp', hp⟩, hhN⟩, ?_⟩
      rw [hpp, mem_product]
      rintro ⟨-, hjJ⟩
      have := (W.mem_L.mp hj).2; have := (W.mem_J.mp hjJ).2; linarith
    · have hH : hasHi x := by
        rcases hpN with h | h
        · exact absurd h hN
        · exact h
      obtain ⟨hg, hpt, hqC, -, hkN, hpU, -⟩ := g3 x hxC hN hH
      rw [hg, Rset, mem_filter, mem_product, hpt, mem_product]
      refine ⟨⟨hpU, hkN⟩, ?_⟩
      rintro ⟨hqF, -⟩
      have := (W.mem_A.mp hqF).2
      linarith
  have hginj : Set.InjOn g C13 := by
    intro x hx x' hx' heq
    rw [mem_coe, mem_filter] at hx hx'
    obtain ⟨hxC, hpN⟩ := hx
    obtain ⟨hxC', hpN'⟩ := hx'
    obtain ⟨hi, hj, hiS, hjT, hlt1, -⟩ := base x hxC
    obtain ⟨hi', hj', hiS', hjT', hlt1', -⟩ := base x' hxC'
    have hiA := (W.mem_A.mp hi).2; have hiA' := (W.mem_A.mp hi').2
    by_cases hN : W.phi x.1 x.2 ∈ W.N <;> by_cases hN' : W.phi x'.1 x'.2 ∈ W.N
    · obtain ⟨hg, hpp⟩ := g1 x hxC hN
      obtain ⟨hg', hpp'⟩ := g1 x' hxC' hN'
      rw [hg, hg'] at heq
      calc x = W.pt (W.pt x) := hpp.symm
        _ = W.pt (W.pt x') := by rw [heq]
        _ = x' := hpp'
    · exfalso
      have hH' : hasHi x' := hpN'.resolve_left hN'
      obtain ⟨hg, hpp⟩ := g1 x hxC hN
      obtain ⟨hg', hpt', hqC', -⟩ := g3 x' hxC' hN' hH'
      rw [hg, hg'] at heq
      rw [heq, hpt'] at hpp
      rw [← hpp] at hiA
      simp only at hiA
      linarith
    · exfalso
      have hH : hasHi x := hpN.resolve_left hN
      obtain ⟨hg, hpt, hqC, -⟩ := g3 x hxC hN hH
      obtain ⟨hg', hpp'⟩ := g1 x' hxC' hN'
      rw [hg, hg'] at heq
      rw [← heq, hpt] at hpp'
      rw [← hpp'] at hiA'
      simp only at hiA'
      linarith
    · have hH : hasHi x := hpN.resolve_left hN
      have hH' : hasHi x' := hpN'.resolve_left hN'
      obtain ⟨hg, hpt, hqC, -, hkN, hpU, hpq, d1, d2⟩ := g3 x hxC hN hH
      obtain ⟨hg', hpt', hqC', -, hkN', hpU', hpq', d1', d2'⟩ := g3 x' hxC' hN' hH'
      rw [hg, hg'] at heq
      have heq2 := congrArg W.pt heq
      rw [hpt, hpt'] at heq2
      simp only [Prod.mk.injEq] at heq heq2
      obtain ⟨hp_eq, hk_eq⟩ := heq
      obtain ⟨hq_eq, hj_eq⟩ := heq2
      -- set up names
      rcases x with ⟨i, j⟩; rcases x' with ⟨i', j'⟩
      simp only at *
      subst hj_eq
      by_contra hne
      have hii : i ≠ i' := by intro h; apply hne; rw [h]
      have hpU1 := (W.mem_A.mp hpU).2
      obtain ⟨hp1S, -⟩ := W.mem_A.mp hpU
      have hkT := (W.mem_J.mp (kk_spec _ hH).1).1
      rcases e1 : W.pt (i, j) with ⟨p, h⟩
      rcases e1' : W.pt (i', j) with ⟨p', h'⟩
      rcases e2 : W.pt (i, kk (i, j)) with ⟨q, hq⟩
      rw [e1] at hp_eq hpU1 hp1S d1 hpq; rw [e1'] at hp_eq d1'
      rw [e2] at hq_eq hqC d2 hpq
      simp only at hp_eq hpU1 hp1S d1 hpq hq_eq hqC d2 d1'
      subst hp_eq
      rw [W.phi_eq e1] at d1 d2; rw [W.phi_eq e1'] at d1'
      obtain ⟨-, hhT, -, -, -, -⟩ := W.pt_row hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e1
      obtain ⟨-, hhT', -, -, -, -⟩ := W.pt_row hiS' hjT (W.lt_one_of_ne hiS' hjT hlt1') e1'
      obtain ⟨hqS, -, -, -, -, -⟩ :=
        W.pt_row hiS hkT (W.lt_one_of_ne hiS hkT hlt1) e2
      have hip : i ≠ p := by intro h; rw [h] at hiA; linarith
      have hip' : i' ≠ p := by intro h; rw [h] at hiA'; linarith
      have hiq : i ≠ q := by intro h; rw [h] at hiA; linarith
      have hiq' : i' ≠ q := by intro h; rw [h] at hiA'; linarith
      exact W.four_diff hiS hiS' hp1S hqS hhT hhT' hjT hkT hii hip hiq hip' hiq' hpq
        (by linarith) (by linarith) (by linarith)
  have hC13le : C13.card ≤ W.Rset.card := card_le_card_of_injOn g hgR hginj
  have hR := W.R_le hF hle hlt
  refine ⟨by omega, ?_⟩
  intro heq y hy hya
  have himg : C13.image g = W.Rset := by
    apply eq_of_subset_of_card_le
    · intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact hgR x hx
    · rw [card_image_of_injOn hginj]; omega
  rw [← himg, mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [mem_filter] at hx
  obtain ⟨hxC, hpN⟩ := hx
  by_cases hN : W.phi x.1 x.2 ∈ W.N
  · exfalso
    obtain ⟨hg, hpp⟩ := g1 x hxC hN
    rw [hg, hpp] at hya
    obtain ⟨hi, -⟩ := base x hxC
    exact hya (W.mem_A.mp hi).2
  · have hH : hasHi x := hpN.resolve_left hN
    obtain ⟨hg, -, -, hform, -⟩ := g3 x hxC hN hH
    refine ⟨x, hxC, ?_⟩
    rw [hg]
    exact hform

end CaseB

end Setup

end LetacUnfairDice
