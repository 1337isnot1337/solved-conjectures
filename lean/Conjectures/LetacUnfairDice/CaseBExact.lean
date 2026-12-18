import Conjectures.LetacUnfairDice.CaseB

/-!
# The equality case of the count
-/

namespace LetacUnfairDice

open Finset

set_option linter.unusedSectionVars false

namespace Setup

variable (W : Setup)

section CaseB

variable (hF : W.HasFrac) (hle : W.amin ≤ W.bmin) (hlt : W.amin + W.bmin < 1)
include hF hle hlt

lemma Miss_split : W.Miss.card = (W.Miss.filter (fun x => x.2 ∈ W.N)).card +
    (W.Miss.filter (fun x => x.2 ∉ W.N ∧ W.b x.2 ≠ 1)).card +
    (W.Miss.filter (fun x => W.b x.2 = 1)).card := by
  have h1 := card_filter_add_card_filter_not (s := W.Miss) (fun x => W.b x.2 = 1)
  have h2 := card_filter_add_card_filter_not (s := W.Miss.filter (fun x => ¬ W.b x.2 = 1))
    (fun x => x.2 ∈ W.N)
  rw [filter_filter, filter_filter] at h2
  have e1 : W.Miss.filter (fun x => ¬ W.b x.2 = 1 ∧ x.2 ∈ W.N) =
      W.Miss.filter (fun x => x.2 ∈ W.N) := by
    apply filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨ne_of_lt (W.N_not_unit hF hle hlt h), h⟩
  have e2 : W.Miss.filter (fun x => ¬ W.b x.2 = 1 ∧ x.2 ∉ W.N) =
      W.Miss.filter (fun x => x.2 ∉ W.N ∧ W.b x.2 ≠ 1) := by
    apply filter_congr; intro x _; exact and_comm
  rw [e1, e2] at h2
  omega

/-- The equality case of the first count. -/
theorem caseB_count :
    2 * W.Cc * (1 - W.amin * W.Cc) < 1 ∧
    (∀ i ∈ W.A W.amin, ∀ h ∈ W.B 1, ∃ k ∈ W.J, W.phi i k = h) ∧
    (∀ y ∈ W.A 1 ×ˢ W.N, W.a (W.pt y).1 ≠ W.amin →
      W.b y.2 * (1 - 2 * W.amin * W.bmin) = 1 - (1 + W.amin) * W.bmin) ∧
    (∀ j ∈ W.T, W.b j < W.Cc → W.b j = W.bmin) ∧
    (W.B W.bmin).card = (W.B 1).card := by
  classical
  obtain ⟨ha, ha2, hbC, hCM, hM1, hC2, hMC, hb0⟩ := W.B_ineq hF hle hlt
  set F := W.A W.amin; set G := W.B W.bmin; set U := W.A 1; set V := W.B 1
  have hGL : G ⊆ W.L := by
    intro j hj; obtain ⟨hjT, hjb⟩ := W.mem_B.mp hj; exact W.mem_L.mpr ⟨hjT, by linarith⟩
  -- Step 1: a double image exists
  obtain ⟨-, hQ⟩ := W.PQ_nonempty hF hle
  have hM := (W.M_bounds hF hle).2
  set C0 := (U ×ˢ W.B W.M).image W.pt
  have hC0sub : C0 ⊆ F ×ˢ W.L := by
    intro x hx
    obtain ⟨⟨p, h⟩, hy, rfl⟩ := mem_image.mp hx
    rw [mem_product] at hy
    obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
    have := W.pt_M hF hle hp hh (by rw [hpa, hhb, one_mul])
    rw [mem_product] at this ⊢
    exact ⟨this.1, hGL this.2⟩
  have hC0U : ∀ x ∈ C0, W.a (W.pt x).1 = 1 := by
    intro x hx
    obtain ⟨⟨p, h⟩, hy, rfl⟩ := mem_image.mp hx
    rw [mem_product] at hy
    obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
    rw [W.pt_pt hp hh (by rw [hpa, hhb, one_mul]; exact hM)]
    exact hpa
  have hC0card : 1 ≤ C0.card := by
    obtain ⟨u, hu⟩ := W.U_nonempty hF hle
    obtain ⟨q, hq⟩ := hQ
    exact card_pos.mpr ⟨_, mem_image.mpr ⟨(u, q), mem_product.mpr ⟨hu, hq⟩, rfl⟩⟩
  have hc0 := (W.count4 hF hle hlt C0 hC0sub hC0U).1
  have hsplit := W.Miss_split hF hle hlt
  have hMD := W.card_Miss_eq_Dbl hF hle hlt
  have hDpos : 0 < W.Dbl.card := by omega
  obtain ⟨⟨i0, h0⟩, hx0⟩ := card_pos.mp hDpos
  have hdu := W.dbl_unit hF hle hlt hx0
  have h2C : 2 * W.Cc * (1 - W.amin * W.Cc) < 1 := by
    rw [Dbl, mem_filter, mem_product] at hx0
    obtain ⟨⟨hi, hh⟩, j, hj, k, hk, hjk, h1, h2⟩ := hx0
    obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
    rcases e1 : W.pt (i0, j) with ⟨p, h⟩
    rcases e2 : W.pt (i0, k) with ⟨q, h'⟩
    rw [W.phi_eq e1] at h1; rw [W.phi_eq e2] at h2
    simp only at h1 h2; subst h1; subst h2
    rw [mem_J] at hj hk
    obtain ⟨-, -, -, hform, hbne, -⟩ := W.collision hiS hlt1 hj.1 hk.1 hjk e1 e2
    rw [(W.mem_A.mp hi).2, hdu.2] at hform
    have := f_gt W.amin W.Cc (W.b j) (W.b k) ha.le ha2 (by linarith) hj.2 hk.2
      (W.hb1 j hj.1) (W.hb1 k hk.1) hbne
    linarith
  have h44 : 44 / 125 < W.amin := alg44 W.amin ha (by unfold Cc at h2C; linarith)
  have hM2 : W.M ^ 2 < 1 - W.amin * W.Cc := by
    unfold M Cc; exact algM2 W.amin W.bmin h44 hle (by linarith)
  -- Step 2: low inputs
  set Lo := (F ×ˢ W.L).filter (fun x => W.b (W.phi x.1 x.2) ≠ 1)
  set LoV := (F ×ˢ W.L).filter (fun x => ¬ W.b (W.phi x.1 x.2) ≠ 1)
  have hLoSplit : Lo.card + LoV.card = (F ×ˢ W.L).card := card_filter_add_card_filter_not _
  have hLosub : Lo ⊆ F ×ˢ W.L := filter_subset _ _
  have hLoU : ∀ x ∈ Lo, W.a (W.pt x).1 = 1 := by
    rintro ⟨i, j⟩ hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨hi, hj⟩, hne⟩ := hx
    obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
    obtain ⟨hjT, hjC⟩ := W.mem_L.mp hj
    rcases e : W.pt (i, j) with ⟨p, h⟩
    rw [W.phi_eq e] at hne
    obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hiS hjT (W.lt_one_of_ne hiS hjT hlt1) e
    rw [(W.mem_A.mp hi).2] at hw
    have hbig : W.M ^ 2 < W.a p * W.b h := by
      rw [hw]; have : W.amin * W.b j < W.amin * W.Cc := mul_lt_mul_of_pos_left hjC ha
      linarith
    have hl1 : W.a p * W.b h < 1 := by rw [hw]; have := W.hb0 j hjT; nlinarith
    rcases W.big_prod hF hle hp hh hbig hl1 with h1 | h1
    · exact h1
    · exact absurd h1 hne
  obtain ⟨hcnt, hcnt_eq⟩ := W.count4 hF hle hlt Lo hLosub hLoU
  -- LoV injects into (F × V) \ Dbl
  have hDsub : W.Dbl ⊆ F ×ˢ V := by
    rintro ⟨i, h⟩ hx
    have hdu := W.dbl_unit hF hle hlt hx
    rw [Dbl, mem_filter, mem_product] at hx
    exact mem_product.mpr ⟨hx.1.1, W.mem_B.mpr hdu⟩
  have hLoV : LoV.card ≤ ((F ×ˢ V) \ W.Dbl).card := by
    apply card_le_card_of_injOn (fun x => (x.1, W.phi x.1 x.2))
    · rintro ⟨i, j⟩ hx
      rw [mem_coe, mem_filter, mem_product] at hx
      obtain ⟨⟨hi, hj⟩, hb⟩ := hx
      push Not at hb
      obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
      obtain ⟨hjT, hjC⟩ := W.mem_L.mp hj
      have hφT := (W.mem_J.mp (W.img_high hF hle hlt hi hjT)).1
      rw [mem_coe, mem_sdiff, mem_product]
      refine ⟨⟨hi, W.mem_B.mpr ⟨hφT, hb⟩⟩, ?_⟩
      intro hD
      rw [Dbl, mem_filter, mem_product] at hD
      obtain ⟨-, k, hk, l, hl, hkl, h1, h2⟩ := hD
      dsimp only at h1 h2
      have hjk : j ≠ k := by intro h; rw [h] at hjC; linarith [(W.mem_J.mp hk).2]
      have hjl : j ≠ l := by intro h; rw [h] at hjC; linarith [(W.mem_J.mp hl).2]
      rcases e1 : W.pt (i, j) with ⟨p, h⟩
      rcases e2 : W.pt (i, k) with ⟨q, h'⟩
      rcases e3 : W.pt (i, l) with ⟨r, h''⟩
      rw [W.phi_eq e2, W.phi_eq e1] at h1; rw [W.phi_eq e3, W.phi_eq e1] at h2
      subst h1; subst h2
      exact W.no_three hiS hlt1 hjT (W.mem_J.mp hk).1 (W.mem_J.mp hl).1 hjk hjl hkl e1 e2 e3
    · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' heq
      rw [mem_coe, mem_filter, mem_product] at hx hx'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      subst h1
      by_contra hne
      have hjj : j ≠ j' := by intro h; apply hne; rw [h]
      obtain ⟨⟨hi, hj⟩, hb⟩ := hx
      obtain ⟨⟨-, hj'⟩, -⟩ := hx'
      push Not at hb
      obtain ⟨hiS, hlt1⟩ := W.frac_F hF hle hlt hi
      obtain ⟨hjT, hjC⟩ := W.mem_L.mp hj
      obtain ⟨hjT', hjC'⟩ := W.mem_L.mp hj'
      rcases e1 : W.pt (i, j) with ⟨p, h⟩
      rcases e2 : W.pt (i, j') with ⟨q, h'⟩
      rw [W.phi_eq e1, W.phi_eq e2] at h2; rw [W.phi_eq e1] at hb
      subst h2
      obtain ⟨-, -, -, hform, -, -⟩ := W.collision hiS hlt1 hjT hjT' hjj e1 e2
      rw [(W.mem_A.mp hi).2, hb] at hform
      have := f_lt W.amin W.Cc (W.b j) (W.b j') ha.le ha2 (by unfold Cc; linarith) hjC hjC'
        (W.hb0 j' hjT').le
      linarith
  have hsd := card_sdiff_add_card_eq_card hDsub
  have hGV : V.card ≤ G.card := W.card_V_le_G hF hle
  have hLG := card_le_card hGL
  have hFpos : 0 < F.card := card_pos.mpr (W.F_nonempty hF hle)
  rw [card_product] at hLoSplit hsd
  have hFL : F.card * V.card ≤ F.card * W.L.card := Nat.mul_le_mul_left _ (by omega)
  have hFG : F.card * G.card ≤ F.card * W.L.card := Nat.mul_le_mul_left _ hLG
  have hFVG : F.card * V.card ≤ F.card * G.card := Nat.mul_le_mul_left _ hGV
  have hMV : (W.Miss.filter (fun x => W.b x.2 = 1)).card = 0 := by omega
  have hFLV : F.card * W.L.card = F.card * V.card := by omega
  have hLV : W.L.card = V.card := Nat.eq_of_mul_eq_mul_left hFpos hFLV
  have hFGV : F.card * G.card = F.card * V.card := by omega
  have hGV' : G.card = V.card := Nat.eq_of_mul_eq_mul_left hFpos hFGV
  have hGeqL : G = W.L := eq_of_subset_of_card_le hGL (by rw [hLV, hGV'])
  have hLG' : ∀ j ∈ W.T, W.b j < W.Cc → W.b j = W.bmin := by
    intro j hjT hjC
    have : j ∈ G := by rw [hGeqL]; exact W.mem_L.mpr ⟨hjT, hjC⟩
    exact (W.mem_B.mp this).2
  refine ⟨h2C, ?_, ?_, hLG', hGV'⟩
  · intro i hi h hh
    by_contra hcon
    push Not at hcon
    obtain ⟨hhT, hh1⟩ := W.mem_B.mp hh
    have : (i, h) ∈ W.Miss.filter (fun x => W.b x.2 = 1) := by
      rw [mem_filter, Miss, mem_filter, mem_product]
      exact ⟨⟨⟨hi, W.mem_J.mpr ⟨hhT, by rw [hh1]; unfold Cc; linarith⟩⟩, hcon⟩, hh1⟩
    rw [card_eq_zero] at hMV
    rw [hMV] at this
    exact absurd this (notMem_empty _)
  · intro y hy hya
    have hyR : y ∈ W.Rset := by
      rw [Rset, mem_filter]
      refine ⟨hy, ?_⟩
      intro hF'
      exact hya (W.mem_A.mp (mem_product.mp hF').1).2
    obtain ⟨x, hx, hform⟩ := hcnt_eq (by omega) y hyR hya
    have hxL := (mem_product.mp (hLosub hx)).2
    rw [hLG' x.2 (W.mem_L.mp hxL).1 (W.mem_L.mp hxL).2] at hform
    exact hform

end CaseB

end Setup

end LetacUnfairDice
