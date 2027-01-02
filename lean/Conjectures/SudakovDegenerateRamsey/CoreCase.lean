import Conjectures.SudakovDegenerateRamsey.Outer

/-!
# Targets with a vertex of large degree

The core contains the vertices of large degree and the vertices that remain after the prepared
layers. It is embedded by the core lemma, or in a clean family. The rest of the target follows.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*}

/-- Induced subgraphs of `d`-degenerate graphs are `d`-degenerate. -/
lemma DegenerateLE.induce {H : SimpleGraph W} {d : ℕ} (hH : DegenerateLE H d) (C : Finset W) :
    DegenerateLE (H.comap (Subtype.val : C → W)) d := by
  intro K hK
  let f : H.comap (Subtype.val : C → W) →g H := ⟨Subtype.val, fun h => h⟩
  obtain ⟨v, hv, hd⟩ := hH (K.map f) (by
    obtain ⟨x, hx⟩ := hK; exact ⟨x, ⟨x, hx, rfl⟩⟩)
  obtain ⟨x, hx, rfl⟩ := hv
  refine ⟨x, hx, le_trans ?_ hd⟩
  have h1 : (K.map f).neighborSet (f x) = Subtype.val '' K.neighborSet x := by
    ext w
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have : a = x := Subtype.ext ha
      subst this
      exact ⟨b, hab, hb⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨x, b, hb, rfl, rfl⟩
  rw [h1, Set.ncard_image_of_injective _ Subtype.val_injective]

variable [Fintype V] [Fintype W]

/-- Few vertices have large degree. -/
lemma card_high_le {H : SimpleGraph W} {d : ℕ} (hH : DegenerateLE H d) (M : ℕ) :
    M * #{v | M < #(nb H v univ)} ≤ 2 * d * Fintype.card W := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  calc _ ≤ ∑ v with M < #(nb H v univ), #(nb H v univ) :=
        sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ degsum H univ := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := by rw [← card_univ]; exact degsum_le hH univ

/-- The total score of a good outcome. -/
lemma outcome_bound {d R Y : ℕ} (hd : 1 ≤ d) (hR : 10 ^ 6 * d ^ 2 ≤ R) (hY : 15000 * (d * R) ≤ Y) :
    (8 * d + 1) * ((((1 / 2 : ℝ) ^ R) ^ (102 * d))⁻¹ *
      √(2 * (((1 / 2) ^ R) ^ (15000 * d) + (1 / 2) ^ Y))) ≤ (1 / 2) ^ (7300 * (d * R)) := by
  have hdR : R ≤ d * R := Nat.le_mul_of_pos_left _ hd
  have h1 : √(2 * (((1 / 2 : ℝ) ^ R) ^ (15000 * d) + (1 / 2) ^ Y)) ≤
      2 * (1 / 2) ^ (7500 * (d * R)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← pow_mul, show R * (15000 * d) = 15000 * (d * R) by ring, mul_pow, ← pow_mul,
      show 7500 * (d * R) * 2 = 15000 * (d * R) by ring]
    linarith [half_le hY]
  have h2 : (((1 / 2 : ℝ) ^ R) ^ (102 * d))⁻¹ = 2 ^ (102 * (d * R)) := by
    rw [← pow_mul, show R * (102 * d) = 102 * (d * R) by ring, one_div, inv_pow, inv_inv]
  have h3 : ((8 : ℝ) * d + 1) * 2 ≤ 2 ^ (d * R) := by
    have h4 : (8 * d + 1) * 2 ≤ R := by nlinarith
    have h5 : R < 2 ^ (d * R) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) hdR)
    exact_mod_cast h4.trans h5.le
  rw [h2]
  calc _ ≤ ((8 : ℝ) * d + 1) * (2 ^ (102 * (d * R)) * (2 * (1 / 2) ^ (7500 * (d * R)))) := by gcongr
    _ = ((8 : ℝ) * d + 1) * 2 * (2 ^ (102 * (d * R)) * (1 / 2) ^ (7500 * (d * R))) := by ring
    _ ≤ 2 ^ (d * R) * (2 ^ (102 * (d * R)) * (1 / 2) ^ (7500 * (d * R))) := by gcongr
    _ ≤ 2 ^ (d * R) * (2 ^ (102 * (d * R)) *
          (1 / 2) ^ (7300 * (d * R) + d * R + 102 * (d * R))) := by
        have := half_le (show 7300 * (d * R) + d * R + 102 * (d * R) ≤ 7500 * (d * R) by omega)
        gcongr
    _ = ((1 / 2) ^ (102 * (d * R)) * 2 ^ (102 * (d * R))) * ((1 / 2) ^ (d * R) * 2 ^ (d * R)) *
          (1 / 2) ^ (7300 * (d * R)) := by rw [pow_add, pow_add]; ring
    _ = _ := by rw [half_mul_two, half_mul_two]; ring

set_option maxHeartbeats 1000000 in
-- The core embedding and its numerical conditions are assembled here.
/-- **Targets with a vertex of degree more than `2^(300R)`.** -/
theorem embeds_core {H : SimpleGraph W} {d h t g b Y k R : ℕ} (hH : DegenerateLE H d)
    (hp : ParamsC d h t g b Y k R) (hhigh : ∃ v, 2 ^ (300 * R) < #(nb H v univ))
    (G : SimpleGraph V) (hV : Fintype.card V = Fintype.card W * 2 ^ (200 * t * h)) :
    ∃ c, ∃ φ : W → V, Function.Injective φ ∧ ∀ v w, H.Adj v w → (hue G c).Adj (φ v) (φ w) := by
  obtain ⟨hgrp, hh, ht, hTd, hE, hR, hY, hloss, hk⟩ := id hp
  have hg := hgrp.hg
  have hd := hgrp.hd
  have ht1 := hgrp.ht1
  set n := Fintype.card W
  set L := groupLoss t h with hLdef
  have hL : L ≤ 46 * (t * h) := groupLoss_le ht1 hh
  have hth : 1 ≤ t * h := Nat.mul_pos ht1 hh
  have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
  have hRd : 10 ^ 6 * d ≤ R := by omega
  obtain ⟨x₀, hx₀⟩ := hhigh
  have hn : 2 ^ (300 * R) ≤ n := hx₀.le.trans (card_le_univ _)
  have hnR : (2 : ℝ) ^ (300 * R) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ (by norm_num)).trans hnR
  set N : ℝ := ((#(univ : Finset V) : ℕ) : ℝ) with hNdef
  have hNr : N = n * 2 ^ (200 * (t * h)) := by
    rw [hNdef, card_univ, hV]; push_cast; rw [mul_assoc]
  have hnN : (n : ℝ) ≤ N := by
    rw [hNr]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  obtain ⟨r, r1, r2, -, r4⟩ := exists_layers hH hd (t := t) (K := 8 * n) (Δ := n)
    (fun v => card_le_univ _) ht (by
      calc 8 * n ≤ 2 ^ (8 * n) := Nat.lt_two_pow_self.le
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ ht1))
  obtain ⟨col, hcol⟩ := exists_proper hH
  obtain ⟨k', hk', B, U, S, F, -, hP, hor⟩ := exists_prepared G hgrp (X := univ) hh k
    (le_trans (two_pow_mono (show L * k + L + 1 ≤ 300 * R by omega)) (hnR.trans hnN))
  have hFN : N ≤ 2 ^ R * #F := hP.F_card.trans (by
    have : groupLoss t h * k' ≤ L * k := Nat.mul_le_mul_left _ hk'
    exact mul_le_mul_of_nonneg_right (two_pow_mono (by omega)) (by positivity))
  have hnF : (n : ℝ) ≤ 2 ^ R * #F := hnN.trans hFN
  have hFbig : (2 : ℝ) ^ (299 * R) ≤ #F := by
    have h1 : (2 : ℝ) ^ R * 2 ^ (299 * R) ≤ 2 ^ R * #F := by
      rw [← pow_add, show R + 299 * R = 300 * R by ring]; exact hnR.trans hnF
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hFne : F.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < #F := lt_of_lt_of_le (by positivity) hFbig
    exact_mod_cast this)
  -- the core
  let Hi : Finset W := {v | 2 ^ (300 * R) < #(nb H v univ)}
  let S₀ : Finset W := ({v | k' * g ≤ r v} : Finset W) ∪ Hi
  obtain ⟨C, c1, -, c3, c4⟩ := exists_closure H d (R := univ) (S := S₀) (k := #S₀)
    (subset_univ _) (Nat.le_add_left _ _)
  have hCcard : #C ≤ 2 * #{v | k' * g ≤ r v} + 2 * #Hi := by
    have h1 := card_closure_le hH hd c3
    have h2 : #S₀ ≤ _ := card_union_le _ _
    omega
  have hCr : ∀ v, v ∉ C → r v < k' * g := fun v hv => by
    by_contra h
    exact hv (c1 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩)))
  have hCdeg : ∀ v, v ∉ C → #(nb H v univ) ≤ 2 ^ (300 * R) := fun v hv => by
    by_contra h
    exact hv (c1 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, not_le.mp h⟩)))
  have hCcl : ∀ v, v ∉ C → #(nb H v C) < 4 * d := fun v hv => c4 v (mem_univ v) hv
  have hx₀C : x₀ ∈ C := c1 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx₀⟩))
  have : Nonempty C := ⟨⟨x₀, hx₀C⟩⟩
  have hHi : (#Hi : ℝ) ≤ (1 / 2) ^ (298 * R) * #F := by
    have h1 := card_high_le hH (2 ^ (300 * R))
    have h2 : 2 * d ≤ 2 ^ R := (show 2 * d ≤ R by omega).trans Nat.lt_two_pow_self.le
    have h3 : (2 : ℝ) ^ (300 * R) * #Hi ≤ 2 ^ R * n := by
      have h4 := h1.trans (Nat.mul_le_mul_right n h2)
      exact_mod_cast h4
    have h4 : (2 : ℝ) ^ (300 * R) * #Hi ≤ 2 ^ R * (2 ^ R * #F) := h3.trans (by gcongr)
    refine le_half_mul ?_
    have h5 : (2 : ℝ) ^ (2 * R) * (#Hi * 2 ^ (298 * R)) ≤ 2 ^ (2 * R) * #F := by
      calc _ = (2 : ℝ) ^ (2 * R) * 2 ^ (298 * R) * #Hi := by ring
        _ = 2 ^ (300 * R) * #Hi := by rw [← pow_add]; congr 2; ring
        _ ≤ 2 ^ R * (2 ^ R * #F) := h4
        _ = _ := by rw [← mul_assoc, ← pow_add]; congr 2; ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  let HC := H.comap (Subtype.val : C → W)
  have hHC : DegenerateLE HC d := DegenerateLE.induce hH C
  have hcolC : ∀ x y : C, HC.Adj x y → col x ≠ col y := fun x y h => hcol _ _ h
  have hιC : (Fintype.card C : ℝ) ≤ 2 * #{v | k' * g ≤ r v} + 2 * #Hi := by
    rw [Fintype.card_coe]; exact_mod_cast hCcard
  have hξ : (0 : ℝ) < (1 / 2) ^ R := by positivity
  have hcore : ∃ c, ∃ A : Fin (d + 1) → Finset V,
      HostSets (hue G c) F A ((1 / 2) ^ R) d (15000 * d) ∧
      Nonempty (CoreLaw (hue G c) HC (fun x : C => col x) F A ((1 / 2) ^ R) d) := by
    rcases hor with rfl | ⟨c, A, hA1, hA2⟩
    · refine core_lemma G hd (by omega) (by omega) hξ (half_le ?_) ?_ hHC hcolC ?_
      · calc 20 * (d + 1) * (15000 * d) ≤ 20 * (2 * d) * (15000 * d) := by gcongr; omega
          _ = 600000 * d ^ 2 := by ring
          _ ≤ _ := by omega
      · rw [← pow_mul]
        calc (1 : ℝ) = (1 / 2) ^ (R * 198) * 2 ^ (R * 198) := (half_mul_two _).symm
          _ ≤ (1 / 2) ^ (R * 198) * #F := by
            have := (two_pow_mono (show R * 198 ≤ 299 * R by omega)).trans hFbig
            gcongr
      · have h1 : (#{v | k' * g ≤ r v} : ℝ) ≤ (1 / 2) ^ (298 * R) * #F := by
          refine le_half_mul ?_
          have h2 := r4 (k' * g)
          have h3 : 2 ^ (300 * R) * #{v | k' * g ≤ r v} ≤ 2 * n :=
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
              (by rw [mul_assoc]; exact hk))).trans h2
          have h4 : (2 : ℝ) ^ (300 * R) * #{v | k' * g ≤ r v} ≤ 2 * n := by exact_mod_cast h3
          have h5 : (2 : ℝ) ≤ 2 ^ R := by
            calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
              _ ≤ _ := two_pow_mono (by omega)
          have h6 : (2 : ℝ) ^ (2 * R) * (#{v | k' * g ≤ r v} * 2 ^ (298 * R)) ≤
              2 ^ (2 * R) * #F := by
            calc _ = (2 : ℝ) ^ (2 * R) * 2 ^ (298 * R) * #{v | k' * g ≤ r v} := by ring
              _ = 2 ^ (300 * R) * #{v | k' * g ≤ r v} := by rw [← pow_add]; congr 2; ring
              _ ≤ 2 * n := h4
              _ ≤ 2 ^ R * (2 ^ R * #F) := by gcongr
              _ = _ := by rw [← mul_assoc, ← pow_add]; congr 2; ring
          exact le_of_mul_le_mul_left h6 (by positivity)
        rw [← pow_mul]
        calc (Fintype.card C : ℝ) ≤ 4 * ((1 / 2) ^ (298 * R) * #F) := by linarith
          _ ≤ 4 * ((1 / 2) ^ (R * 198 + 2) * #F) := by
            have := half_le (show R * 198 + 2 ≤ 298 * R by omega)
            gcongr
          _ = _ := by rw [pow_add]; ring
    · have hcL : cutLoss (2 * t) h + 2 * t = L := rfl
      have ht5 : 5 ≤ t := by
        by_contra h
        have h1 : 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hcut : cutLoss (2 * t) h = 40 * (t * h) + 2 * h := by unfold cutLoss; ring
      have hht : 5 * h ≤ t * h := Nat.mul_le_mul_right _ ht5
      refine ⟨c, A, hA1.exists_core_law hd hgrp.hdh (a := cutLoss (2 * t) h + 1) (by omega) hA2 ?_ ?_
        hHC hcolC ?_ hξ (half_le (by omega))⟩
      · have := (two_pow_mono (show 32 * (cutLoss (2 * t) h + 1) ≤ 299 * R by omega)).trans hFbig
        exact_mod_cast this
      · have := (two_pow_mono (show 100 * (d + 1 + d) ≤ 299 * R by omega)).trans hFbig
        exact_mod_cast this
      · have h1 := remaining_le r4 hE hL hth hNr.ge (i := k') (j := k' * g) (m := #F) le_rfl
          (hP.F_card.trans (mul_le_mul_of_nonneg_right (two_pow_mono (Nat.le_add_right _ _))
            (by positivity)))
        have h2 : (#{v | k' * g ≤ r v} : ℝ) ≤
            (1 / 2) ^ (2 * (cutLoss (2 * t) h + 1) + (h + 15)) * #F :=
          h1.trans (mul_le_mul_of_nonneg_right (half_le (by omega)) (by positivity))
        have h3 : (#Hi : ℝ) ≤ (1 / 2) ^ (2 * (cutLoss (2 * t) h + 1) + (h + 15)) * #F :=
          hHi.trans (mul_le_mul_of_nonneg_right (half_le (by omega)) (by positivity))
        calc _ ≤ 8192 * 2 ^ h * (4 * ((1 / 2 : ℝ) ^ (2 * (cutLoss (2 * t) h + 1) + (h + 15)) * #F)) := by
              gcongr; linarith
          _ = ((1 / 2) ^ h * 2 ^ h) * ((1 / 2 : ℝ) ^ (2 * (cutLoss (2 * t) h + 1)) * #F) := by
              rw [pow_add, pow_add _ h 15]; ring
          _ = _ := by rw [half_mul_two, one_mul]
  obtain ⟨c, A, hA, ⟨law⟩⟩ := hcore
  refine ⟨c, ?_⟩
  have hdiv : ∀ {j}, j < k' * g → j / g < k' := fun hj => (Nat.div_lt_iff_lt_mul hg).mpr hj
  have hθ : (0 : ℝ) ≤ ((1 / 2) ^ R) ^ 2 * #F := by positivity
  have hsub : ∀ T : Finset V, (#T : ℝ) ≤ N := fun T => by
    rw [hNdef]; exact_mod_cast card_le_card (subset_univ T)
  obtain ⟨a, ha, hscore⟩ := law.exists_outcome (S := univ)
    (e := 2 * (((1 / 2) ^ R) ^ (15000 * d) + (1 / 2) ^ Y)) hξ
    (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (subset_univ F) hFne (by
      calc (1 / 2 : ℝ) ^ R * N ≤ (1 / 2) ^ R * (2 ^ R * #F) := by gcongr
        _ = _ := by rw [← mul_assoc, half_mul_two, one_mul]) Cᶜ
    (fun v => (nb H v C).subtype (· ∈ C)) (fun v hv => by
      rw [card_subtype]
      exact (card_le_card (filter_subset _ _)).trans (hCcl v (mem_compl.mp hv)).le)
    (fun v => risk (hue G c) (others A (col v)) (A (col v)) (lay U g (r v)) (lay B g (r v))
      (((1 / 2) ^ R) ^ 2 * #F) ((1 / 2) ^ (2 * t)) (64 * d))
    (fun v _ Y => risk_nonneg hθ _ Y) (fun v hv r' hr' => by
      have hj := hCr v (mem_compl.mp hv)
      have h1 := (hA (col v)).2.2 r' hr'
      refine sum_risk_sq_le (D := 12 * d) hr' hd h1.1 (h1.2.trans ?_) fun r'' hr'' => ?_
      · gcongr; exact subset_univ F
      · refine (hP.few _ (hdiv hj) _ (Nat.mod_lt _ hg) c r'' hr'').trans ?_
        gcongr; exact subset_univ _)
  have hVne : (univ : Finset V).Nonempty := hFne.mono (subset_univ _)
  let φ₀ : W → V := fun w => if hw : w ∈ C then law.ψ a ⟨w, hw⟩ else hVne.choose
  have hφ : ∀ w (hw : w ∈ C), φ₀ w = law.ψ a ⟨w, hw⟩ := fun w hw => dite_eq_left hw
  have himg : ∀ v, ((nb H v C).subtype (· ∈ C)).image (law.ψ a) = (nb H v C).image φ₀ := by
    intro v; ext x
    simp only [mem_image, mem_subtype]
    constructor
    · rintro ⟨⟨w, hw⟩, h1, rfl⟩; exact ⟨w, h1, hφ w hw⟩
    · rintro ⟨w, h1, rfl⟩
      have hw : w ∈ C := (mem_nb.mp h1).1
      exact ⟨⟨w, hw⟩, h1, (hφ w hw).symm⟩
  refine embeds_outer hH hp hn hNr.ge hk' r1 r2 r4 hP hCr hCdeg hCcl hcol hA (φ₀ := φ₀)
    (fun v hv w hw hvw => ?_) (fun v hv => ?_) (fun v hv w hw hvw => ?_)
    (Rs := law.R a) (law.R_sub a) (fun v hv i => ?_) (law.R_ge a ha) ?_
  · rw [hφ v hv, hφ w hw] at hvw
    exact congrArg Subtype.val (law.inj a ha hvw)
  · rw [hφ v hv]; exact law.mem a ha ⟨v, hv⟩
  · rw [hφ v hv, hφ w hw]; exact law.adj a ha _ _ hvw
  · rw [hφ v hv]; exact law.notMem_R a ha _ i
  · have h1 : (#(Cᶜ : Finset W) : ℝ) ≤ n := by exact_mod_cast card_le_univ _
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (hscore.trans ?_)
    · rw [outerScore, himg]
    · have h2 := outcome_bound hd hR hY
      refine mul_le_mul h1 h2 (by positivity) (by positivity)

end

end SudakovDegenerateRamsey
