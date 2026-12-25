-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeMeylenderThalmaierTruncatedSquare.Proof_strict_universal_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeMeylenderThalmaierTruncatedSquare

open Prove2MeMeylenderThalmaierTruncatedSquare

open scoped BigOperators

namespace Prove2MeMeylenderThalmaierTruncatedSquare.Proof_strict_universal_bound

lemma comb (S : Finset (ℤ×ℤ)) (hne : S.Nonempty)
    (hrow : ∀ i i' k j, (i,j) ∈ S → (i',j) ∈ S → i ≤ k → k ≤ i' → (k,j) ∈ S)
    (hcell : ∀ i j, (i,j) ∈ S → (i+1,j) ∈ S → (i,j+1) ∈ S → (i+1,j+1) ∈ S → False) :
    1 + (S.filter fun g=>(g.1+1,g.2) ∈ S).card + (S.filter fun g=>(g.1,g.2+1) ∈ S).card ≤ S.card := by
  classical
  have h1 : (S.image Prod.snd).card ≤ (S.filter fun g => ¬ (g.1+1,g.2) ∈ S).card := by
    have : S.image Prod.snd ⊆ (S.filter fun g => ¬ (g.1+1,g.2) ∈ S).image Prod.snd := by
      intro j hj
      rw [Finset.mem_image] at hj ⊢
      obtain ⟨g, hg, rfl⟩ := hj
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (S.filter fun x => x.2 = g.2) Prod.fst ⟨g, by simp [hg]⟩
      rw [Finset.mem_filter] at hm
      refine ⟨m, ?_, hm.2⟩
      rw [Finset.mem_filter]
      refine ⟨hm.1, fun h => ?_⟩
      have := hmax (m.1+1, m.2) (by rw [Finset.mem_filter]; exact ⟨h, hm.2⟩)
      simp at this
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have h2 : (S.filter fun g=>(g.1,g.2+1) ∈ S).card + 1 ≤ (S.image Prod.snd).card := by
    have hne' : (S.image Prod.snd).Nonempty := hne.image _
    have hM := Finset.max'_mem _ hne'
    rw [← Finset.card_erase_add_one hM]
    apply Nat.add_le_add_right
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro g hg
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun h => ?_, Finset.mem_image_of_mem _ hg.1⟩
      have := Finset.le_max' (S.image Prod.snd) (g.2+1) (Finset.mem_image.2 ⟨_, hg.2, rfl⟩)
      omega
    · have key : ∀ i i' j, i < i' → (i,j) ∈ S → (i,j+1) ∈ S → (i',j) ∈ S → (i',j+1) ∈ S → False := by
        intro i i' j h a b c d
        exact hcell i j a (hrow i i' _ _ a c (by omega) (by omega)) b (hrow i i' _ _ b d (by omega) (by omega))
      rintro ⟨i,j⟩ hg ⟨i',j'⟩ hg' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hg hg' h
      subst h
      rcases lt_trichotomy i i' with h | h | h
      · exact (key _ _ _ h hg.1 hg.2 hg'.1 hg'.2).elim
      · rw [h]
      · exact (key _ _ _ h hg'.1 hg'.2 hg.1 hg.2).elim
  have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun g : ℤ×ℤ =>(g.1+1,g.2) ∈ S)
  omega

lemma btwn {r s n : ℝ} (h : (r ≤ n ∧ n ≤ s) ∨ (s ≤ n ∧ n ≤ r)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*r+t*s=n := by
  by_cases e : s = r
  · subst e; exact ⟨0, le_rfl, zero_le_one, by rcases h with h|h <;> linarith⟩
  · have e' : s - r ≠ 0 := sub_ne_zero.2 e
    refine ⟨(n-r)/(s-r), ?_, ?_, by field_simp; ring⟩
    · rcases h with h|h
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases h with h|h
      · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm e'))]; linarith
      · rw [div_le_one_of_neg (lt_of_le_of_ne (by linarith) (e'))]; linarith

lemma floor_btwn {r s : ℝ} (h : ⌊r⌋ ≠ ⌊s⌋) : ∃ n:ℤ, ∃ t:ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*r+t*s=n := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⌊s⌋, btwn (Or.inl ⟨(Int.floor_lt.1 h).le, Int.floor_le s⟩)⟩
  · exact ⟨⌊r⌋, btwn (Or.inr ⟨(Int.floor_lt.1 h).le, Int.floor_le r⟩)⟩

lemma interp {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {c1 c2 d1 d2 v1 v2 t s x y : ℝ}
    (h1 : (c1,c2) ∈ K) (h2 : (c1+v1,c2+v2) ∈ K) (h3 : (d1,d2) ∈ K) (h4 : (d1+v1,d2+v2) ∈ K)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hx : x = (1-t)*c1+t*d1+s*v1) (hy : y = (1-t)*c2+t*d2+s*v2) : (x,y) ∈ K := by
  have a := hC h1 h3 (sub_nonneg.2 t1) t0 (by ring)
  have b := hC h2 h4 (sub_nonneg.2 t1) t0 (by ring)
  have c := hC a b (sub_nonneg.2 s1) s0 (by ring)
  convert c using 1
  ext
  · simp [hx]; ring
  · simp [hy]; ring

lemma cover {A B:ℝ} (hA : 0 < A) (hB : 0 < B) {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {z w : ℝ×ℝ} (h1 : z ∈ K)
    (h2 : z+(A,0) ∈ K) (h3 : z-(0,B) ∈ K) (h4 : w ∈ K) (h5 : w-(A,0) ∈ K) (h6 : w+(0,B) ∈ K) (x : ℝ×ℝ) :
    ∃ g:ℤ×ℤ, x+((g.1:ℝ)*A,(g.2:ℝ)*B) ∈ K := by
  obtain ⟨x1,x2⟩ := x
  obtain ⟨Z1, hZ1⟩ : ∃ Z, z.1 = x1+Z*A := ⟨(z.1-x1)/A, by field_simp; ring⟩
  obtain ⟨Z2, hZ2⟩ : ∃ Z, z.2 = x2+Z*B := ⟨(z.2-x2)/B, by field_simp; ring⟩
  obtain ⟨W1, hW1⟩ : ∃ Z, w.1 = x1+Z*A := ⟨(w.1-x1)/A, by field_simp; ring⟩
  obtain ⟨W2, hW2⟩ : ∃ Z, w.2 = x2+Z*B := ⟨(w.2-x2)/B, by field_simp; ring⟩
  obtain ⟨z1,z2⟩ := z
  obtain ⟨w1,w2⟩ := w
  simp only at hZ1 hZ2 hW1 hW2
  subst hZ1 hZ2 hW1 hW2
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at *
  by_cases e2 : ⌊Z2⌋ = ⌊W2⌋
  · by_cases e1 : ⌊Z1⌋ = ⌊W1⌋
    · obtain ⟨t,t0,t1,ht⟩ : ∃ t:ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*(Z1-Z2+1)+t*(W1-W2-1)=((⌊Z1⌋-⌊Z2⌋:ℤ):ℝ) := by
        apply btwn; right
        have a1 := Int.floor_le Z1
        have a2 := Int.lt_floor_add_one Z2
        have a3 := Int.lt_floor_add_one W1
        have a4 := Int.floor_le W2
        rw [← e1] at a3; rw [← e2] at a4
        push_cast
        constructor <;> linarith
      set n := ⌊Z1⌋-⌊Z2⌋
      set c := (1-t)*Z1+t*(W1-1) with hc
      refine ⟨(⌈c⌉, ⌈c⌉-n), ?_⟩
      refine interp hC (c1 := x1+Z1*A) (c2 := x2+Z2*B-B) (d1 := x1+W1*A-A) (d2 := x2+W2*B) (v1 := A) (v2 := B) h3 (by simpa using h2) h5 (by simpa using h6) t0 t1 (s := ⌈c⌉-c) (by linarith [Int.le_ceil c]) (by linarith [Int.ceil_lt_add_one c]) ?_ ?_
      · simp only [hc]; ring
      · push_cast; rw [← ht]; simp only [hc]; ring
    · obtain ⟨n,t,t0,t1,ht⟩ := floor_btwn e1
      set c := (1-t)*(Z2-1)+t*W2 with hc
      refine ⟨(n, ⌈c⌉), ?_⟩
      refine interp hC (c1 := x1+Z1*A) (c2 := x2+Z2*B-B) (d1 := x1+W1*A) (d2 := x2+W2*B) (v1 := 0) (v2 := B) h3 (by simpa using h1) h4 (by simpa using h6) t0 t1 (s := ⌈c⌉-c) (by linarith [Int.le_ceil c]) (by linarith [Int.ceil_lt_add_one c]) ?_ ?_
      · simp only [← ht]; ring
      · simp only [hc]; ring
  · obtain ⟨n,t,t0,t1,ht⟩ := floor_btwn e2
    set c := (1-t)*Z1+t*(W1-1) with hc
    refine ⟨(⌈c⌉, n), ?_⟩
    refine interp hC (c1 := x1+Z1*A) (c2 := x2+Z2*B) (d1 := x1+W1*A-A) (d2 := x2+W2*B) (v1 := A) (v2 := 0) h1 (by simpa using h2) h5 (by simpa using h4) t0 t1 (s := ⌈c⌉-c) (by linarith [Int.le_ceil c]) (by linarith [Int.ceil_lt_add_one c]) ?_ ?_
    · simp only [hc]; ring
    · simp only [← ht]; ring

open MeasureTheory in
lemma fund {A B:ℝ} (hA : 0 < A) (hB : 0 < B) {S : Set (ℝ×ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ x in Set.Ico 0 A ×ˢ Set.Ico 0 B, ∑' g:ℤ×ℤ, S.indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B)) := by
  have hF : MeasurableSet (Set.Ico 0 A ×ˢ Set.Ico 0 B : Set (ℝ×ℝ)) := measurableSet_Ico.prod measurableSet_Ico
  have hm : ∀ g:ℤ×ℤ, Measurable (fun x : ℝ×ℝ => x + ((g.1:ℝ)*A,(g.2:ℝ)*B)) := fun g => measurable_id.add_const _
  have hm' : ∀ g:ℤ×ℤ, AEMeasurable (fun x : ℝ×ℝ => S.indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B))) (volume.restrict (Set.Ico 0 A ×ˢ Set.Ico 0 B)) :=
    fun g => ((measurable_const.indicator hS).comp (hm g)).aemeasurable
  rw [lintegral_tsum hm']
  have h1 : ∀ g:ℤ×ℤ, ∫⁻ x in Set.Ico 0 A ×ˢ Set.Ico 0 B, S.indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B))
      = volume (S ∩ {x | ⌊x.1/A⌋ = g.1 ∧ ⌊x.2/B⌋ = g.2}) := by
    intro g
    have : (fun x : ℝ×ℝ => S.indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B)))
      = ((fun x : ℝ×ℝ => x + ((g.1:ℝ)*A,(g.2:ℝ)*B)) ⁻¹' S).indicator (fun _ => 1) := by
      ext x; rfl
    rw [this, lintegral_indicator (hm g hS), setLIntegral_one, Measure.restrict_apply (hm g hS)]
    rw [← measure_preimage_add_right volume ((g.1:ℝ)*A,(g.2:ℝ)*B) (S ∩ {x | ⌊x.1/A⌋ = g.1 ∧ ⌊x.2/B⌋ = g.2})]
    congr 1
    ext ⟨x,y⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ico, Set.mem_setOf_eq, Prod.mk_add_mk]
    have e1 : (x + g.1*A)/A = x/A+g.1 := by field_simp
    have e2 : (y + g.2*B)/B = y/B+g.2 := by field_simp
    rw [e1, e2, Int.floor_add_intCast, Int.floor_add_intCast]
    simp only [add_eq_right, Int.floor_eq_zero_iff, Set.mem_Ico, le_div_iff₀ hA, div_lt_one hA, le_div_iff₀ hB, div_lt_one hB, zero_mul]
  simp_rw [h1]
  rw [← measure_iUnion]
  · congr 1
    ext x; simp
  · intro g g' h
    refine Set.disjoint_left.2 ?_
    rintro x ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    exact h (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  · intro g
    refine hS.inter ?_
    exact ((Int.measurable_floor.comp (measurable_fst.div_const A)) (measurableSet_singleton g.1)).inter ((Int.measurable_floor.comp (measurable_snd.div_const B)) (measurableSet_singleton g.2))

open MeasureTheory in
lemma eq_of_vol {L1 L2 : Set (ℝ×ℝ)} (h : L1 ⊆ L2) (h1 : IsCompact L1) (h2 : IsCompact L2) (hc : Convex ℝ L2)
    (hi : (interior L2).Nonempty) (hv : volume.real L2 ≤ volume.real L1) : L1 = L2 := by
  refine h.antisymm fun x hx => ?_
  by_contra hx1
  have hcl : L2 ⊆ closure (interior L2) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (hcl hx) L1ᶜ h1.isClosed.isOpen_compl hx1
  have ho : IsOpen (L1ᶜ ∩ interior L2) := h1.isClosed.isOpen_compl.inter isOpen_interior
  have hpos := ho.measure_pos volume ⟨y, hy1, hy2⟩
  have hsub : L1ᶜ ∩ interior L2 ⊆ L2 \ L1 := fun a ha => ⟨interior_subset ha.2, ha.1⟩
  have hd := measureReal_sdiff (μ := volume) h h1.measurableSet h2.measure_lt_top.ne
  have : 0 < volume.real (L2 \ L1) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨hpos.trans_le (measure_mono hsub), (measure_mono Set.diff_subset).trans_lt h2.measure_lt_top⟩
  linarith

def Ov (K : Set (ℝ×ℝ)) (u : ℝ×ℝ) : Set (ℝ×ℝ) := {k | k ∈ K ∧ k + u ∈ K}

lemma Ov_compact {K : Set (ℝ×ℝ)} (hK : IsCompact K) (u : ℝ×ℝ) : IsCompact (Ov K u) :=
  hK.inter_right (hK.isClosed.preimage (continuous_id.add continuous_const))

lemma Ov_convex {K : Set (ℝ×ℝ)} (hK : Convex ℝ K) (u : ℝ×ℝ) : Convex ℝ (Ov K u) :=
  hK.inter (hK.translate_preimage_left u)

lemma hom_sub {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {p v : ℝ×ℝ} {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1)
    (hp : p ∈ K) (hpv : p + v ∈ K) : AffineMap.homothety p (1-A) '' K ⊆ Ov K (A•v) := by
  rintro _ ⟨k, hk, rfl⟩
  constructor
  · convert hC hk hp (sub_nonneg.2 h1) h0 (by ring) using 1
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module
  · convert hC hk hpv (sub_nonneg.2 h1) h0 (by ring) using 1
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module

open MeasureTheory in
lemma hom_vol {K : Set (ℝ×ℝ)} (p : ℝ×ℝ) (r : ℝ) : volume.real (AffineMap.homothety p r '' K) = r^2 * volume.real K := by
  rw [measureReal_def, Measure.addHaar_image_homothety]
  simp [measureReal_def]
  left; positivity

open MeasureTheory in
lemma hom_le {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K) {p v : ℝ×ℝ} {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1)
    (hp : p ∈ K) (hpv : p + v ∈ K) : (1-A)^2 * volume.real K ≤ volume.real (Ov K (A•v)) := by
  rw [← hom_vol p]
  exact measureReal_mono (hom_sub hC h0 h1 hp hpv) (Ov_compact hK _).measure_lt_top.ne

open MeasureTheory in
lemma hom_eq {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K) (hi : (interior K).Nonempty) {p v : ℝ×ℝ} {A : ℝ} (h0 : 0 ≤ A) (h1 : A < 1)
    (hp : p ∈ K) (hpv : p + v ∈ K) (hv : volume.real (Ov K (A•v)) ≤ (1-A)^2 * volume.real K) :
    AffineMap.homothety p (1-A) '' K = Ov K (A•v) := by
  have hs := hom_sub hC h0 h1.le hp hpv
  have hcont : Continuous (AffineMap.homothety p (1-A) : ℝ×ℝ →ᵃ[ℝ] ℝ×ℝ) := AffineMap.homothety_continuous p (1-A)
  refine eq_of_vol hs (hK.image hcont) (Ov_compact hK _) (Ov_convex hC _) ?_ (by rw [hom_vol]; exact hv)
  have : IsOpen (AffineMap.homothety p (1-A) '' interior K) := AffineMap.homothety_isOpenMap p (1-A) (by linarith) _ isOpen_interior
  exact (hi.image _).mono (interior_maximal ((Set.image_mono interior_subset).trans hs) this)

lemma cnt (T : Finset (ℤ×ℤ)) (f : ℤ×ℤ → ℝ×ℝ) (S : Set (ℝ×ℝ)) (h : ∀ g, f g ∈ S ↔ g ∈ T) :
    ∑' g, S.indicator (fun _ => (1:ENNReal)) (f g) = T.card := by
  classical
  rw [tsum_eq_sum (s := T)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1:ENNReal))]
    · simp
    · intro g hg; simp [(h g).2 hg]
  · intro g hg; simp [h, hg]

lemma fib_fin {A B:ℝ} (hA : 0 < A) (hB : 0 < B) {K : Set (ℝ×ℝ)} (hK : IsCompact K) (x : ℝ×ℝ) :
    {g : ℤ×ℤ | x + ((g.1:ℝ)*A,(g.2:ℝ)*B) ∈ K}.Finite := by
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  apply (((Set.finite_Icc ⌊(-M-x.1)/A⌋ ⌈(M-x.1)/A⌉)).prod (Set.finite_Icc ⌊(-M-x.2)/B⌋ ⌈(M-x.2)/B⌉)).subset
  rintro ⟨i,j⟩ hg
  have h := hM _ hg
  rw [Prod.norm_def, max_le_iff] at h
  simp only [Prod.fst_add, Prod.snd_add, Real.norm_eq_abs, abs_le] at h
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (Int.floor_le _).trans ((div_le_iff₀ hA).2 (by linarith : -M-x.1 ≤ (i:ℝ)*A))
  · exact_mod_cast ((le_div_iff₀ hA).2 (by linarith : (i:ℝ)*A ≤ M-x.1)).trans (Int.le_ceil _)
  · exact_mod_cast (Int.floor_le _).trans ((div_le_iff₀ hB).2 (by linarith : -M-x.2 ≤ (j:ℝ)*B))
  · exact_mod_cast ((le_div_iff₀ hB).2 (by linarith : (j:ℝ)*B ≤ M-x.2)).trans (Int.le_ceil _)

lemma fib_ineq {A B:ℝ} (hA : 0 < A) (hB : 0 < B) {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K)
    (hcov : ∀ x : ℝ×ℝ, ∃ g:ℤ×ℤ, x+((g.1:ℝ)*A,(g.2:ℝ)*B) ∈ K)
    (hno : ∀ p, p ∈ K → p+(A,0) ∈ K → p+(0,B) ∈ K → p+(A,B) ∈ K → False) (x : ℝ×ℝ) :
    1 + ∑' g:ℤ×ℤ, (Ov K (A,0)).indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B))
      + ∑' g:ℤ×ℤ, (Ov K (0,B)).indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B))
      ≤ ∑' g:ℤ×ℤ, K.indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B)) := by
  classical
  set T := (fib_fin hA hB hK x).toFinset with hT
  have hmem : ∀ g, g ∈ T ↔ x + ((g.1:ℝ)*A,(g.2:ℝ)*B) ∈ K := by intro g; simp [hT]
  have e1 : ∀ g : ℤ×ℤ, x + ((g.1:ℝ)*A,(g.2:ℝ)*B) + (A,0) = x + (((g.1+1 : ℤ):ℝ)*A,(g.2:ℝ)*B) := by
    intro g; ext <;> simp <;> ring
  have e2 : ∀ g : ℤ×ℤ, x + ((g.1:ℝ)*A,(g.2:ℝ)*B) + (0,B) = x + ((g.1:ℝ)*A,((g.2+1:ℤ):ℝ)*B) := by
    intro g; ext <;> simp <;> ring
  rw [cnt T _ K (fun g => (hmem g).symm), cnt (T.filter fun g=>(g.1+1,g.2) ∈ T) _ (Ov K (A,0)), cnt (T.filter fun g=>(g.1,g.2+1) ∈ T) _ (Ov K (0,B))]
  · have := comb T (by obtain ⟨g, hg⟩ := hcov x; exact ⟨g, (hmem g).2 hg⟩) ?_ ?_
    · exact_mod_cast this
    · intro i i' k j h1 h2 h3 h4
      rw [hmem] at h1 h2 ⊢
      obtain ⟨t,t0,t1,ht⟩ := btwn (r := i) (s := i') (n := k) (Or.inl ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩)
      convert hC h1 h2 (sub_nonneg.2 t1) t0 (by ring) using 1
      ext
      · simp; rw [← ht]; ring
      · simp; ring
    · intro i j h1 h2 h3 h4
      rw [hmem] at h1 h2 h3 h4
      refine hno _ h1 (by rw [e1]; exact h2) (by rw [e2]; exact h3) ?_
      convert h4 using 1
      ext <;> simp <;> ring
  · intro g; rw [Finset.mem_filter, hmem, hmem]; simp only [Ov, Set.mem_setOf_eq]; rw [e2]
  · intro g; rw [Finset.mem_filter, hmem, hmem]; simp only [Ov, Set.mem_setOf_eq]; rw [e1]

open MeasureTheory in
lemma edge {A B:ℝ} (hA : 0 < A) (hB : 0 < B) {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K)
    (hcov : ∀ x : ℝ×ℝ, ∃ g:ℤ×ℤ, x+((g.1:ℝ)*A,(g.2:ℝ)*B) ∈ K)
    (hno : ∀ p, p ∈ K → p+(A,0) ∈ K → p+(0,B) ∈ K → p+(A,B) ∈ K → False) :
    A*B + volume.real (Ov K (A,0)) + volume.real (Ov K (0,B)) ≤ volume.real K := by
  have h1 := (Ov_compact hK (A,0)).measurableSet
  have h2 := (Ov_compact hK (0,B)).measurableSet
  have hmeas : ∀ S : Set (ℝ×ℝ), MeasurableSet S → Measurable (fun x : ℝ×ℝ => ∑' g:ℤ×ℤ, S.indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B))) := by
    intro S hS
    exact Measurable.ennreal_tsum fun g => (measurable_const.indicator hS).comp (measurable_id.add_const _)
  have key : ENNReal.ofReal (A*B) + volume (Ov K (A,0)) + volume (Ov K (0,B)) ≤ volume K := by
    rw [fund hA hB h1, fund hA hB h2, fund hA hB hK.measurableSet]
    have hF : ENNReal.ofReal (A*B) = ∫⁻ x in (Set.Ico 0 A ×ˢ Set.Ico 0 B : Set (ℝ×ℝ)), 1 := by
      rw [setLIntegral_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero, ENNReal.ofReal_mul hA.le]
    have hm2 : Measurable (fun x : ℝ×ℝ => 1 + ∑' g:ℤ×ℤ, (Ov K (A,0)).indicator (fun _ => (1:ENNReal)) (x + ((g.1:ℝ)*A,(g.2:ℝ)*B))) := measurable_const.add (hmeas _ h1)
    rw [hF, ← lintegral_add_left measurable_const, ← lintegral_add_left hm2]
    exact lintegral_mono fun x => fib_ineq hA hB hK hC hcov hno x
  have h3 := (Ov_compact hK (A,0)).measure_lt_top (μ := volume).ne
  have h4 := (Ov_compact hK (0,B)).measure_lt_top (μ := volume).ne
  have := ENNReal.toReal_mono hK.measure_lt_top.ne key
  rw [ENNReal.toReal_add (by finiteness) h4, ENNReal.toReal_add (by finiteness) h3, ENNReal.toReal_ofReal (by positivity)] at this
  exact this

open MeasureTheory in
lemma capU (A s u : ℝ) (hA : 0 ≤ A) (hu : 0 ≤ u) :
    ∫⁻ y in Set.Ioc s (s+u), ENNReal.ofReal (A*(s+u-y)/u) = ENNReal.ofReal (A*u/2) := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have : ∀ y, A*(s+u-y)/u = A/u*(s+u) - A/u*y := by intro y; field_simp
    simp_rw [this]
    rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    field_simp; ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
    exact div_nonneg (mul_nonneg hA (by linarith [hy.2])) hu

open MeasureTheory in
lemma capD (A s d : ℝ) (hA : 0 ≤ A) (hu : 0 ≤ d) :
    ∫⁻ y in Set.Ioo (s-d) s, ENNReal.ofReal (A*(y-(s-d))/d) = ENNReal.ofReal (A*d/2) := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have : ∀ y, A*(y-(s-d))/d = A/d*y - A/d*(s-d) := by intro y; field_simp
    simp_rw [this]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by simp), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    field_simp; ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
    exact div_nonneg (mul_nonneg hA (by linarith [hy.1])) hu

def Tri (r u : ℝ) : Set (ℝ×ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ r ∧ 0 ≤ p.2 ∧ p.2 ≤ u ∧ u*p.1+r*p.2 ≤ r*u}

lemma tri_meas (r u : ℝ) : MeasurableSet (Tri r u) := by
  apply IsClosed.measurableSet
  simp only [Tri, Set.setOf_and]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))))

open MeasureTheory in
lemma tri_vol {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) : volume (Tri r u) ≤ ENNReal.ofReal (r*u/2) := by
  rcases hr.eq_or_lt with rfl | hr'
  · have : Tri 0 u ⊆ {0} ×ˢ Set.univ := by
      rintro p ⟨h1,h2,_⟩; exact ⟨le_antisymm h2 h1, trivial⟩
    refine (measure_mono this).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hm := tri_meas r u
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, mul_comm r u, ← capU u 0 r hu hr, setLIntegral_congr Ioc_ae_eq_Icc, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Set.Icc 0 (0+r)
  · rw [Set.indicator_of_mem hx]
    have : Prod.mk x ⁻¹' Tri r u ⊆ Set.Icc 0 (u*(0+r-x)/r) := by
      rintro y ⟨_,_,h3,_,h5⟩
      simp only at h3 h5
      refine ⟨h3, ?_⟩
      rw [le_div_iff₀ hr']; linarith
    refine (measure_mono this).trans ?_
    rw [Real.volume_Icc, sub_zero]
  · have : Prod.mk x ⁻¹' Tri r u = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1,h2,_⟩; exact hx ⟨h1, by simpa using h2⟩
    rw [this]; simp

open Prove2MeMeylenderThalmaierTruncatedSquare in
lemma scale_attained (a b : ℝ) (K : Set Plane) (hK : IsCompact K) (hs : 0 < coverScale a b K) :
    Fits K horizontal (coverScale a b K) ∧ Fits K vertical (coverScale a b K) ∧
    Fits K (normalTriangle a b) (coverScale a b K) ∧ Fits K ((fun p => -p) '' normalTriangle a b) (coverScale a b K) := by
  set S := {s | 0 ≤ s ∧ Fits K horizontal s ∧ Fits K vertical s ∧
    Fits K (normalTriangle a b) s ∧ Fits K ((fun p => -p) '' normalTriangle a b) s} with hS
  have hdef : coverScale a b K = sSup S := rfl
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [hdef, h, Real.sSup_empty] at hs
    exact lt_irrefl _ hs
  have hbdd : BddAbove S := by
    by_contra h
    rw [hdef, Real.sSup_of_not_bddAbove h] at hs
    exact lt_irrefl _ hs
  obtain ⟨σ, -, hσ, hmem⟩ := exists_seq_tendsto_sSup hne hbdd
  rw [← hdef] at hσ
  have key : ∀ T : Set Plane, (0:Plane) ∈ T → (∀ n, Fits K T (σ n)) → Fits K T (coverScale a b K) := by
    intro T h0 hT
    choose t ht using hT
    have htK : ∀ n, t n ∈ K := fun n => by simpa using ht n 0 h0
    obtain ⟨t', -, φ, hφ, hlim⟩ := hK.tendsto_subseq htK
    refine ⟨t', fun p hp => ?_⟩
    refine hK.isClosed.mem_of_tendsto (hlim.add ((hσ.comp hφ.tendsto_atTop).smul_const p)) (Filter.Eventually.of_forall fun n => ht _ p hp)
  have hz : (0:Plane) ∈ normalTriangle a b := subset_convexHull ℝ _ (by left; rfl)
  refine ⟨key _ (by simp [horizontal]) fun n => (hmem n).2.1, key _ (by simp [vertical]) fun n => (hmem n).2.2.1, key _ hz fun n => (hmem n).2.2.2.1, key _ ⟨0, hz, by simp⟩ fun n => (hmem n).2.2.2.2⟩

open MeasureTheory Prove2MeMeylenderThalmaierTruncatedSquare in
lemma cut_area {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) : 1 - a*b/2 ≤ area (cutSquare a b) := by
  have hsub : (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ×ℝ)) ⊆ cutSquare a b ∪ (fun p => ((1,1):ℝ×ℝ) - p) ⁻¹' Tri a b := by
    rintro ⟨x,y⟩ ⟨⟨h1,h2⟩,h3,h4⟩
    simp only at h1 h2 h3 h4
    by_cases h : b*x+a*y ≤ cutoff a b
    · left; exact ⟨⟨h1,h2⟩,⟨h3,h4⟩,h⟩
    · right
      unfold cutoff at h
      push Not at h
      have e1 : a * y ≤ a := by nlinarith
      have e2 : b * x ≤ b := by nlinarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk_sub_mk]
      · linarith
      · by_contra hh; push Not at hh; nlinarith
      · linarith
      · by_contra hh; push Not at hh; nlinarith
      · nlinarith
  have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [(Measure.measurePreserving_sub_left volume ((1,1):ℝ×ℝ)).measure_preimage (tri_meas _ _).nullMeasurableSet] at h1
  have h2 := h1.trans (add_le_add_right (tri_vol ha.le hb.le) _)
  have hfin : volume (cutSquare a b) ≠ ⊤ := by
    have : cutSquare a b ⊆ (Set.Icc 0 1 ×ˢ Set.Icc 0 1 : Set (ℝ×ℝ)) := fun p hp => ⟨hp.1, hp.2.1⟩
    exact ((measure_mono this).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_ofReal (by positivity), Measure.volume_eq_prod, Measure.prod_prod] at h3
  simp at h3
  unfold area
  rw [Measure.volume_eq_prod]
  linarith

lemma mem3 {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {a b c x : ℝ×ℝ} {w1 w2 w3 : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (hs : w1+w2+w3 = 1)
    (hx : x.1 = w1*a.1+w2*b.1+w3*c.1) (hy : x.2 = w1*a.2+w2*b.2+w3*c.2) : x ∈ K := by
  have := hC.sum_mem (t := Finset.univ) (w := ![w1,w2,w3]) (z := ![a,b,c]) (by intro i _; fin_cases i <;> simp [h1,h2,h3]) (by simp [Fin.sum_univ_three, hs]) (by intro i _; fin_cases i <;> simp [ha,hb,hc])
  convert this using 1
  ext <;> simp [Fin.sum_univ_three, hx, hy]

lemma outer {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {x0 h v y0 σ τ : ℝ} (hσ : σ*σ=1) (hτ : τ*τ=1)
    (h1 : (x0,h) ∈ K) (h2 : (x0+σ,h) ∈ K) (h3 : (v,y0) ∈ K) (h4 : (v,y0+τ) ∈ K)
    (ha : 0 < (x0-v)*σ) (hb : 0 < (y0-h)*τ) :
    ((x0-v)*σ ≤ (y0-h)*τ → (x0,h+τ) ∈ K) ∧ ((y0-h)*τ ≤ (x0-v)*σ → (v+σ,y0) ∈ K) := by
  obtain ⟨a, haa⟩ : ∃ a, a = (x0-v)*σ := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = (y0-h)*τ := ⟨_, rfl⟩
  have hx : x0 = v + a*σ := by rw [haa]; linear_combination (v-x0)*hσ
  have hy : y0 = h + b*τ := by rw [hbb]; linear_combination (h-y0)*hτ
  rw [← haa] at ha ⊢
  rw [← hbb] at hb ⊢
  clear haa hbb
  subst hx hy
  have a1 : 0 < a+1 := by linarith
  have b1 : 0 < b+1 := by linarith
  constructor
  · intro hab
    refine mem3 hC h1 h2 h4 (w1 := (b-a)/(b+1)) (w2 := a/(b+1)) (w3 := 1/(b+1)) (div_nonneg (by linarith) (by linarith)) (by positivity) (by positivity) (by field_simp; ring) ?_ ?_ <;> simp only <;> field_simp <;> ring
  · intro hab
    refine mem3 hC h3 h4 h2 (w1 := (a-b)/(a+1)) (w2 := b/(a+1)) (w3 := 1/(a+1)) (div_nonneg (by linarith) (by linarith)) (by positivity) (by positivity) (by field_simp; ring) ?_ ?_ <;> simp only <;> field_simp <;> ring

lemma vseg {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {x y1 y2 y : ℝ} (h1 : (x,y1) ∈ K) (h2 : (x,y2) ∈ K) (h3 : y1 ≤ y) (h4 : y ≤ y2) : (x,y) ∈ K := by
  obtain ⟨t,t0,t1,ht⟩ := btwn (Or.inl ⟨h3,h4⟩)
  refine mem3 hC h1 h2 h2 (w1 := 1-t) (w2 := t) (w3 := 0) (by linarith) t0 le_rfl (by ring) ?_ ?_ <;> simp only <;> linarith

lemma hseg {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {y x1 x2 x : ℝ} (h1 : (x1,y) ∈ K) (h2 : (x2,y) ∈ K) (h3 : x1 ≤ x) (h4 : x ≤ x2) : (x,y) ∈ K := by
  obtain ⟨t,t0,t1,ht⟩ := btwn (Or.inl ⟨h3,h4⟩)
  refine mem3 hC h1 h2 h2 (w1 := 1-t) (w2 := t) (w3 := 0) (by linarith) t0 le_rfl (by ring) ?_ ?_ <;> simp only <;> linarith

lemma crossing {K : Set (ℝ×ℝ)} (hC : Convex ℝ K) {x0 h v y0 : ℝ}
    (h1 : (x0,h) ∈ K) (h2 : (x0+1,h) ∈ K) (h3 : (v,y0) ∈ K) (h4 : (v,y0+1) ∈ K)
    (hu : ∀ x y, (x,y) ∈ K → (x+1,y) ∈ K → x = x0 ∧ y = h)
    (hv : ∀ x y, (x,y) ∈ K → (x,y+1) ∈ K → x = v ∧ y = y0) :
    x0 ≤ v ∧ v ≤ x0+1 ∧ y0 ≤ h ∧ h ≤ y0+1 := by
  have h2' : (x0+1+(-1),h) ∈ K := by simpa using h1
  have h4' : (v,y0+1+(-1)) ∈ K := by simpa using h3
  rcases lt_or_ge v x0 with a | a
  · exfalso
    rcases lt_or_ge h y0 with b | b
    · have := outer hC (σ := 1) (τ := 1) (by norm_num) (by norm_num) h1 h2 h3 h4 (by linarith) (by linarith)
      rcases le_total ((x0-v)*1) ((y0-h)*1) with c | c
      · linarith [(hv _ _ h1 (this.1 c)).1]
      · linarith [(hu _ _ h3 (this.2 c)).2]
    · rcases lt_or_ge (y0+1) h with b' | b'
      · have := outer hC (σ := 1) (τ := -1) (by norm_num) (by norm_num) h1 h2 h4 h4' (by linarith) (by linarith)
        rcases le_total ((x0-v)*1) ((y0+1-h)*(-1)) with c | c
        · linarith [(hv _ _ (this.1 c) (by simpa using h1)).1]
        · linarith [(hu _ _ h4 (this.2 c)).2]
      · have e := vseg hC h3 h4 b b'
        linarith [(hu _ _ e (hseg hC e h2 (by linarith) (by linarith))).1]
  · rcases lt_or_ge (x0+1) v with a' | a'
    · exfalso
      rcases lt_or_ge h y0 with b | b
      · have := outer hC (σ := -1) (τ := 1) (by norm_num) (by norm_num) h2 h2' h3 h4 (by linarith) (by linarith)
        rcases le_total ((x0+1-v)*(-1)) ((y0-h)*1) with c | c
        · linarith [(hv _ _ h2 (this.1 c)).1]
        · linarith [(hu _ _ (this.2 c) (by simpa using h3)).2]
      · rcases lt_or_ge (y0+1) h with b' | b'
        · have := outer hC (σ := -1) (τ := -1) (by norm_num) (by norm_num) h2 h2' h4 h4' (by linarith) (by linarith)
          rcases le_total ((x0+1-v)*(-1)) ((y0+1-h)*(-1)) with c | c
          · linarith [(hv _ _ (this.1 c) (by simpa using h2)).1]
          · linarith [(hu _ _ (this.2 c) (by simpa using h4)).2]
        · have e := vseg hC h3 h4 b b'
          have e' : (v+(-1),h) ∈ K := hseg hC h1 e (by linarith) (by linarith)
          linarith [(hu _ _ e' (by simpa using e)).1]
    · refine ⟨a, a', ?_, ?_⟩
      · by_contra b; push Not at b
        have e := hseg hC h1 h2 a a'
        linarith [(hv _ _ e (vseg hC e h4 (by linarith) (by linarith))).2]
      · by_contra b; push Not at b
        have e := hseg hC h1 h2 a a'
        have e' : (v,h+(-1)) ∈ K := vseg hC h3 e (by linarith) (by linarith)
        linarith [(hv _ _ e' (by simpa using e)).2]

lemma hull4 {a b c d p : ℝ×ℝ} (hp : p ∈ convexHull ℝ ({a,b,c,d} : Set (ℝ×ℝ))) :
    ∃ w1 w2 w3 w4 : ℝ, 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ 0 ≤ w4 ∧ w1+w2+w3+w4 = 1 ∧ p = w1•a+w2•b+w3•c+w4•d := by
  have : convexHull ℝ ({a,b,c,d} : Set (ℝ×ℝ)) ⊆ {p | ∃ w1 w2 w3 w4 : ℝ, 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ 0 ≤ w4 ∧ w1+w2+w3+w4 = 1 ∧ p = w1•a+w2•b+w3•c+w4•d} := by
    apply convexHull_min
    · rintro x (rfl|rfl|rfl|rfl)
      · exact ⟨1,0,0,0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0,1,0,0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0,0,1,0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0,0,0,1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
    · rintro x ⟨w1,w2,w3,w4,h1,h2,h3,h4,h5,rfl⟩ y ⟨v1,v2,v3,v4,g1,g2,g3,g4,g5,rfl⟩ s t hs ht hst
      refine ⟨s*w1+t*v1, s*w2+t*v2, s*w3+t*v3, s*w4+t*v4, by positivity, by positivity, by positivity, by positivity, ?_, by module⟩
      linear_combination s*h5+t*g5+hst
  exact this hp

lemma quad_mem {r u x y wr wu : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (h1 : 0 ≤ wr) (h2 : 0 ≤ wu) (hs : wr+wu ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ wr*r) (hy' : y ≤ wu*u) : (x,y) ∈ Tri r u := by
  refine ⟨hx, ?_, hy, ?_, ?_⟩ <;> simp only
  · nlinarith
  · nlinarith
  · have e1 : u*x ≤ u*(wr*r) := mul_le_mul_of_nonneg_left hx' hu
    have e2 : r*y ≤ r*(wu*u) := mul_le_mul_of_nonneg_left hy' hr
    nlinarith [mul_nonneg hr hu]

open MeasureTheory in
lemma cross_area {x0 h v y0 : ℝ} (h1 : x0 ≤ v) (h2 : v ≤ x0+1) (h3 : y0 ≤ h) (h4 : h ≤ y0+1) :
    volume.real (convexHull ℝ ({(x0,h),(x0+1,h),(v,y0),(v,y0+1)} : Set (ℝ×ℝ))) ≤ 1/2 := by
  obtain ⟨l, hl⟩ : ∃ l, l = v-x0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = x0+1-v := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = h-y0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = y0+1-h := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by linarith
  have r0 : 0 ≤ r := by linarith
  have d0 : 0 ≤ d := by linarith
  have u0 : 0 ≤ u := by linarith
  have m1 : MeasurePreserving (fun p : ℝ×ℝ => (p.1-v, p.2-h)) volume volume :=
    (measurePreserving_sub_right volume v).prod (measurePreserving_sub_right volume h)
  have m2 : MeasurePreserving (fun p : ℝ×ℝ => (p.1-v, h-p.2)) volume volume :=
    (measurePreserving_sub_right volume v).prod (Measure.measurePreserving_sub_left volume h)
  have m3 : MeasurePreserving (fun p : ℝ×ℝ => (v-p.1, p.2-h)) volume volume :=
    (Measure.measurePreserving_sub_left volume v).prod (measurePreserving_sub_right volume h)
  have m4 : MeasurePreserving (fun p : ℝ×ℝ => (v-p.1, h-p.2)) volume volume :=
    (Measure.measurePreserving_sub_left volume v).prod (Measure.measurePreserving_sub_left volume h)
  have hsub : convexHull ℝ ({(x0,h),(x0+1,h),(v,y0),(v,y0+1)} : Set (ℝ×ℝ)) ⊆
      ((fun p : ℝ×ℝ => (p.1-v, p.2-h)) ⁻¹' Tri r u ∪ (fun p : ℝ×ℝ => (p.1-v, h-p.2)) ⁻¹' Tri r d) ∪
      ((fun p : ℝ×ℝ => (v-p.1, p.2-h)) ⁻¹' Tri l u ∪ (fun p : ℝ×ℝ => (v-p.1, h-p.2)) ⁻¹' Tri l d) := by
    intro p hp
    obtain ⟨w1,w2,w3,w4,g1,g2,g3,g4,g5,rfl⟩ := hull4 hp
    set q := w1•((x0,h):ℝ×ℝ)+w2•((x0+1,h):ℝ×ℝ)+w3•((v,y0):ℝ×ℝ)+w4•((v,y0+1):ℝ×ℝ) with hq
    have ex : q.1 - v = w2*r - w1*l := by
      simp only [hq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hl, hr]; linear_combination v*g5
    have ey : q.2 - h = w4*u - w3*d := by
      simp only [hq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hd, hu]; linear_combination h*g5
    have n1 := mul_nonneg g1 l0
    have n2 := mul_nonneg g2 r0
    have n3 := mul_nonneg g3 d0
    have n4 := mul_nonneg g4 u0
    rcases le_total v q.1 with a | a <;> rcases le_total h q.2 with b | b
    · left; left; exact quad_mem r0 u0 g2 g4 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · left; right; exact quad_mem r0 d0 g2 g3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · right; left; exact quad_mem l0 u0 g1 g4 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · right; right; exact quad_mem l0 d0 g1 g3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hle := (measure_mono (μ := volume) hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
  rw [m1.measure_preimage (tri_meas _ _).nullMeasurableSet, m2.measure_preimage (tri_meas _ _).nullMeasurableSet, m3.measure_preimage (tri_meas _ _).nullMeasurableSet, m4.measure_preimage (tri_meas _ _).nullMeasurableSet] at hle
  have hle2 := hle.trans (add_le_add (add_le_add (tri_vol r0 u0) (tri_vol r0 d0)) (add_le_add (tri_vol l0 u0) (tri_vol l0 d0)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle2
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hle2).trans (le_of_eq ?_)
  have e1 : r = 1 - l := by linarith
  have e2 : u = 1 - d := by linarith
  rw [e1, e2]; ring

open MeasureTheory in
lemma slice {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K) {A m c y : ℝ} (m0 : 0 ≤ m) (mA : m ≤ A)
    (h1 : (c,y) ∈ K) (h2 : (c+m,y) ∈ K) :
    ENNReal.ofReal m + volume ((fun x => (x,y)) ⁻¹' Ov K (A,0)) ≤ volume ((fun x => (x,y)) ⁻¹' K) := by
  have hcomp : IsCompact ((fun x : ℝ => (x,y)) ⁻¹' K) := by
    have : ((fun x : ℝ => (x,y)) ⁻¹' K) = Prod.fst '' (K ∩ {p | p.2 = y}) := by
      ext x; constructor
      · intro h; exact ⟨(x,y), ⟨h, rfl⟩, rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨h, h'⟩, h''⟩
        simp only [Set.mem_setOf_eq] at h' h''
        subst h' h''; exact h
    rw [this]
    exact (hK.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  obtain ⟨e, he, hmax⟩ := hcomp.exists_isMaxOn ⟨c, h1⟩ continuous_id.continuousOn
  have hmax' : ∀ x, (x,y) ∈ K → x ≤ e := fun x hx => hmax hx
  have hO : MeasurableSet ((fun x : ℝ => (x,y)) ⁻¹' Ov K (A,0)) :=
    ((Ov_compact hK (A,0)).isClosed.preimage (by fun_prop)).measurableSet
  have hd : Disjoint (Set.Ioc (e-m) e) ((fun x : ℝ => (x,y)) ⁻¹' Ov K (A,0)) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have := hmax' (x+A) (by simpa using hx'.2)
    linarith [hx.1]
  have hv : ENNReal.ofReal m = volume (Set.Ioc (e-m) e) := by rw [Real.volume_Ioc]; congr 1; ring
  rw [hv, ← measure_union hd hO]
  refine measure_mono (Set.union_subset ?_ fun x hx => hx.1)
  intro x hx
  have := hmax' _ h2
  exact hseg hC h1 he (by linarith [hx.1]) hx.2

open MeasureTheory in
lemma rect {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K) {A B r1 r2 q1 q2 : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h1 : (r1,r2) ∈ K) (h2 : (r1+A,r2) ∈ K) (h3 : (r1,r2+B) ∈ K) (h4 : (r1+A,r2+B) ∈ K)
    (h5 : (q1,q2) ∈ K) (h6 : (q1,q2+1) ∈ K) :
    A*(1+B)/2 + volume.real (Ov K (A,0)) ≤ volume.real K := by
  obtain ⟨u, hu⟩ : ∃ u, u = max 0 (q2+1-(r2+B)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = max 0 (r2-q2) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ le_max_left _ _
  have d0 : 0 ≤ d := hd ▸ le_max_left _ _
  have u1 : q2+1-(r2+B) ≤ u := hu ▸ le_max_right _ _
  have d1 : r2-q2 ≤ d := hd ▸ le_max_right _ _
  have hO := (Ov_compact hK (A,0)).measurableSet
  have key : ENNReal.ofReal (A*B) + ENNReal.ofReal (A*u/2) + ENNReal.ofReal (A*d/2) + volume (Ov K (A,0)) ≤ volume K := by
    rw [← capU A (r2+B) u hA.le u0, ← capD A r2 d hA.le d0]
    have e1 : ENNReal.ofReal (A*B) = ∫⁻ y in Set.Icc r2 (r2+B), ENNReal.ofReal A := by
      rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hA.le]; congr 2; ring
    rw [e1, Measure.volume_eq_prod, Measure.prod_apply_symm hO, Measure.prod_apply_symm hK.measurableSet,
      ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioo]
    have n1 : Measurable ((Set.Icc r2 (r2+B)).indicator (fun _ : ℝ => ENNReal.ofReal A)) := measurable_const.indicator measurableSet_Icc
    have n2 : Measurable ((Set.Ioc (r2+B) (r2+B+u)).indicator (fun y : ℝ => ENNReal.ofReal (A*(r2+B+u-y)/u))) :=
      Measurable.indicator (by fun_prop) measurableSet_Ioc
    have n3 : Measurable ((Set.Ioo (r2-d) r2).indicator (fun y : ℝ => ENNReal.ofReal (A*(y-(r2-d))/d))) :=
      Measurable.indicator (by fun_prop) measurableSet_Ioo
    have n12 : Measurable (fun y : ℝ => (Set.Icc r2 (r2+B)).indicator (fun _ : ℝ => ENNReal.ofReal A) y + (Set.Ioc (r2+B) (r2+B+u)).indicator (fun y : ℝ => ENNReal.ofReal (A*(r2+B+u-y)/u)) y) := n1.add n2
    have n123 : Measurable (fun y : ℝ => (Set.Icc r2 (r2+B)).indicator (fun _ : ℝ => ENNReal.ofReal A) y + (Set.Ioc (r2+B) (r2+B+u)).indicator (fun y : ℝ => ENNReal.ofReal (A*(r2+B+u-y)/u)) y + (Set.Ioo (r2-d) r2).indicator (fun y : ℝ => ENNReal.ofReal (A*(y-(r2-d))/d)) y) := n12.add n3
    rw [← lintegral_add_left n1, ← lintegral_add_left n12, ← lintegral_add_left n123]
    refine lintegral_mono fun y => ?_
    by_cases c1 : y ∈ Set.Icc r2 (r2+B)
    · have c2 : y ∉ Set.Ioc (r2+B) (r2+B+u) := fun h => by linarith [h.1, c1.2]
      have c3 : y ∉ Set.Ioo (r2-d) r2 := fun h => by linarith [h.2, c1.1]
      rw [Set.indicator_of_mem c1, Set.indicator_of_notMem c2, Set.indicator_of_notMem c3, add_zero, add_zero]
      exact slice hK hC hA.le le_rfl (vseg hC h1 h3 c1.1 c1.2) (vseg hC h2 h4 c1.1 c1.2)
    by_cases c2 : y ∈ Set.Ioc (r2+B) (r2+B+u)
    · have c3 : y ∉ Set.Ioo (r2-d) r2 := fun h => by linarith [h.2, c2.1]
      rw [Set.indicator_of_notMem c1, Set.indicator_of_mem c2, Set.indicator_of_notMem c3, add_zero, zero_add]
      have up : 0 < u := by linarith [c2.1, c2.2]
      have hue : u = q2+1-(r2+B) := by
        rcases max_choice 0 (q2+1-(r2+B)) with h | h
        · rw [h] at hu; linarith
        · rw [h] at hu; exact hu
      obtain ⟨t, ht⟩ : ∃ t, t = (r2+B+u-y)/u := ⟨_, rfl⟩
      have t0 : 0 ≤ t := ht ▸ div_nonneg (by linarith [c2.2]) up.le
      have t1 : t ≤ 1 := by rw [ht, div_le_one up]; linarith [c2.1]
      have hty : y = r2+B+u-t*u := by rw [ht]; field_simp; ring
      have hm : A*(r2+B+u-y)/u = t*A := by rw [ht]; ring
      rw [hm]
      refine slice hK hC (c := t*r1+(1-t)*q1) (by positivity) (by nlinarith) ?_ ?_
      · refine mem3 hC h3 h6 h6 (w1 := t) (w2 := 1-t) (w3 := 0) t0 (by linarith) le_rfl (by ring) ?_ ?_ <;> simp only
        · ring
        · rw [hty, hue]; ring
      · refine mem3 hC h4 h6 h6 (w1 := t) (w2 := 1-t) (w3 := 0) t0 (by linarith) le_rfl (by ring) ?_ ?_ <;> simp only
        · ring
        · rw [hty, hue]; ring
    by_cases c3 : y ∈ Set.Ioo (r2-d) r2
    · rw [Set.indicator_of_notMem c1, Set.indicator_of_notMem c2, Set.indicator_of_mem c3, add_zero, zero_add]
      have up : 0 < d := by linarith [c3.1, c3.2]
      have hue : d = r2-q2 := by
        rcases max_choice 0 (r2-q2) with h | h
        · rw [h] at hd; linarith
        · rw [h] at hd; exact hd
      obtain ⟨t, ht⟩ : ∃ t, t = (y-(r2-d))/d := ⟨_, rfl⟩
      have t0 : 0 ≤ t := ht ▸ div_nonneg (by linarith [c3.1]) up.le
      have t1 : t ≤ 1 := by rw [ht, div_le_one up]; linarith [c3.2]
      have hty : y = r2-d+t*d := by rw [ht]; field_simp; ring
      have hm : A*(y-(r2-d))/d = t*A := by rw [ht]; ring
      rw [hm]
      refine slice hK hC (c := t*r1+(1-t)*q1) (by positivity) (by nlinarith) ?_ ?_
      · refine mem3 hC h1 h5 h5 (w1 := t) (w2 := 1-t) (w3 := 0) t0 (by linarith) le_rfl (by ring) ?_ ?_ <;> simp only
        · ring
        · rw [hty, hue]; ring
      · refine mem3 hC h2 h5 h5 (w1 := t) (w2 := 1-t) (w3 := 0) t0 (by linarith) le_rfl (by ring) ?_ ?_ <;> simp only
        · ring
        · rw [hty, hue]; ring
    · rw [Set.indicator_of_notMem c1, Set.indicator_of_notMem c2, Set.indicator_of_notMem c3, add_zero, zero_add, zero_add]
      exact measure_mono fun x hx => hx.1
  have hOf := (Ov_compact hK (A,0)).measure_lt_top (μ := volume).ne
  have h := ENNReal.toReal_mono hK.measure_lt_top.ne key
  rw [ENNReal.toReal_add (by finiteness) hOf, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  have : A*(1-B) ≤ A*(u+d) := mul_le_mul_of_nonneg_left (by linarith) hA.le
  simp only [measureReal_def]
  linarith

structure Cov (A B : ℝ) (p q z w : ℝ×ℝ) (K : Set (ℝ×ℝ)) : Prop where
  p1 : p ∈ K
  p2 : p + (1,0) ∈ K
  q1 : q ∈ K
  q2 : q + (0,1) ∈ K
  z1 : z ∈ K
  z2 : z + (A,0) ∈ K
  z3 : z - (0,B) ∈ K
  w1 : w ∈ K
  w2 : w - (A,0) ∈ K
  w3 : w + (0,B) ∈ K

open MeasureTheory in
lemma weak {A B : ℝ} (hA : 0 < A) (hA1 : A < 1) (hB : 0 < B) (hB1 : B < 1) (hAB : 1 < A+B) {p q z w : ℝ×ℝ}
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K) (h : Cov A B p q z w K) :
    A*B ≤ (1-(1-A)^2-(1-B)^2) * volume.real K ∧ (A*B = (1-(1-A)^2-(1-B)^2) * volume.real K →
      volume.real (Ov K (A•(1,0))) ≤ (1-A)^2 * volume.real K ∧ volume.real (Ov K (B•(0,1))) ≤ (1-B)^2 * volume.real K) := by
  have o1 := hom_le hK hC hA.le hA1.le h.p1 h.p2
  have o2 := hom_le hK hC hB.le hB1.le h.q1 h.q2
  have e1 : A•((1,0):ℝ×ℝ) = (A,0) := by simp
  have e2 : B•((0,1):ℝ×ℝ) = (0,B) := by simp
  rw [e1] at o1 ⊢
  rw [e2] at o2 ⊢
  by_cases hno : ∀ p, p ∈ K → p+(A,0) ∈ K → p+(0,B) ∈ K → p+(A,B) ∈ K → False
  · have := edge hA hB hK hC (cover hA hB hC h.z1 h.z2 h.z3 h.w1 h.w2 h.w3) hno
    exact ⟨by linarith, fun h => ⟨by linarith, by linarith⟩⟩
  · push Not at hno
    obtain ⟨⟨r1,r2⟩, g1, g2, g3, g4, -⟩ := hno
    obtain ⟨q1,q2⟩ := q
    have hr := rect hK hC hA hB g1 (by simpa using g2) (by simpa using g3) (by simpa using g4) h.q1 (by simpa using h.q2)
    have hr2 : A*(1+B)/2 ≤ (1-(1-A)^2) * volume.real K := by linarith
    have a0 : 0 < 1-(1-A)^2 := by nlinarith
    have b0 : 0 < 1-(1-A)^2-(1-B)^2 := by nlinarith
    have hstr : A*B < (1-(1-A)^2-(1-B)^2) * volume.real K := by
      have s1 : 0 < A*((1-B)*(B^2-(1-A)^2)) := by
        have : 0 < B^2-(1-A)^2 := by nlinarith
        have : 0 < 1-B := by linarith
        positivity
      have s2 := mul_le_mul_of_nonneg_left hr2 b0.le
      by_contra hcon; push Not at hcon
      have s3 := mul_le_mul_of_nonneg_left hcon a0.le
      nlinarith
    exact ⟨hstr.le, fun h => absurd h hstr.ne⟩

lemma ext1 {K : Set (ℝ×ℝ)} {A : ℝ} (hA : 0 < A) (hA1 : A < 1) {p v z : ℝ×ℝ} (hp : p ∈ K) (hpv : p + v ∈ K)
    (hH : AffineMap.homothety p (1-A) '' K = Ov K (A•v)) (hz : z ∈ K) (hz' : z + A•v ∈ K) :
    (z ∈ K.extremePoints ℝ → z = p) ∧ (z + A•v ∈ K.extremePoints ℝ → z + A•v = p + v) := by
  have hzO : z ∈ Ov K (A•v) := ⟨hz, hz'⟩
  rw [← hH] at hzO
  obtain ⟨k, hk, rfl⟩ := hzO
  constructor
  · intro h
    have := (mem_extremePoints.1 h).2 p hp k hk ⟨A, 1-A, hA, by linarith, by ring, by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module⟩
    exact this.1.symm
  · intro h
    have := (mem_extremePoints.1 h).2 (p+v) hpv k hk ⟨A, 1-A, hA, by linarith, by ring, by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module⟩
    exact this.1.symm

lemma uniq {K : Set (ℝ×ℝ)} (hK : IsCompact K) {A : ℝ} (hA : 0 < A) (hA1 : A < 1) {p z : ℝ×ℝ} (hp : p ∈ K)
    (h : AffineMap.homothety p (1-A) '' K = AffineMap.homothety z (1-A) '' K) : z = p := by
  obtain ⟨k, hk, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ (f := fun k : ℝ×ℝ => k.1*(p.1-z.1)+k.2*(p.2-z.2)) (by fun_prop)
  have : AffineMap.homothety p (1-A) k ∈ AffineMap.homothety z (1-A) '' K := h ▸ ⟨k, hk, rfl⟩
  obtain ⟨k', hk', he⟩ := this
  have hm : k'.1*(p.1-z.1)+k'.2*(p.2-z.2) ≤ k.1*(p.1-z.1)+k.2*(p.2-z.2) := hmax hk'
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp at e1 e2
  have hm' := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1-A)
  have e3 : A*((p.1-z.1)^2+(p.2-z.2)^2) ≤ 0 := by
    have t1 : (1-A)*(k'.1-k.1) = A*(p.1-z.1) := by linarith
    have t2 : (1-A)*(k'.2-k.2) = A*(p.2-z.2) := by linarith
    have : A*((p.1-z.1)^2+(p.2-z.2)^2) = (1-A)*(k'.1-k.1)*(p.1-z.1)+(1-A)*(k'.2-k.2)*(p.2-z.2) := by rw [t1,t2]; ring
    linarith
  have e4 : (p.1-z.1)^2+(p.2-z.2)^2 ≤ 0 := by
    by_contra hh; push Not at hh
    linarith [mul_pos hA hh]
  ext
  · nlinarith [sq_nonneg (p.1-z.1), sq_nonneg (p.2-z.2)]
  · nlinarith [sq_nonneg (p.1-z.1), sq_nonneg (p.2-z.2)]

open MeasureTheory in
lemma core {A B : ℝ} (hA : 0 < A) (hA1 : A < 1) (hB : 0 < B) (hB1 : B < 1) (hAB : 1 < A+B) {p q z w : ℝ×ℝ}
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hC : Convex ℝ K) (hi : (interior K).Nonempty) (h : Cov A B p q z w K) :
    A*B < (1-(1-A)^2-(1-B)^2) * volume.real K := by
  have hD : 0 < 1-(1-A)^2-(1-B)^2 := by nlinarith
  obtain ⟨hw1, hw2⟩ := weak hA hA1 hB hB1 hAB hK hC h
  refine lt_of_le_of_ne hw1 fun heq => ?_
  obtain ⟨o1, o2⟩ := hw2 heq
  have H1 : ∀ p, p ∈ K → p + (1,0) ∈ K → AffineMap.homothety p (1-A) '' K = Ov K (A•(1,0)) :=
    fun p a b => hom_eq hK hC hi hA.le hA1 a b o1
  have H2 : ∀ p, p ∈ K → p + (0,1) ∈ K → AffineMap.homothety p (1-B) '' K = Ov K (B•(0,1)) :=
    fun p a b => hom_eq hK hC hi hB.le hB1 a b o2
  have e1 : A•((1,0):ℝ×ℝ) = (A,0) := by simp
  have e2 : B•((0,1):ℝ×ℝ) = (0,B) := by simp
  set F : Set (ℝ×ℝ) := {p, p+(1,0), q, q+(0,1), z, z+(A,0), z-(0,B), w, w-(A,0), w+(0,B)} with hF
  have hFK : F ⊆ K := by
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    exacts [h.p1,h.p2,h.q1,h.q2,h.z1,h.z2,h.z3,h.w1,h.w2,h.w3]
  have hFf : F.Finite := by rw [hF]; exact Set.toFinite _
  have hsub : convexHull ℝ F ⊆ K := convexHull_min hFK hC
  have hcH : IsCompact (convexHull ℝ F) := hFf.isCompact_convexHull (𝕜 := ℝ)
  have hF' := subset_convexHull ℝ F
  have hcov : Cov A B p q z w (convexHull ℝ F) := by
    constructor <;> apply hF' <;> simp [hF]
  have hw3 := (weak hA hA1 hB hB1 hAB hcH (convex_convexHull ℝ F) hcov).1
  rw [heq] at hw3
  have hKF : convexHull ℝ F = K := eq_of_vol hsub hcH hK hC hi (le_of_mul_le_mul_left hw3 hD)
  have hext : K.extremePoints ℝ ⊆ {p, p+(1,0), q, q+(0,1)} := by
    intro x hx
    have hxF : x ∈ F := by
      have : x ∈ (convexHull ℝ F).extremePoints ℝ := by rw [hKF]; exact hx
      exact extremePoints_convexHull_subset this
    have z2 : z + A•((1,0):ℝ×ℝ) ∈ K := by rw [e1]; exact h.z2
    have Z := ext1 hA hA1 h.p1 h.p2 (H1 p h.p1 h.p2) h.z1 z2
    have z3 : z - (0,B) + B•((0,1):ℝ×ℝ) ∈ K := by rw [e2, sub_add_cancel]; exact h.z1
    have Z' := ext1 hB hB1 h.q1 h.q2 (H2 q h.q1 h.q2) h.z3 z3
    have w2 : w - (A,0) + A•((1,0):ℝ×ℝ) ∈ K := by rw [e1, sub_add_cancel]; exact h.w1
    have W := ext1 hA hA1 h.p1 h.p2 (H1 p h.p1 h.p2) h.w2 w2
    have w3 : w + B•((0,1):ℝ×ℝ) ∈ K := by rw [e2]; exact h.w3
    have W' := ext1 hB hB1 h.q1 h.q2 (H2 q h.q1 h.q2) h.w1 w3
    rw [e1] at Z W
    rw [e2] at Z' W'
    rw [sub_add_cancel] at Z' W
    rcases hxF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · simp
    · simp
    · simp
    · left; exact Z.1 hx
    · right; left; exact Z.2 hx
    · right; right; left; exact Z'.1 hx
    · right; left; exact W.2 hx
    · left; exact W.1 hx
    · right; right; right; exact W'.2 hx
  have hK4 : K ⊆ convexHull ℝ {p, p+(1,0), q, q+(0,1)} := by
    conv_lhs => rw [← closure_convexHull_extremePoints hK hC]
    refine closure_minimal (convexHull_mono hext) ?_
    exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨x0,h0⟩ := p
  obtain ⟨v,y0⟩ := q
  have p2 : (x0+1,h0) ∈ K := by simpa using h.p2
  have q2 : (v,y0+1) ∈ K := by simpa using h.q2
  obtain ⟨c1,c2,c3,c4⟩ := crossing hC h.p1 p2 h.q1 q2
    (fun x y a b => by
      have b' : (x,y)+((1,0):ℝ×ℝ) ∈ K := by simpa using b
      have := uniq hK hA hA1 h.p1 ((H1 _ h.p1 h.p2).trans (H1 _ a b').symm)
      simpa using this)
    (fun x y a b => by
      have b' : (x,y)+((0,1):ℝ×ℝ) ∈ K := by simpa using b
      have := uniq hK hB hB1 h.q1 ((H2 _ h.q1 h.q2).trans (H2 _ a b').symm)
      simpa using this)
  have ha := cross_area c1 c2 c3 c4
  have hK4' : K ⊆ convexHull ℝ ({(x0,h0),(x0+1,h0),(v,y0),(v,y0+1)} : Set (ℝ×ℝ)) := by simpa using hK4
  have hle : volume.real K ≤ 1/2 :=
    (measureReal_mono hK4' ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne).trans ha
  have := mul_le_mul_of_nonneg_left hle hD.le
  nlinarith [sq_pos_of_pos (by linarith : 0 < A+B-1)]

open Pointwise Prove2MeMeylenderThalmaierTruncatedSquare in
lemma main_bound (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (K : Set Plane) (hK : IsCompact K) (hC : Convex ℝ K) (hI : (interior K).Nonempty) :
    (coverScale a b K)^2 < 2*area K*area (cutSquare a b) := by
  have hcut := cut_area ha ha' hb hb'
  have hab : a*b < 1 := by nlinarith
  have hV : 0 < area K := by
    unfold area
    rw [ENNReal.toReal_pos_iff]
    exact ⟨(isOpen_interior.measure_pos MeasureTheory.volume hI).trans_le (MeasureTheory.measure_mono interior_subset), hK.measure_lt_top⟩
  have hcut0 : 0 < area (cutSquare a b) := by linarith
  have hs0 : 0 ≤ coverScale a b K := Real.sSup_nonneg fun x hx => hx.1
  rcases hs0.eq_or_lt with hs | hs
  · rw [← hs, zero_pow two_ne_zero]; exact mul_pos (mul_pos two_pos hV) hcut0
  obtain ⟨⟨t1,f1⟩,⟨t2,f2⟩,⟨t3,f3⟩,⟨t4,f4⟩⟩ := scale_attained a b K hK hs
  set s := coverScale a b K with hsdef
  have hL : 0 < cutoff a b := by unfold cutoff; nlinarith
  have hLa : a < cutoff a b := by unfold cutoff; nlinarith
  have hLb : b < cutoff a b := by unfold cutoff; nlinarith
  have hLab : cutoff a b < a + b := by unfold cutoff; nlinarith
  have tr : ∀ t x : ℝ×ℝ, t + s•x ∈ K → s⁻¹•t + x ∈ s⁻¹•K := by
    intro t x hx
    have := Set.smul_mem_smul_set (a := s⁻¹) hx
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this
  have T1 : ((0,0):ℝ×ℝ) ∈ normalTriangle a b := subset_convexHull ℝ _ (by simp)
  have T2 : ((b/cutoff a b,0):ℝ×ℝ) ∈ normalTriangle a b := subset_convexHull ℝ _ (by simp)
  have T3 : ((0,-a/cutoff a b):ℝ×ℝ) ∈ normalTriangle a b := subset_convexHull ℝ _ (by simp)
  have tr0 : ∀ t : ℝ×ℝ, t + s•((0,0):ℝ×ℝ) ∈ K → s⁻¹•t ∈ s⁻¹•K := by
    intro t ht
    have h := tr t _ ht
    have e : s⁻¹•t + ((0,0):ℝ×ℝ) = s⁻¹•t := add_zero _
    rwa [e] at h
  have hcov : Cov (b/cutoff a b) (a/cutoff a b) (s⁻¹•t1) (s⁻¹•t2) (s⁻¹•t3) (s⁻¹•t4) (s⁻¹•K) := by
    constructor
    · exact tr0 _ (f1 (0,0) (by simp [horizontal]))
    · exact tr _ _ (f1 (1,0) (by simp [horizontal]))
    · exact tr0 _ (f2 (0,0) (by simp [vertical]))
    · exact tr _ _ (f2 (0,1) (by simp [vertical]))
    · exact tr0 _ (f3 _ T1)
    · exact tr _ _ (f3 _ T2)
    · have := tr _ _ (f3 _ T3)
      convert this using 1
      rw [sub_eq_add_neg]; congr 1; ext <;> simp [neg_div]
    · exact tr0 _ (f4 _ ⟨_, T1, by simp⟩)
    · have := tr _ _ (f4 _ ⟨_, T2, rfl⟩)
      rw [sub_eq_add_neg]; exact this
    · have := tr _ _ (f4 _ ⟨_, T3, rfl⟩)
      convert this using 1
      congr 1; ext <;> simp [neg_div]
  have hint : (interior (s⁻¹•K)).Nonempty := by
    rw [interior_smul₀ (inv_ne_zero hs.ne')]; exact hI.smul_set
  have hmain := core (div_pos hb hL) ((div_lt_one hL).2 hLb) (div_pos ha hL) ((div_lt_one hL).2 hLa)
    (by rw [← add_div, one_lt_div hL]; linarith) (hK.smul s⁻¹) (hC.smul s⁻¹) hint hcov
  have hvol : MeasureTheory.volume.real (s⁻¹•K) = (s⁻¹)^2 * area K := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_smul]
    simp [area]
    left; positivity
  rw [hvol] at hmain
  have hD : 1-(1-b/cutoff a b)^2-(1-a/cutoff a b)^2 = (2-a*b)*(b/cutoff a b*(a/cutoff a b)) := by
    field_simp
    unfold cutoff; ring
  have hP : 0 < b/cutoff a b*(a/cutoff a b) := mul_pos (div_pos hb hL) (div_pos ha hL)
  rw [hD] at hmain
  have h1 : 1 < (2-a*b)*((s⁻¹)^2 * area K) := by
    by_contra hh; push Not at hh
    have := mul_le_mul_of_nonneg_left hh hP.le
    linarith
  have h2 : s^2 < (2-a*b)*area K := by
    have := mul_lt_mul_of_pos_left h1 (pow_pos hs 2)
    have e : s^2*((2-a*b)*((s⁻¹)^2 * area K)) = (2-a*b)*area K := by field_simp
    rw [e] at this; linarith
  have h3 := mul_le_mul_of_nonneg_left hcut hV.le
  linarith

end Prove2MeMeylenderThalmaierTruncatedSquare.Proof_strict_universal_bound

open Prove2MeMeylenderThalmaierTruncatedSquare.Proof_strict_universal_bound

theorem Prove2MeMeylenderThalmaierTruncatedSquare.strict_universal_bound (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (K : Set Plane) (hK : IsCompact K) (hC : Convex ℝ K) (hI : (interior K).Nonempty) :
    (coverScale a b K)^2 < 2*area K*area (cutSquare a b) := by
  exact main_bound a b ha ha' hb hb' K hK hC hI
