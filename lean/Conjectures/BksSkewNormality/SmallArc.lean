-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksSkewNormality.Hook
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
/-!
# The characteristic function of the major index of a straight shape near zero

Copyright 2026 Jaaaayden.  Released under the Apache License, Version 2.0; see
`integrations/mission-proofs/LICENSE`.

Taken from the straight-shape part of `integrations/mission-proofs/uniform_bound.lean`, where the
production of the proof is described.  Changes: narrower imports, the namespace, and
the definitions of `Conjectures.BksSkewNormality.Defs`.
-/

open scoped Classical
open Filter Topology

namespace BksSkewNormality.Straight

lemma sin_exp (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖Complex.sin w - (w - w^3/6)‖ ≤ ‖w‖^5 := by
  have h1 := Complex.exp_bound (x := w * Complex.I) (by simpa using hw) (n := 5) (by norm_num)
  have h2 := Complex.exp_bound (x := -w * Complex.I) (by simpa using hw) (n := 5) (by norm_num)
  have h3 : Complex.sin w - (w - w^3/6) = (Complex.I/2) * ((Complex.exp (-w * Complex.I) - ∑ m ∈ Finset.range 5, (-w * Complex.I)^m / (m.factorial : ℂ)) -
      (Complex.exp (w * Complex.I) - ∑ m ∈ Finset.range 5, (w * Complex.I)^m / (m.factorial : ℂ))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    unfold Complex.sin
    push_cast
    ring_nf
    simp only [show Complex.I^4 = 1 from Complex.I_pow_four, Complex.I_sq]
    ring
  rw [h3, norm_mul]
  have h4 : ‖Complex.I/2‖ = 1/2 := by simp
  rw [h4]
  have h5 : ‖w * Complex.I‖ = ‖w‖ := by simp
  have h6 : ‖-w * Complex.I‖ = ‖w‖ := by simp
  rw [h5] at h1
  rw [h6] at h2
  norm_num [Nat.factorial] at h1 h2
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
  norm_num [Nat.factorial]
  have : 0 ≤ ‖w‖^5 := by positivity
  linarith

lemma one_sub_exp (w : ℂ) (hw : ‖w‖ ≤ 1) : ∃ e : ℂ, ‖e‖ ≤ ‖w‖^4 ∧
    1 - Complex.exp (Complex.I * w) = -Complex.I * w * Complex.exp (Complex.I * w / 2) * Complex.exp (-w^2/24 + e) := by
  by_cases h0 : w = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  set x : ℂ := Complex.sin (w/2) / (w/2) - 1 with hx
  have hn : ‖w/2‖ = ‖w‖/2 := by simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h1 := sin_exp (w/2) (by rw [hn]; linarith)
  rw [hn] at h1
  have h2 : ‖x + w^2/24‖ ≤ ‖w‖^4/16 := by
    have : x + w^2/24 = (Complex.sin (w/2) - (w/2 - (w/2)^3/6)) / (w/2) := by
      rw [hx]; field_simp; ring
    rw [this, norm_div, hn, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h24 : ‖w^2/24‖ = ‖w‖^2/24 := by simp
  have hw2 : ‖w‖^4 ≤ ‖w‖^2 := pow_le_pow_of_le_one hw0.le hw (by norm_num)
  have hw3 : ‖w‖^2 ≤ 1 := pow_le_one₀ hw0.le hw
  have hw4 : 0 ≤ ‖w‖^2 := by positivity
  have h3 : ‖x‖ ≤ ‖w‖^2/4 := by
    calc ‖x‖ = ‖(x + w^2/24) - w^2/24‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [h24]; linarith
  have h4 : ‖x‖ < 1 := by linarith
  have h5 := Complex.norm_log_one_add_sub_self_le h4
  refine ⟨Complex.log (1 + x) + w^2/24, ?_, ?_⟩
  · have e : Complex.log (1+x) + w^2/24 = (Complex.log (1+x) - x) + (x + w^2/24) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h6 : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h7 : ‖x‖^2 ≤ ‖w‖^4/16 := by
      calc ‖x‖^2 ≤ (‖w‖^2/4)^2 := by gcongr
        _ = _ := by ring
    have h8 : ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 ≤ (‖w‖^4/16) * 2 / 2 := by gcongr
    have : 0 ≤ ‖w‖^4 := by positivity
    linarith
  · have h1x : 1 + x ≠ 0 := by
      intro h
      have : x = -1 := by linear_combination h
      rw [this] at h4; simp at h4
    have : -w^2/24 + (Complex.log (1 + x) + w^2/24) = Complex.log (1+x) := by ring
    rw [this, Complex.exp_log h1x]
    have h9 : 1 + x = Complex.sin (w/2) / (w/2) := by rw [hx]; ring
    rw [h9]
    have e1 : Complex.exp (Complex.I * w) = Complex.exp (Complex.I * w/2) * Complex.exp (Complex.I * w/2) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (Complex.I * w/2) * Complex.exp (-(w/2) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have e3 : Complex.exp (w/2 * Complex.I) = Complex.exp (Complex.I * w/2) := by ring_nf
    unfold Complex.sin
    rw [e3, e1]
    generalize Complex.exp (Complex.I * w/2) = E at *
    generalize Complex.exp (-(w/2) * Complex.I) = E' at *
    have : -Complex.I * w * E * ((E' - E) * Complex.I / 2 / (w/2)) = -(Complex.I * Complex.I) * (E * E' - E * E) := by
      field_simp
    rw [this, Complex.I_mul_I, e2]; ring
structure SD (s : Finset (ℕ × ℕ)) (l : ℕ) (lam cn : ℕ → ℕ) : Prop where
  shp : Shp l lam s
  anti : ∀ i j, i ≤ j → j < l → lam j ≤ lam i
  col : ∀ i j, (i, j) ∈ s ↔ i < cn j
  canti : ∀ i j, i ≤ j → cn j ≤ cn i
  zero : (0, 0) ∈ s
  long : cn 0 ≤ lam 0

lemma longest_eq {s : Finset (ℕ × ℕ)} {l : ℕ} {lam cn : ℕ → ℕ} (h : Shp l lam s)
    (hl : ∀ i j, i ≤ j → j < l → lam j ≤ lam i) (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j) (hca : ∀ i j, i ≤ j → cn j ≤ cn i)
    (h0 : (0, 0) ∈ s) : longest s = max (lam 0) (cn 0) := by
  have hr : ∀ i, i < l → (s.filter fun q => q.1 = i).card = lam i := by
    intro i hi
    have : (s.filter fun a => a.1 = i) = (Finset.range (lam i)).image (fun j => (i, j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, h a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, h2, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨hi, hj⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range]
  have hcc : ∀ j, (s.filter fun q => q.2 = j).card = cn j := by
    intro j
    have : (s.filter fun a => a.2 = j) = (Finset.range (cn j)).image (fun i => (i, j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, hc a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨a, h1, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_range]
  unfold longest
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨a, b⟩ hab
    have h1 := ((h a b).1 hab).1
    dsimp only
    rw [hr a h1, hcc b]
    exact max_le_max (hl 0 a (Nat.zero_le _) h1) (hca 0 b (Nat.zero_le _))
  · have := Finset.le_sup (f := fun p : ℕ × ℕ => max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card) h0
    dsimp only at this
    rwa [hr 0 ((h 0 0).1 h0).1, hcc 0] at this

lemma exists_SD (s : Finset (ℕ × ℕ)) (hs : straight s) (hne : s.Nonempty) : ∃ (s' : Finset (ℕ × ℕ)) (l : ℕ) (lam cn : ℕ → ℕ),
    SD s' l lam cn ∧ s'.card = s.card ∧ longest s = lam 0 ∧
      (∀ z : ℂ, ∏ p ∈ s', (1 - z ^ hk s' p) = ∏ p ∈ s, (1 - z ^ hk s p)) ∧
        s'.val.map (hk s') = s.val.map (hk s) := by
  suffices H : ∃ (s' : Finset (ℕ × ℕ)) (l : ℕ) (lam cn : ℕ → ℕ),
      SD s' l lam cn ∧ s'.card = s.card ∧ longest s = lam 0 ∧
        s'.val.map (hk s') = s.val.map (hk s) by
    obtain ⟨s', l, lam, cn, h1, h2, h3, h4⟩ := H
    refine ⟨s', l, lam, cn, h1, h2, h3, fun z => ?_, h4⟩
    have := congrArg (fun M => (M.map fun h => 1 - z ^ h).prod) h4
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this
  obtain ⟨p, hp⟩ := hne
  have h0 : (0, 0) ∈ s := hs p hp _ (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
  obtain ⟨l, lam, cn, h, hl, hc, hca⟩ := shape_data s hs
  have hlong := longest_eq h hl hc hca h0
  rcases le_total (cn 0) (lam 0) with hle | hle
  · exact ⟨s, l, lam, cn, ⟨h, hl, hc, hca, h0, hle⟩, rfl, by rw [hlong, max_eq_left hle], rfl⟩
  · have hmem : ∀ a b, (a, b) ∈ s.image Prod.swap ↔ (b, a) ∈ s := by
      intro a b
      simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x, y, h1, rfl, rfl⟩; exact h1
      · intro h; exact ⟨b, a, h, rfl, rfl⟩
    have hs' : straight (s.image Prod.swap) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
      rw [hmem] at hab ⊢
      exact hs _ hab _ (Prod.mk_le_mk.2 (Prod.mk_le_mk.1 hcd).symm)
    obtain ⟨l', lam', cn', h', hl', hc', hca'⟩ := shape_data _ hs'
    have h0' : (0, 0) ∈ s.image Prod.swap := (hmem 0 0).2 h0
    have e1 : cn' 0 = lam 0 := by
      have hA : ∀ i, i < cn' 0 ↔ i < lam 0 := by
        intro i; rw [← hc', hmem, h]; have := ((h 0 0).1 h0).1; tauto
      have h1 := hA (cn' 0); have h2 := hA (lam 0); omega
    have e2 : lam' 0 = cn 0 := by
      have hA : ∀ i, i < lam' 0 ↔ i < cn 0 := by
        intro i; rw [← hc, ← hmem, h']; have := ((h' 0 0).1 h0').1; tauto
      have h1 := hA (lam' 0); have h2 := hA (cn 0); omega
    refine ⟨s.image Prod.swap, l', lam', cn', ⟨h', hl', hc', hca', h0', by omega⟩,
      Finset.card_image_of_injective _ Prod.swap_injective, by rw [hlong, max_eq_right hle, e2], ?_⟩
    rw [Finset.image_val_of_injOn (Prod.swap_injective.injOn), Multiset.map_map]
    apply Multiset.map_congr rfl
    rintro ⟨a, b⟩ hab
    unfold hk
    rw [Function.comp_apply, Nat.add_right_cancel_iff]
    rw [← Finset.card_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨c, d⟩
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨x', y', h1, rfl, rfl⟩, h2⟩, rfl, rfl⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨d, c, ⟨⟨c, d, h1, rfl, rfl⟩, h2.symm⟩, rfl, rfl⟩

def SS (s : Finset (ℕ × ℕ)) (L : ℕ) : Finset ℕ := (Finset.range s.card).image (· + 1) \ (Finset.range L).image (fun j => hk s (0, j))
def nu (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := s.filter fun p => p.1 ≠ 0

lemma SD.mem0 {s l lam cn} (h : SD s l lam cn) (j : ℕ) : (0, j) ∈ s ↔ j < lam 0 := by
  rw [h.shp]; have := ((h.shp 0 0).1 h.zero).1; tauto

lemma SD.hk0 {s l lam cn} (h : SD s l lam cn) {j : ℕ} (hj : j < lam 0) :
    hk s (0, j) = (lam 0 - j) + (cn j - 1) ∧ 1 ≤ cn j := by
  have hm := (h.mem0 j).2 hj
  have h1 := (h.col 0 j).1 hm
  rw [hk_eq h.shp h.col hm]; omega

lemma SD.colcard {s l lam cn} (h : SD s l lam cn) : s.card = ∑ j ∈ Finset.range (lam 0), cn j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range (lam 0))]
  · apply Finset.sum_congr rfl
    intro i hi
    have : (s.filter fun a => a.2 = i) = (Finset.range (cn i)).image (fun j => (j, i)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, h.col a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨a, h1, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_range]
  · rintro ⟨a, b⟩ hab
    have h1 := (h.col a b).1 hab
    have h2 := (h.col 0 b).2 (by omega)
    simpa using (h.mem0 b).1 h2

lemma SD.legsum {s l lam cn} (h : SD s l lam cn) : s.card = lam 0 + ∑ j ∈ Finset.range (lam 0), (cn j - 1) := by
  rw [h.colcard]
  have : ∑ j ∈ Finset.range (lam 0), cn j = ∑ j ∈ Finset.range (lam 0), (1 + (cn j - 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have := (h.hk0 (Finset.mem_range.1 hj)).2
    omega
  rw [this, Finset.sum_add_distrib]; simp

lemma SD.hkinj {s l lam cn} (h : SD s l lam cn) : Set.InjOn (fun j => hk s (0, j)) (Finset.range (lam 0)) := by
  intro a ha b hb hab
  have ha := Finset.mem_range.1 ha
  have hb := Finset.mem_range.1 hb
  dsimp only at hab
  have h1 := h.hk0 ha
  have h2 := h.hk0 hb
  rcases le_total a b with h3 | h3
  · have := h.canti _ _ h3; omega
  · have := h.canti _ _ h3; omega

lemma SD.hkle {s l lam cn} (h : SD s l lam cn) {j : ℕ} (hj : j < lam 0) : hk s (0, j) ≤ s.card := by
  have h1 := h.hk0 hj
  have h2 := h.legsum
  have h3 := Finset.single_le_sum (f := fun j => cn j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  omega

lemma SD.sub {s l lam cn} (h : SD s l lam cn) :
    (Finset.range (lam 0)).image (fun j => hk s (0, j)) ⊆ (Finset.range s.card).image (· + 1) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  have h1 := h.hkle (Finset.mem_range.1 hj)
  have h2 := h.hk0 (Finset.mem_range.1 hj)
  have := Finset.mem_range.1 hj
  exact Finset.mem_image.2 ⟨hk s (0, j) - 1, Finset.mem_range.2 (by omega), by omega⟩

lemma SD.cardS {s l lam cn} (h : SD s l lam cn) : (SS s (lam 0)).card = s.card - lam 0 := by
  unfold SS
  rw [Finset.card_sdiff_of_subset h.sub, Finset.card_image_of_injOn h.hkinj,
    Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range, Finset.card_range]

lemma SD.row0 {s l lam cn} (h : SD s l lam cn) : s.filter (fun p => ¬ p.1 ≠ 0) = (Finset.range (lam 0)).image (fun j => (0, j)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_not]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨b, (h.mem0 b).1 h1, rfl, rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨(h.mem0 _).2 hj, rfl⟩

lemma SD.cardnu {s l lam cn} (h : SD s l lam cn) : (nu s).card = s.card - lam 0 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun p => p.1 ≠ 0)
  rw [h.row0, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range] at h1
  unfold nu; omega

lemma SD.sumS {s l lam cn} (h : SD s l lam cn) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range s.card, f (j+1) - ∑ p ∈ s, f (hk s p) = ∑ j ∈ SS s (lam 0), f j - ∑ p ∈ nu s, f (hk s p) := by
  have h1 := Finset.sum_sdiff (f := f) h.sub
  rw [Finset.sum_image h.hkinj, Finset.sum_image (fun a _ b _ hab => add_left_injective 1 hab)] at h1
  have h2 := Finset.sum_filter_add_sum_filter_not s (fun p => p.1 ≠ 0) (fun p => f (hk s p))
  rw [h.row0, Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).2)] at h2
  unfold SS nu
  linarith

lemma SD.prodS {s l lam cn} (h : SD s l lam cn) (f : ℕ → ℂ) :
    (∏ j ∈ Finset.range s.card, f (j+1)) * ∏ p ∈ nu s, f (hk s p) = (∏ j ∈ SS s (lam 0), f j) * ∏ p ∈ s, f (hk s p) := by
  have h1 := Finset.prod_sdiff (f := f) h.sub
  rw [Finset.prod_image h.hkinj, Finset.prod_image (fun a _ b _ hab => add_left_injective 1 hab)] at h1
  have h2 := Finset.prod_filter_mul_prod_filter_not s (fun p => p.1 ≠ 0) (fun p => f (hk s p))
  rw [h.row0, Finset.prod_image (fun a _ b _ hab => (Prod.mk.inj hab).2)] at h2
  unfold SS nu
  rw [← h1, ← h2]; ring

lemma SD.Sle {s l lam cn} (_h : SD s l lam cn) {j : ℕ} (hj : j ∈ SS s (lam 0)) : 1 ≤ j ∧ j ≤ s.card := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hj).1
  have := Finset.mem_range.1 hi
  omega

lemma hk_pos (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : 1 ≤ hk s p := by unfold hk; omega

lemma hk_le_two {s l lam cn} (h : SD s l lam cn) {p : ℕ × ℕ} (hp : p ∈ s) : hk s p ≤ 2 * lam 0 ∧ hk s p ≤ lam p.1 + cn p.2 := by
  obtain ⟨i, j⟩ := p
  have h1 := (h.shp i j).1 hp
  have h2 := (h.col i j).1 hp
  rw [hk_eq h.shp h.col hp]
  have h3 := h.anti 0 i (Nat.zero_le _) h1.1
  have h4 := h.canti 0 j (Nat.zero_le _)
  have h5 := h.long
  dsimp only
  omega

noncomputable def rk (A : Finset (ℕ ×ₗ ℕ)) (p : ℕ ×ₗ ℕ) : ℕ := (A.filter fun q => p ≤ q).card

lemma rk_sum (A : Finset (ℕ ×ₗ ℕ)) : ∑ p ∈ A, (rk A p)^2 = ∑ j ∈ Finset.range A.card, (j+1)^2 := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert a A ha ih =>
    have hna : a ∉ A := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert hna, Finset.card_insert_of_notMem hna, Finset.sum_range_succ, ← ih, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      unfold rk
      rw [Finset.filter_insert, ite_eq_right (not_le.2 (ha p hp))]
    · unfold rk
      rw [Finset.filter_true_of_mem, Finset.card_insert_of_notMem hna]
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · exact (ha q hq).le

lemma nu_hk (s : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (hp : p ∈ nu s) : hk s p ≤ rk ((nu s).map toLex.toEmbedding) (toLex p) := by
  unfold hk rk
  have hp' := Finset.mem_filter.1 hp
  rw [← Finset.card_insert_of_notMem (a := p) (by simp)]
  apply Finset.card_le_card_of_injOn toLex
  · intro q hq
    have hq := Finset.mem_insert.1 (Finset.mem_coe.1 hq)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding]
    rcases hq with rfl | hq
    · exact ⟨⟨q, hp, rfl⟩, le_rfl⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      refine ⟨⟨q, Finset.mem_filter.2 ⟨h1, ?_⟩, rfl⟩, ?_⟩
      · have := hp'.2
        omega
      · rw [Prod.Lex.toLex_le_toLex]
        omega
  · intro a _ b _ hab; exact toLex.injective hab

lemma nu_sq (s : Finset (ℕ × ℕ)) : ∑ p ∈ nu s, (hk s p)^2 ≤ ∑ j ∈ Finset.range (nu s).card, (j+1)^2 := by
  have := rk_sum ((nu s).map toLex.toEmbedding)
  rw [Finset.card_map, Finset.sum_map] at this
  rw [← this]
  apply Finset.sum_le_sum
  intro p hp
  exact Nat.pow_le_pow_left (nu_hk s hp) 2

lemma nu_le (s : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (hp : p ∈ nu s) : hk s p ≤ (nu s).card := by
  refine (nu_hk s hp).trans ?_
  unfold rk
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_map])

lemma sq_sum (n : ℕ) : ∑ j ∈ Finset.range n, ((j:ℝ)+1)^2 = (n:ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

noncomputable def Dl (s : Finset (ℕ × ℕ)) (L : ℕ) : ℝ := ∑ j ∈ SS s L, (j:ℝ)^2 - ∑ p ∈ nu s, (hk s p : ℝ)^2

lemma Dl_upper {s l lam cn} (h : SD s l lam cn) : Dl s (lam 0) ≤ ((s.card - lam 0 : ℕ):ℝ) * (s.card:ℝ)^2 := by
  unfold Dl
  have h1 : ∑ j ∈ SS s (lam 0), (j:ℝ)^2 ≤ (SS s (lam 0)).card • (s.card:ℝ)^2 := by
    apply Finset.sum_le_card_nsmul
    intro j hj
    have := (h.Sle hj).2
    gcongr
  rw [h.cardS, nsmul_eq_mul] at h1
  have h2 : 0 ≤ ∑ p ∈ nu s, (hk s p : ℝ)^2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith

lemma Dl_lower {s l lam cn} (h : SD s l lam cn) (hn : 16 ≤ s.card) :
    ((s.card - lam 0 : ℕ):ℝ) * (s.card:ℝ)^2 / 12 ≤ Dl s (lam 0) := by
  have hn' : (16:ℝ) ≤ s.card := by exact_mod_cast hn
  have hle : lam 0 ≤ s.card := by have := h.legsum; omega
  have hD := h.sumS (fun j => (j:ℝ)^2)
  have hsq := sq_sum s.card
  push_cast at hD
  rw [hsq] at hD
  have hm : ((s.card - lam 0 : ℕ):ℝ) = s.card - lam 0 := by push_cast [hle]; ring
  unfold Dl
  by_cases hc : 4 * lam 0 ≤ s.card
  · have hc' : 4 * (lam 0:ℝ) ≤ s.card := by exact_mod_cast hc
    have h1 : ∑ p ∈ s, (hk s p : ℝ)^2 ≤ s.card • (2*(lam 0:ℝ))^2 := by
      apply Finset.sum_le_card_nsmul
      intro p hp
      have : (hk s p : ℝ) ≤ 2 * lam 0 := by exact_mod_cast (hk_le_two h hp).1
      gcongr
    rw [nsmul_eq_mul] at h1
    have h2 : (2*(lam 0:ℝ))^2 ≤ (s.card/2:ℝ)^2 := by gcongr; linarith
    have h3 : (s.card:ℝ) * (2*(lam 0:ℝ))^2 ≤ s.card * (s.card/2:ℝ)^2 := by gcongr
    rw [← hD, hm]
    have h4 : 0 ≤ (lam 0:ℝ) * (s.card:ℝ)^2 := by positivity
    nlinarith
  · have hc' : (s.card:ℝ) ≤ 4 * (lam 0:ℝ) := by exact_mod_cast (not_le.1 hc).le
    have hnu : ∑ p ∈ nu s, (hk s p : ℝ)^2 ≤ ∑ j ∈ Finset.range (s.card - lam 0), ((j:ℝ)+1)^2 := by
      have := nu_sq s
      rw [h.cardnu] at this
      exact_mod_cast this
    rw [sq_sum, hm] at hnu
    have h1 := Finset.sum_sdiff (f := fun j : ℕ => (j:ℝ)^2) h.sub
    rw [Finset.sum_image h.hkinj, Finset.sum_image (fun a _ b _ hab => add_left_injective 1 hab)] at h1
    push_cast at h1
    rw [hsq] at h1
    have h2 : ∑ j ∈ Finset.range (lam 0), (hk s (0, j) : ℝ)^2 ≤ ∑ j ∈ Finset.range (lam 0), ((((lam 0 - 1 - j : ℕ):ℝ)+1)^2 + 2 * s.card * ((cn j - 1 : ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj := Finset.mem_range.1 hj
      have h3 := h.hkle hj
      have h4 := (h.hk0 hj).1
      have h5 : hk s (0, j) = (lam 0 - 1 - j) + 1 + (cn j - 1) := by omega
      have h6 : ((lam 0 - 1 - j : ℕ):ℝ) + 1 + ((cn j - 1 : ℕ):ℝ) ≤ s.card := by exact_mod_cast h5 ▸ h3
      have h7 : (hk s (0, j):ℝ) = ((lam 0 - 1 - j : ℕ):ℝ) + 1 + ((cn j - 1 : ℕ):ℝ) := by exact_mod_cast h5
      rw [h7]
      have h8 : (0:ℝ) ≤ ((cn j - 1 : ℕ):ℝ) := Nat.cast_nonneg _
      have h9 : (0:ℝ) ≤ ((lam 0 - 1 - j : ℕ):ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => ((j:ℝ)+1)^2) (lam 0), sq_sum, ← Finset.mul_sum] at h2
    have h3 : ∑ j ∈ Finset.range (lam 0), ((cn j - 1 : ℕ):ℝ) = s.card - lam 0 := by
      have := h.legsum
      have h' : (s.card:ℝ) = lam 0 + ∑ j ∈ Finset.range (lam 0), ((cn j - 1 : ℕ):ℝ) := by exact_mod_cast this
      linarith
    rw [h3] at h2
    have hS : ∑ j ∈ SS s (lam 0), (j:ℝ)^2 = ∑ x ∈ (Finset.range s.card).image (· + 1) \ (Finset.range (lam 0)).image (fun j => hk s (0, j)), (x:ℝ)^2 := rfl
    rw [hm, hS]
    have hle' : (lam 0:ℝ) ≤ s.card := by exact_mod_cast hle
    generalize (lam 0:ℝ) = L at *
    generalize (s.card:ℝ) = n at *
    obtain ⟨m, hm'⟩ : ∃ m, m = n - L := ⟨_, rfl⟩
    have hL : L = n - m := by linarith
    subst hL
    have hm0 : 0 ≤ m := by linarith
    have h5 : m * n^2/12 ≤ m*(n-m)*(n+1) - 2*n*m := by
      have h6 : n/4*(n+1) ≤ (n-m)*(n+1) := by gcongr; linarith
      have h7 : n^2/12 ≤ n/4*(n+1) - 2*n := by nlinarith
      have := mul_le_mul_of_nonneg_left (h7.trans (sub_le_sub_right h6 _)) hm0
      linarith
    nlinarith

lemma generic_dense : Dense {w : ℂ | w ≠ 0 ∧ ∀ k : ℕ, w^(k+1) ≠ 1} := by
  have hc : Set.Countable ({0} ∪ ⋃ k : ℕ, {w : ℂ | w^(k+1) = 1}) := by
    apply Set.Countable.union (Set.countable_singleton 0)
    apply Set.countable_iUnion
    intro k
    apply Set.Finite.countable
    apply Set.Finite.subset (Multiset.finite_toSet (Polynomial.nthRoots (k+1) (1:ℂ)))
    intro w hw
    exact (Polynomial.mem_nthRoots (Nat.succ_pos k)).2 hw
  have := hc.dense_compl ℝ
  convert this using 1
  ext w
  simp

noncomputable def FF (s : Diagram) (w : ℂ) : ℂ := ∑ f ∈ tabs s, w ^ major f

lemma hook_all (s : Diagram) (hs : straight s) : ∀ w : ℂ,
    FF s w * ∏ p ∈ s, (1 - w ^ hk s p) = w ^ (∑ p ∈ s, p.1) * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)) := by
  have hb := hook_formula_gen s hs
  set b := ∑ p ∈ s, p.1
  intro w
  have := Continuous.ext_on generic_dense (f := fun w => FF s w * ∏ p ∈ s, (1 - w ^ hk s p))
    (g := fun w => w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)))
    (by unfold FF; fun_prop) (by fun_prop) (by
      intro w hw
      have := hb w hw.1 hw.2
      rw [← tabs_sum] at this
      exact this)
  exact congrFun this w

lemma hook_red {s0 : Diagram} {s l lam cn} (h0 : straight s0) (h : SD s l lam cn) (hc : s.card = s0.card)
    (hp : ∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) :
    (∀ w : ℂ, FF s0 w * ∏ p ∈ s, (1 - w ^ hk s p) =
      w ^ (∑ p ∈ s0, p.1) * ∏ j ∈ Finset.range s.card, (1 - w^(j+1))) ∧
    ∀ w : ℂ, FF s0 w * ∏ p ∈ nu s, (1 - w ^ hk s p) = w ^ (∑ p ∈ s0, p.1) * ∏ j ∈ SS s (lam 0), (1 - w^j) := by
  have hb := hook_all s0 h0
  set b := ∑ p ∈ s0, p.1
  have hb' : ∀ w : ℂ, FF s0 w * ∏ p ∈ s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)) := by
    intro w; rw [hp, hc]; exact hb w
  refine ⟨hb', fun w => ?_⟩
  have := Continuous.ext_on generic_dense (f := fun w => FF s0 w * ∏ p ∈ nu s, (1 - w ^ hk s p))
    (g := fun w => w ^ b * ∏ j ∈ SS s (lam 0), (1 - w^j))
    (by unfold FF; fun_prop) (by fun_prop) (by
      intro w hw
      have hne : ∏ p ∈ s, (1 - w ^ hk s p) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro p _
        have := hw.2 (hk s p - 1)
        rw [Nat.sub_add_cancel (hk_pos s p)] at this
        exact sub_ne_zero.2 this.symm
      apply mul_right_cancel₀ hne
      have h1 := h.prodS (fun j => 1 - w^j)
      have h2 := hb' w
      dsimp only at h1 ⊢
      linear_combination (∏ p ∈ nu s, (1 - w ^ hk s p)) * h2 + w^b * h1)
  exact congrFun this w

lemma prod_rep {ι : Type} (A : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ a ∈ A, g a ≤ n) (z : ℂ) (hz : ‖z‖ * n ≤ 1) :
    ∃ E : ℂ, ‖E‖ ≤ A.card * (n:ℝ)^4 * ‖z‖^4 ∧ ∏ a ∈ A, (1 - Complex.exp (Complex.I * z) ^ g a) =
      (-Complex.I * z)^A.card * ((∏ a ∈ A, (g a:ℝ) : ℝ):ℂ) * Complex.exp (Complex.I * z * ((∑ a ∈ A, (g a:ℝ) : ℝ):ℂ) / 2) *
        Complex.exp (-((∑ a ∈ A, (g a:ℝ)^2 : ℝ):ℂ) * z^2/24 + E) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨E, hE, hA⟩ := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    have hga : (g a:ℝ) ≤ n := by exact_mod_cast hg a (Finset.mem_insert_self _ _)
    have hn : ‖(g a:ℂ) * z‖ ≤ n * ‖z‖ := by
      rw [norm_mul, Complex.norm_natCast]; gcongr
    obtain ⟨e, he, h1⟩ := one_sub_exp ((g a:ℂ) * z) (by linarith)
    refine ⟨E + e, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha]
      have : ‖(g a:ℂ) * z‖^4 ≤ (n * ‖z‖)^4 := by gcongr
      have h3 := norm_add_le E e
      push_cast
      rw [mul_pow] at this
      linarith
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hA]
      have e1 : Complex.exp (Complex.I * z) ^ g a = Complex.exp (Complex.I * ((g a:ℂ) * z)) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [e1, h1]
      push_cast
      have e2 : Complex.exp (Complex.I * z * ((g a:ℂ) + ∑ x ∈ A, (g x:ℂ)) / 2) = Complex.exp (Complex.I * ((g a:ℂ) * z)/2) * Complex.exp (Complex.I * z * (∑ x ∈ A, (g x:ℂ)) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      have e3 : Complex.exp (-((g a:ℂ)^2 + ∑ x ∈ A, (g x:ℂ)^2) * z^2/24 + (E + e)) = Complex.exp (-((g a:ℂ) * z)^2/24 + e) * Complex.exp (-(∑ x ∈ A, (g x:ℂ)^2) * z^2/24 + E) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [e2, e3, pow_succ]
      ring

lemma lim0 {A : ℂ} {K τ : ℝ} (hτ : 0 < τ) (h : ∀ t : ℝ, 0 < t → t ≤ τ → ‖A‖ ≤ K * t) : A = 0 := by
  by_contra hA
  have h0 : 0 < ‖A‖ := norm_pos_iff.2 hA
  have h1 := h τ hτ le_rfl
  have hK : 0 < K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hK) hτ.le
    linarith
  have h2 := h (min τ (‖A‖/(2*K))) (lt_min hτ (by positivity)) (min_le_left _ _)
  have h3 : K * min τ (‖A‖/(2*K)) ≤ K * (‖A‖/(2*K)) := by gcongr; exact min_le_right _ _
  have h4 : K * (‖A‖/(2*K)) = ‖A‖/2 := by field_simp
  linarith

lemma poly3 {A B C : ℂ} {K τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t ≤ τ → ‖A + B * t + C * t^2‖ ≤ K * t^3) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hnt : ∀ t : ℝ, 0 < t → ‖(t:ℂ)‖ = t := fun t ht => by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hA : A = 0 := by
    apply lim0 (K := K + ‖B‖ + ‖C‖) hτ
    intro t ht ht1
    have h1 := h t ht ht1
    have h2 : A = (A + B * t + C * t^2) - B * t - C * t^2 := by ring
    have h3 : ‖A‖ ≤ K*t^3 + ‖B‖*t + ‖C‖*t^2 := by
      calc ‖A‖ = ‖(A + B * t + C * t^2) - B * t - C * t^2‖ := by rw [← h2]
        _ ≤ ‖A + B * t + C * t^2‖ + ‖B*t‖ + ‖C*t^2‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ _ := by rw [norm_mul, norm_mul, norm_pow, hnt t ht]; linarith
    have h4 : t^2 ≤ t := by nlinarith
    have h5 : t^3 ≤ t := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hK
    have h7 := mul_le_mul_of_nonneg_left h4 (norm_nonneg C)
    linarith
  subst hA
  have hB : B = 0 := by
    apply lim0 (K := K + ‖C‖) hτ
    intro t ht ht1
    have h1 := h t ht ht1
    have h2 : B * t = (0 + B * t + C * t^2) - C * t^2 := by ring
    have h3 : ‖B‖ * t ≤ K*t^3 + ‖C‖*t^2 := by
      calc ‖B‖ * t = ‖B * t‖ := by rw [norm_mul, hnt t ht]
        _ = ‖(0 + B * t + C * t^2) - C * t^2‖ := by rw [← h2]
        _ ≤ ‖0 + B * t + C * t^2‖ + ‖C*t^2‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_mul, norm_pow, hnt t ht]; linarith
    have h4 : ‖B‖ * t ≤ (K + ‖C‖) * t * t := by
      have : t^3 ≤ t^2 := by nlinarith [sq_nonneg t]
      have h6 := mul_le_mul_of_nonneg_left this hK
      nlinarith
    exact le_of_mul_le_mul_right h4 ht
  subst hB
  refine ⟨rfl, rfl, ?_⟩
  apply lim0 (K := K) hτ
  intro t ht ht1
  have h1 := h t ht ht1
  have h3 : ‖C‖ * t^2 ≤ K*t^3 := by
    calc ‖C‖ * t^2 = ‖C * t^2‖ := by rw [norm_mul, norm_pow, hnt t ht]
      _ = ‖0 + 0 * (t:ℂ) + C * t^2‖ := by congr 1; ring
      _ ≤ _ := h1
  have h4 : ‖C‖ * t^2 ≤ (K * t) * t^2 := by nlinarith
  exact le_of_mul_le_mul_right h4 (by positivity)

lemma exp_two (a : ℝ) : ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
    ‖Complex.exp (Complex.I * a * t) - (1 + Complex.I * a * t - a^2 * t^2/2)‖ ≤ K * t^3 := by
  refine ⟨|a|^3, 1/(|a|+1), by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith [abs_nonneg a]
  · intro t ht ht1
    have hn : ‖Complex.I * a * t‖ = |a| * t := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
    have h1 : ‖Complex.I * a * t‖ ≤ 1 := by
      rw [hn]
      rw [le_div_iff₀ (by positivity)] at ht1
      nlinarith
    have h2 := Complex.exp_bound h1 (n := 3) (by norm_num)
    have e : ∑ m ∈ Finset.range 3, (Complex.I * a * t)^m / (m.factorial : ℂ) = 1 + Complex.I * a * t - a^2 * t^2/2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
    rw [e, hn] at h2
    refine h2.trans ?_
    rw [mul_pow]
    norm_num [Nat.factorial]
    have : 0 ≤ |a|^3 * t^3 := by positivity
    linarith

lemma exp_two_sum {ι : Type} (A : Finset ι) (X : ι → ℝ) : ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
    ‖∑ a ∈ A, Complex.exp (Complex.I * X a * t) - ((A.card:ℂ) + Complex.I * ((∑ a ∈ A, X a : ℝ):ℂ) * t - ((∑ a ∈ A, X a^2 : ℝ):ℂ) * t^2/2)‖ ≤ K * t^3 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, 1, le_rfl, one_pos, le_rfl, by simp⟩
  | insert a A ha ih =>
    obtain ⟨K, τ, h1, h2, h3, h4⟩ := ih
    obtain ⟨K', τ', h1', h2', h3', h4'⟩ := exp_two (X a)
    refine ⟨K + K', min τ τ', by positivity, lt_min h2 h2', (min_le_left _ _).trans h3, ?_⟩
    intro t ht ht1
    have h5 := h4 t ht (ht1.trans (min_le_left _ _))
    have h6 := h4' t ht (ht1.trans (min_le_right _ _))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans ((add_le_add h5 h6).trans (le_of_eq (by ring))))
    congr 1
    push_cast; ring

noncomputable def Ph (s : Diagram) (z : ℂ) : ℂ := (∑ f ∈ tabs s, Complex.exp (Complex.I * ((major f : ℂ) - avg s) * z)) / (tabs s).card

set_option maxHeartbeats 1600000 in
lemma small_arc {s0 : Diagram} {s l lam cn} (h0 : straight s0) (h : SD s l lam cn) (hc : s.card = s0.card)
    (hp : ∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) :
    0 < (tabs s0).card ∧ (sd s0)^2 = Dl s (lam 0) / 12 ∧ (∀ z : ℂ, ‖z‖ * s.card ≤ 1 → ∃ E : ℂ,
      ‖E‖ ≤ 2 * ((s.card - lam 0 : ℕ):ℝ) * (s.card:ℝ)^4 * ‖z‖^4 ∧ Ph s0 z = Complex.exp (-((sd s0)^2 : ℝ) * z^2/2 + E)) ∧
      avg s0 = (∑ p ∈ s0, p.1 : ℕ) + (∑ j ∈ SS s (lam 0), (j:ℝ) - ∑ p ∈ nu s, (hk s p : ℝ))/2 ∧
      ((tabs s0).card : ℝ) * ∏ p ∈ nu s, (hk s p : ℝ) = ∏ j ∈ SS s (lam 0), (j:ℝ) := by
  obtain ⟨_, hb⟩ := hook_red h0 h hc hp
  set b := ∑ p ∈ s0, p.1
  set n := s.card with hn
  set m := s.card - lam 0 with hm
  have hnpos : 0 < n := Finset.card_pos.2 ⟨_, h.zero⟩
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  set R : ℝ := (∏ j ∈ SS s (lam 0), (j:ℝ)) / ∏ p ∈ nu s, (hk s p : ℝ) with hR
  have hR1 : 0 < ∏ j ∈ SS s (lam 0), (j:ℝ) := Finset.prod_pos fun j hj => by exact_mod_cast (h.Sle hj).1
  have hR2 : 0 < ∏ p ∈ nu s, (hk s p : ℝ) := Finset.prod_pos fun p _ => by exact_mod_cast hk_pos s p
  have hR0 : 0 < R := div_pos hR1 hR2
  set κ : ℝ := b + (∑ j ∈ SS s (lam 0), (j:ℝ) - ∑ p ∈ nu s, (hk s p : ℝ))/2 with hκ
  have hnule : ∀ p ∈ nu s, hk s p ≤ n := fun p hp => (nu_le s hp).trans (by rw [h.cardnu]; omega)
  have rep : ∀ z : ℂ, z ≠ 0 → ‖z‖ * n ≤ 1 → ∃ E : ℂ, ‖E‖ ≤ 2 * (m:ℝ) * (n:ℝ)^4 * ‖z‖^4 ∧
      FF s0 (Complex.exp (Complex.I * z)) = R * Complex.exp (Complex.I * κ * z) * Complex.exp (-((Dl s (lam 0) : ℝ):ℂ) * z^2/24 + E) := by
    intro z hz0 hz
    obtain ⟨E1, hE1, h1⟩ := prod_rep (SS s (lam 0)) (fun j => j) n (fun j hj => (h.Sle hj).2) z hz
    obtain ⟨E2, hE2, h2⟩ := prod_rep (nu s) (fun p => hk s p) n hnule z hz
    refine ⟨E1 - E2, ?_, ?_⟩
    · rw [h.cardS] at hE1
      rw [h.cardnu] at hE2
      have := norm_sub_le E1 E2
      linarith
    · have h3 := hb (Complex.exp (Complex.I * z))
      rw [h1, h2, h.cardS, h.cardnu] at h3
      have hz1 : (-Complex.I * z)^m ≠ 0 := pow_ne_zero _ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz0)
      have hR2' : ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ):ℂ) ≠ 0 := by exact_mod_cast hR2.ne'
      have e0 : Complex.exp (Complex.I * z)^b = Complex.exp (Complex.I * z * b) := by rw [← Complex.exp_nat_mul]; congr 1; ring
      have e1 : Complex.exp (Complex.I * κ * z) * Complex.exp (-((Dl s (lam 0) : ℝ):ℂ) * z^2/24 + (E1 - E2)) *
          (Complex.exp (Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ p ∈ nu s, (hk s p:ℝ)^2 : ℝ):ℂ) * z^2/24 + E2)) =
          Complex.exp (Complex.I * z * b) * (Complex.exp (Complex.I * z * ((∑ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ j ∈ SS s (lam 0), (j:ℝ)^2 : ℝ):ℂ) * z^2/24 + E1)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [hκ]; unfold Dl; push_cast; ring
      have hexp : Complex.exp (Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ p ∈ nu s, (hk s p:ℝ)^2 : ℝ):ℂ) * z^2/24 + E2) ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hz1 hR2') hexp)
      have e2 : (R:ℂ) * ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ):ℂ) = ((∏ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; rw [hR]; field_simp
      rw [e0] at h3
      linear_combination h3 - (-Complex.I * z)^m * (R:ℂ) * ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ):ℂ) * e1 - (-Complex.I * z)^m * (Complex.exp (Complex.I * z * b) * (Complex.exp (Complex.I * z * ((∑ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ j ∈ SS s (lam 0), (j:ℝ)^2 : ℝ):ℂ) * z^2/24 + E1))) * e2
  have hFF : ∀ (c : ℝ) (z : ℂ), FF s0 (Complex.exp (Complex.I * z)) * Complex.exp (-(Complex.I * c * z)) = ∑ f ∈ tabs s0, Complex.exp (Complex.I * (((major f:ℝ) - c : ℝ):ℂ) * z) := by
    intro c z
    unfold FF
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨K, τ, hK, hτ, hτ1, hT⟩ := exp_two_sum (tabs s0) (fun f => (major f:ℝ) - κ)
  -- Taylor comparison
  set D := Dl s (lam 0) with hD
  set Q : ℝ := |D|/24 + 2*m*(n:ℝ)^4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hcmp := poly3 (A := ((tabs s0).card:ℂ) - R) (B := Complex.I * ((∑ f ∈ tabs s0, ((major f:ℝ) - κ) : ℝ):ℂ))
    (C := -((∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2 : ℝ):ℂ)/2 + R * D/24) (K := K + R * (Q^2 + 2*m*(n:ℝ)^4)) (τ := min τ (min (1/n) (1/(Q+1))))
    (lt_min hτ (lt_min (by positivity) (by positivity))) ((min_le_left _ _).trans hτ1) (by positivity) (by
      intro t ht ht1
      have h1 := hT t ht (ht1.trans (min_le_left _ _))
      have h2 : t ≤ 1/n := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : t ≤ 1/(Q+1) := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
      have ht11 : t ≤ 1 := ht1.trans ((min_le_left _ _).trans hτ1)
      have hnt : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
      obtain ⟨E, hE, h4⟩ := rep t (by exact_mod_cast ht.ne') (by rw [hnt]; rwa [le_div_iff₀ hnr] at h2)
      rw [hnt] at hE
      have h5 := hFF κ t
      rw [h4] at h5
      have h6 : (R:ℂ) * Complex.exp (Complex.I * κ * t) * Complex.exp (-(D:ℂ) * (t:ℂ)^2/24 + E) * Complex.exp (-(Complex.I * κ * t)) =
          R * Complex.exp (-(D:ℂ) * (t:ℂ)^2/24 + E) := by
        have : Complex.exp (Complex.I * κ * t) * Complex.exp (-(Complex.I * κ * t)) = 1 := by rw [← Complex.exp_add]; simp
        linear_combination (R:ℂ) * Complex.exp (-(D:ℂ) * (t:ℂ)^2/24 + E) * this
      rw [h6] at h5
      rw [← h5] at h1
      set x : ℂ := -(D:ℂ) * (t:ℂ)^2/24 + E with hx
      have ht4 : t^4 ≤ t^3 := by nlinarith [pow_pos ht 3]
      have ht42 : t^4 ≤ t^2 := by nlinarith [pow_pos ht 2, pow_pos ht 3]
      have hxn : ‖x‖ ≤ Q * t^2 := by
        have e1 : ‖-(D:ℂ) * (t:ℂ)^2/24‖ = |D|/24*t^2 := by
          rw [norm_div, norm_mul, norm_neg, norm_pow, hnt, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring
        have := norm_add_le (-(D:ℂ) * (t:ℂ)^2/24) E
        rw [e1] at this
        have h7 : 2 * (m:ℝ) * (n:ℝ)^4 * t^4 ≤ 2 * (m:ℝ) * (n:ℝ)^4 * t^2 := by gcongr
        rw [hQ, add_mul]; linarith
      have hx1 : ‖x‖ ≤ 1 := by
        refine hxn.trans ?_
        rw [le_div_iff₀ (by positivity)] at h3
        have : Q * t^2 ≤ Q * t := by gcongr; nlinarith
        nlinarith
      have h7 := Complex.norm_exp_sub_one_sub_id_le hx1
      have h8 : ‖x‖^2 ≤ Q^2 * t^3 := by
        calc ‖x‖^2 ≤ (Q*t^2)^2 := by gcongr
          _ = Q^2*t^4 := by ring
          _ ≤ _ := by gcongr
      have h9 : ‖E‖ ≤ 2*(m:ℝ)*(n:ℝ)^4*t^3 := hE.trans (by gcongr)
      have e9 : ((tabs s0).card:ℂ) - R + Complex.I * ((∑ f ∈ tabs s0, ((major f:ℝ) - κ) : ℝ):ℂ) * t + (-((∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2 : ℝ):ℂ)/2 + R * D/24) * (t:ℂ)^2 =
          -(R * Complex.exp x - (((tabs s0).card:ℂ) + Complex.I * ((∑ f ∈ tabs s0, ((major f:ℝ) - κ) : ℝ):ℂ) * t - ((∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2 : ℝ):ℂ) * (t:ℂ)^2/2)) + R * ((Complex.exp x - 1 - x) + E) := by
        rw [hx]; ring
      rw [e9]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      have h10 := norm_add_le (Complex.exp x - 1 - x) E
      have h11 : R * ‖(Complex.exp x - 1 - x) + E‖ ≤ R * (Q^2*t^3 + 2*(m:ℝ)*(n:ℝ)^4*t^3) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
      calc _ ≤ K * t^3 + R * (Q^2*t^3 + 2*(m:ℝ)*(n:ℝ)^4*t^3) := add_le_add h1 h11
        _ = _ := by ring)
  obtain ⟨hA, hB, hC⟩ := hcmp
  have hNR : ((tabs s0).card:ℝ) = R := by
    have := sub_eq_zero.1 hA
    exact_mod_cast this
  have hNpos : (0:ℝ) < (tabs s0).card := by rw [hNR]; exact hR0
  have hav : avg s0 = κ := by
    have h1 : (∑ f ∈ tabs s0, ((major f:ℝ) - κ)) = 0 := by
      have := (mul_eq_zero.1 hB).resolve_left Complex.I_ne_zero
      exact_mod_cast this
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    unfold avg
    rw [div_eq_iff hNpos.ne']; linarith
  have hsd : (sd s0)^2 = D/12 := by
    unfold sd
    rw [Real.sq_sqrt (by positivity), hav, div_eq_iff hNpos.ne', hNR]
    have : (-(∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2)/2 + R * D/24 : ℝ) = 0 := by exact_mod_cast hC
    linarith
  refine ⟨by exact_mod_cast hNpos, hsd, ?_, hav, by rw [hNR, hR, div_mul_cancel₀ _ hR2.ne']⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, by simp, ?_⟩
    unfold Ph
    have : ((tabs s0).card:ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    simp [this]
  · obtain ⟨E, hE, h1⟩ := rep z hz0 hz
    refine ⟨E, hE, ?_⟩
    have h2 := hFF κ z
    unfold Ph
    have e : ∑ f ∈ tabs s0, Complex.exp (Complex.I * ((major f:ℂ) - avg s0) * z) = ∑ f ∈ tabs s0, Complex.exp (Complex.I * (((major f:ℝ) - κ : ℝ):ℂ) * z) := by
      rw [hav]; push_cast; rfl
    rw [e, ← h2, h1, hsd]
    have hNC : ((tabs s0).card:ℂ) = R := by exact_mod_cast hNR
    have hRC : (R:ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    rw [hNC, div_eq_iff hRC]
    have h3 : Complex.exp (Complex.I * κ * z) * Complex.exp (-(Complex.I * κ * z)) = 1 := by rw [← Complex.exp_add]; simp
    have h4 : -((D/12 : ℝ):ℂ) * z^2/2 + E = -(D:ℂ) * z^2/24 + E := by push_cast; ring
    rw [h4]
    linear_combination (R:ℂ) * Complex.exp (-(D:ℂ) * z^2/24 + E) * h3

end BksSkewNormality.Straight
