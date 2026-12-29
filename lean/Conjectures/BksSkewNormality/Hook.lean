-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksSkewNormality.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality
/-!
# The hook formula for the major index of straight shapes

Copyright 2026 Jaaaayden.  Released under the Apache License, Version 2.0; see
`integrations/mission-proofs/LICENSE`.

Taken from the straight-shape part of `integrations/mission-proofs/uniform_bound.lean`, where the
production of the proof is described.  Changes: narrower imports, the namespace, and
the definitions of `Conjectures.BksSkewNormality.Defs`.
-/

open scoped Classical
open Filter Topology

namespace BksSkewNormality.Straight

def TT (n : ℕ) (s : Finset (ℕ × ℕ)) : Finset (Fin n → ℕ × ℕ) :=
  (Fintype.piFinset fun _ => s).filter fun f => (∀ p ∈ s, ∃ i, f i = p) ∧ ∀ i j, f i ≤ f j → i ≤ j

def mj {n : ℕ} (f : Fin n → ℕ × ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 ∧ (f i).1 < (f j).1 then i.val + 1 else 0

lemma mj_snoc {n : ℕ} (f : Fin n → ℕ × ℕ) (c : ℕ × ℕ) :
    mj (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) = mj f + ∑ i : Fin n, if n = i.val + 1 ∧ (f i).1 < c.1 then i.val + 1 else 0 := by
  unfold mj
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_add_distrib]
  simp
  intro i hi; have := i.2; omega

lemma mj_snoc_snoc {n : ℕ} (f : Fin n → ℕ × ℕ) (c d : ℕ × ℕ) :
    mj (Fin.snoc (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) d : Fin (n+2) → ℕ × ℕ) =
      mj (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) + if c.1 < d.1 then n + 1 else 0 := by
  rw [mj_snoc (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) d, Fin.sum_univ_castSucc]
  congr 1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_eq_zero]
  · simp
  · intro x _; have := x.2; rw [ite_eq_right]; omega

noncomputable def VV (z : ℂ) (n : ℕ) (s : Finset (ℕ × ℕ)) (r : ℕ) : ℂ :=
  ∑ f ∈ TT n s, z ^ mj (Fin.snoc f (r, 0) : Fin (n+1) → ℕ × ℕ)

lemma VV_congr (z : ℂ) (n : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    ∑ f ∈ TT n s, z ^ mj (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) = VV z n s c.1 := by
  unfold VV; simp only [mj_snoc]

lemma VV_succ (z : ℂ) (n : ℕ) (s : Finset (ℕ × ℕ)) (r : ℕ) :
    VV z (n+1) s r = ∑ c ∈ s.filter (fun c => ∀ p ∈ s, c ≤ p → p = c),
      VV z n (s.erase c) c.1 * (if c.1 < r then z ^ (n+1) else 1) := by
  simp only [← VV_congr, Finset.sum_mul]
  rw [Finset.sum_sigma']
  unfold VV
  symm
  refine Finset.sum_bij' (fun x _ => (Fin.snoc x.2 x.1 : Fin (n+1) → ℕ × ℕ))
    (fun f _ => ⟨f (Fin.last n), Fin.init f⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, g⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, TT, Fintype.mem_piFinset, Finset.mem_erase] at h ⊢
    obtain ⟨⟨hc, hm⟩, hg, hsur, hord⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hc
      · simpa using (hg i).2
    · intro p hp
      by_cases hpc : p = c
      · exact ⟨Fin.last n, by simp [hpc]⟩
      · obtain ⟨i, hi⟩ := hsur p ⟨hpc, hp⟩
        exact ⟨i.castSucc, by simpa using hi⟩
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _; exact Fin.le_last i
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · intro h
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd (hm _ (hg j).2 h) (hg j).1
        · intro h
          simp only [Fin.snoc_castSucc] at h
          exact Fin.castSucc_le_castSucc_iff.2 (hord _ _ h)
  · intro f h
    simp only [Finset.mem_sigma, Finset.mem_filter, TT, Fintype.mem_piFinset, Finset.mem_erase] at h ⊢
    obtain ⟨hf, hsur, hord⟩ := h
    have hne : ∀ i : Fin n, f i.castSucc ≠ f (Fin.last n) := by
      intro i hi
      have := hord (Fin.last n) i.castSucc hi.ge
      exact absurd this (not_le.2 (Fin.castSucc_lt_last i))
    refine ⟨⟨hf _, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp hle
      obtain ⟨i, rfl⟩ := hsur p hp
      have := hord _ _ hle
      rw [Fin.last_le_iff.1 this]
    · intro i; exact ⟨hne i, hf _⟩
    · rintro p ⟨hpc, hp⟩
      obtain ⟨i, rfl⟩ := hsur p hp
      revert hpc
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h; exact absurd rfl h
      · intro _; exact ⟨i, rfl⟩
    · intro i j h
      exact Fin.castSucc_le_castSucc_iff.1 (hord _ _ h)
  · rintro ⟨c, g⟩ h
    simp
  · intro f h
    simp
  · rintro ⟨c, g⟩ h
    dsimp only
    rw [mj_snoc_snoc, pow_add _ (mj _)]
    split_ifs <;> simp only [pow_zero]

lemma VV_zero (z : ℂ) (r : ℕ) : VV z 0 ∅ r = 1 := by
  have : TT 0 ∅ = Finset.univ := by
    ext f; simp [TT]
  simp [VV, this, mj]

lemma tabs_sum (s : Diagram) (z : ℂ) : ∑ f ∈ tabs s, z ^ major f = VV z s.card s 0 := by
  unfold VV
  refine Finset.sum_bij (fun f _ => fun i => (f i).val) ?_ ?_ ?_ ?_
  · intro f h
    simp only [tabs, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [TT, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => (f i).2, fun p hp => ⟨f.symm ⟨p, hp⟩, by simp⟩, h⟩
  · intro f _ g _ h
    ext i : 1
    exact Subtype.ext (congrFun h i)
  · intro g h
    simp only [TT, Finset.mem_filter, Fintype.mem_piFinset] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hb : Function.Bijective (fun i => (⟨g i, h1 i⟩ : ↥s)) := by
      constructor
      · intro i j hij
        have : g i = g j := congrArg Subtype.val hij
        exact le_antisymm (h3 _ _ this.le) (h3 _ _ this.ge)
      · rintro ⟨p, hp⟩
        obtain ⟨i, hi⟩ := h2 p hp
        exact ⟨i, Subtype.ext hi⟩
    refine ⟨Equiv.ofBijective _ hb, ?_, ?_⟩
    · simp only [tabs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    · rfl
  · intro f _
    rw [mj_snoc]
    simp [major, mj]

noncomputable def qp (z : ℂ) (b : ℕ) : ℂ := ∏ x ∈ Finset.range b, (1 - z ^ (x+1))
noncomputable def Tr (z : ℂ) (j b : ℕ) : ℂ := z ^ ((j+1)*b) / qp z b
noncomputable def Sr (z : ℂ) (j b : ℕ) : ℂ := ∑ x ∈ Finset.range b, Tr z j x
noncomputable def ME (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : ℕ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => if i.val < r then Tr z j (β i) else Sr z j (β i + 1)

lemma qp_succ (z : ℂ) (b : ℕ) : qp z (b+1) = qp z b * (1 - z^(b+1)) := Finset.prod_range_succ _ _
lemma qp_ne {z : ℂ} (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (b : ℕ) : qp z b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun x _ => sub_ne_zero.2 (hz x).symm

lemma ME_diff (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) :
    (ME z l β r).det - (ME z l β (r+1)).det =
      ((ME z l β r).updateRow r (fun j => Sr z j (β r))).det := by
  have h1 : ME z l β r = (ME z l β r).updateRow r
      ((fun j : Fin l => Sr z j (β r)) + (fun j : Fin l => Tr z j (β r))) := by
    ext i j
    by_cases h : i = r
    · subst h; simp [ME, Sr, Finset.sum_range_succ]
    · simp [Matrix.updateRow_ne h]
  have h2 : ME z l β (r+1) = (ME z l β r).updateRow r (fun j : Fin l => Tr z j (β r)) := by
    ext i j
    by_cases h : i = r
    · subst h; simp [ME]
    · have h' : i.val ≠ r.val := fun e => h (Fin.ext e)
      have : (i.val < r.val + 1) ↔ i.val < r.val := by omega
      rw [Matrix.updateRow_ne h]
      simp only [ME, Matrix.of_apply, this]
  have h3 := Matrix.det_updateRow_add (ME z l β r) r (fun j : Fin l => Sr z j (β r)) (fun j : Fin l => Tr z j (β r))
  rw [← h1, ← h2] at h3
  rw [h3]; ring

lemma ME_diff_pos (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) (h : 0 < β r) :
    (ME z l β r).det - (ME z l β (r+1)).det = (ME z l (Function.update β r (β r - 1)) r).det := by
  rw [ME_diff]
  congr 1
  ext i j
  by_cases h' : i = r
  · subst h'; simp [ME, Nat.sub_add_cancel h]
  · have h'' : i.val ≠ r.val := fun e => h' (Fin.ext e)
    simp [Matrix.updateRow_ne h', ME, Function.update_of_ne h'']

lemma ME_diff_zero (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) (h : β r = 0) :
    (ME z l β r).det - (ME z l β (r+1)).det = 0 := by
  rw [ME_diff]
  apply Matrix.det_eq_zero_of_row_eq_zero r
  intro j; simp [h, Sr]

lemma ME_diff_eq (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) (h1 : r.val + 1 < l) (h : β r = β (r+1) + 1) :
    (ME z l β r).det - (ME z l β (r+1)).det = 0 := by
  rw [ME_diff]
  have hne : r ≠ ⟨r+1, h1⟩ := by intro e; have := congrArg Fin.val e; simp at this
  apply Matrix.det_zero_of_row_eq hne
  ext j
  rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm]
  simp only [ME, Matrix.of_apply, h]
  rw [ite_eq_right (by omega)]

lemma Sr_rec {z : ℂ} (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (j b : ℕ) :
    Sr z (j+1) (b+1) = Sr z j (b+1) - z^(j+1) * Sr z j b := by
  induction b with
  | zero => simp [Sr, Tr]
  | succ b ih =>
    have e : ∀ j b, Sr z j (b+1) = Sr z j b + Tr z j b := fun j b => Finset.sum_range_succ _ _
    rw [e (j+1) (b+1), ih, e j (b+1), e j b]
    have : Tr z (j+1) (b+1) = Tr z j (b+1) - z^(j+1) * Tr z j b := by
      unfold Tr
      rw [qp_succ]
      have h1 := qp_ne hz b
      have h2 : 1 - z^(b+1) ≠ 0 := sub_ne_zero.2 (hz b).symm
      field_simp
      ring
    rw [this]; ring

open Polynomial in
lemma Sr_poly {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (j : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = j ∧ ∀ b, Sr z j (b+1) = z^j * p.eval (z^b) / qp z b := by
  induction j with
  | zero =>
    refine ⟨1, monic_one, natDegree_one, ?_⟩
    intro b
    induction b with
    | zero => simp [Sr, Tr]
    | succ b ih =>
      have e : Sr z 0 (b+1+1) = Sr z 0 (b+1) + Tr z 0 (b+1) := Finset.sum_range_succ _ _
      rw [e, ih]
      unfold Tr
      rw [qp_succ]
      have h1 := qp_ne hz b
      have h2 : 1 - z^(b+1) ≠ 0 := sub_ne_zero.2 (hz b).symm
      field_simp
      simp
  | succ j ih =>
    obtain ⟨p, hm, hd, hp⟩ := ih
    have hm1 : (scaleRoots p z * (X - C 1)).Monic := ((monic_scaleRoots_iff z).2 hm).mul (monic_X_sub_C 1)
    have hd1 : (scaleRoots p z * (X - C 1)).natDegree = j + 1 := by
      rw [((monic_scaleRoots_iff z).2 hm).natDegree_mul (monic_X_sub_C 1), natDegree_scaleRoots, hd, natDegree_X_sub_C]
    have hlt : (C z⁻¹ * p).natDegree < (scaleRoots p z * (X - C 1)).natDegree := by
      rw [hd1]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
    have hlt' : (C z⁻¹ * p).degree < (scaleRoots p z * (X - C 1)).degree := degree_lt_degree hlt
    refine ⟨scaleRoots p z * (X - C 1) + C z⁻¹ * p, hm1.add_of_left hlt', ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd1]
    · intro b
      rw [Sr_rec hz, hp b]
      have h1 := qp_ne hz b
      cases b with
      | zero =>
        simp [Sr, qp]
        field_simp
        ring
      | succ b =>
        rw [hp b, qp_succ]
        have h1 := qp_ne hz b
        have h2 : 1 - z^(b+1) ≠ 0 := sub_ne_zero.2 (hz b).symm
        have h3 : (scaleRoots p z).eval (z^(b+1)) = z^j * p.eval (z^b) := by
          have := scaleRoots_eval₂_mul (p := p) (RingHom.id ℂ) (z^b) z
          simp only [RingHom.id_apply, hd, eval₂_id] at this
          rw [pow_succ', this]
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, h3]
        field_simp
        ring

lemma ME_zero_det {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (l : ℕ) (β : ℕ → ℕ) :
    (ME z l β 0).det = (∏ j : Fin l, z^(j:ℕ)) * ((∏ i : Fin l, (qp z (β i))⁻¹) *
      (Matrix.vandermonde fun i : Fin l => z^(β i)).det) := by
  choose p hm hd hp using Sr_poly h0 hz
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin l => p j) (fun j => hd j) (fun j => hm j),
    ← Matrix.det_mul_column, ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [ME, hp]
  ring

lemma ME_top_det (z : ℂ) (l : ℕ) (β : ℕ → ℕ) :
    (ME z l β l).det = (∏ j : Fin l, z^(β j)) * ((∏ i : Fin l, (qp z (β i))⁻¹) *
      (Matrix.vandermonde fun i : Fin l => z^(β i)).det) := by
  rw [← Matrix.det_mul_column, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [ME, Tr, Matrix.vandermonde]
  ring

def Shp (l : ℕ) (lam : ℕ → ℕ) (s : Finset (ℕ × ℕ)) : Prop := ∀ i j, (i, j) ∈ s ↔ i < l ∧ j < lam i
def bt (l : ℕ) (lam : ℕ → ℕ) (i : ℕ) : ℕ := lam i + (l - 1 - i)

lemma Shp_card {l : ℕ} {lam : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s) :
    s.card = ∑ i ∈ Finset.range l, lam i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range l)]
  · apply Finset.sum_congr rfl
    intro i hi
    have : (s.filter fun a => a.1 = i) = (Finset.range (lam i)).image (fun j => (i, j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, h a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, h2, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨Finset.mem_range.1 hi, hj⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range]
  · rintro ⟨a, b⟩ hab
    simpa using ((h a b).1 hab).1

lemma sum_weight (E : ℕ → ℂ) (w : ℂ) (r l : ℕ) (hr : r ≤ l) :
    ∑ x ∈ Finset.range l, (E x - E (x+1)) * (if x < r then w else 1) = w * (E 0 - E r) + (E r - E l) := by
  induction l, hr using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (g := fun x => (E x - E (x+1)) * w)
      (fun x hx => by rw [ite_eq_left (Finset.mem_range.1 hx)]), ← Finset.sum_mul, Finset.sum_range_sub']
    ring
  | succ l hl ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (by omega)]; ring

lemma ME_base (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (hβ : ∀ i < l, β i = l - 1 - i) (r : ℕ) (hr : r ≤ l) :
    (ME z l β r).det = (ME z l β 0).det := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← ih (by omega)]
    symm
    rw [← sub_eq_zero]
    by_cases h : r + 1 < l
    · exact ME_diff_eq z l β ⟨r, by omega⟩ h (by simp only [hβ r (by omega), hβ (r+1) h]; omega)
    · exact ME_diff_zero z l β ⟨r, by omega⟩ (by simp only [hβ r (by omega)]; omega)

lemma ME_top {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) {l : ℕ} {lam : ℕ → ℕ} {s : Finset (ℕ × ℕ)}
    (h : Shp l lam s) : (ME z l (bt l lam) l).det = z ^ s.card * (ME z l (bt l lam) 0).det := by
  rw [ME_top_det, ME_zero_det h0 hz, ← mul_assoc (z ^ s.card)]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, Shp_card h]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => bt l lam j) l, Fin.sum_univ_eq_sum_range (fun j => j) l]
  unfold bt
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => j) l]

lemma VV_closed {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (l : ℕ) : ∀ (n : ℕ) (s : Finset (ℕ × ℕ)) (lam : ℕ → ℕ),
    Shp l lam s → (∀ i j, i ≤ j → j < l → lam j ≤ lam i) → s.card = n → ∀ r ≤ l,
    VV z n s r * (ME z l (bt l 0) 0).det = qp z n * (ME z l (bt l lam) r).det := by
  intro n
  induction n with
  | zero =>
    intro s lam hs hl hc r hr
    have hse : s = ∅ := Finset.card_eq_zero.1 hc
    subst hse
    have hlam : ∀ i < l, lam i = 0 := by
      intro i hi
      by_contra hne
      have := (hs i 0).2 ⟨hi, by omega⟩
      simp at this
    have hb : ∀ i < l, bt l lam i = l - 1 - i := by intro i hi; simp [bt, hlam i hi]
    rw [VV_zero, ME_base z l _ hb r hr]
    have : ME z l (bt l lam) 0 = ME z l (bt l 0) 0 := by
      ext i j; simp [ME, bt, hlam i i.2]
    simp [this, qp]
  | succ n ih =>
    intro s lam hs hl hc r hr
    rw [VV_succ, Finset.sum_mul]
    have key : ∑ c ∈ s.filter (fun c => ∀ p ∈ s, c ≤ p → p = c),
        VV z n (s.erase c) c.1 * (if c.1 < r then z ^ (n+1) else 1) * (ME z l (bt l 0) 0).det =
        ∑ x ∈ Finset.range l, qp z n * (((ME z l (bt l lam) x).det - (ME z l (bt l lam) (x+1)).det) *
          (if x < r then z^(n+1) else 1)) := by
      have hcor : ∀ c ∈ s.filter (fun c => ∀ p ∈ s, c ≤ p → p = c), c.1 < l ∧ lam c.1 = c.2 + 1 ∧
          (c.1 + 1 < l → lam (c.1+1) ≤ c.2) := by
        rintro ⟨a, b⟩ hcc
        simp only [Finset.mem_filter] at hcc
        obtain ⟨h1, h2⟩ := hcc
        have h3 := (hs a b).1 h1
        refine ⟨h3.1, ?_, ?_⟩
        · by_contra hne
          have h4 := h2 (a, b+1) ((hs _ _).2 ⟨h3.1, by dsimp only at hne; omega⟩) (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
          simp at h4
        · intro h5
          by_contra hne
          have h4 := h2 (a+1, b) ((hs _ _).2 ⟨h5, by dsimp only at hne; omega⟩) (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
          simp at h4
      refine Finset.sum_of_injOn Prod.fst ?_ ?_ ?_ ?_
      · intro c h1 d h2 hcd
        have h3 := hcor c h1
        have h4 := hcor d h2
        have hcd' : c.1 = d.1 := hcd
        refine Prod.ext hcd' ?_
        rw [hcd'] at h3
        omega
      · intro c h1
        simpa using (hcor c h1).1
      · intro x hx hnot
        have hx := Finset.mem_range.1 hx
        have hz0 : (ME z l (bt l lam) x).det - (ME z l (bt l lam) (x+1)).det = 0 := by
          by_cases hx1 : x + 1 < l
          · refine ME_diff_eq z l (bt l lam) ⟨x, hx⟩ hx1 ?_
            have hle := hl x (x+1) (by omega) hx1
            have : lam (x+1) = lam x := by
              by_contra hne
              apply hnot
              refine ⟨(x, lam x - 1), ?_, rfl⟩
              simp only [Finset.coe_filter, Set.mem_ofPred_eq]
              refine ⟨(hs _ _).2 ⟨hx, by omega⟩, ?_⟩
              rintro ⟨a, b⟩ hab hle2
              have hab := (hs _ _).1 hab
              obtain ⟨h6, h7⟩ := Prod.mk_le_mk.1 hle2
              by_cases hax : a = x
              · subst hax; exact Prod.ext rfl (by dsimp only; omega)
              · have := hl (x+1) a (by omega) hab.1
                omega
            simp only [bt, this]; omega
          · refine ME_diff_zero z l (bt l lam) ⟨x, hx⟩ ?_
            have : lam x = 0 := by
              by_contra hne
              apply hnot
              refine ⟨(x, lam x - 1), ?_, rfl⟩
              simp only [Finset.coe_filter, Set.mem_ofPred_eq]
              refine ⟨(hs _ _).2 ⟨hx, by omega⟩, ?_⟩
              rintro ⟨a, b⟩ hab hle2
              have hab := (hs _ _).1 hab
              obtain ⟨h6, h7⟩ := Prod.mk_le_mk.1 hle2
              have hax : a = x := by omega
              subst hax; exact Prod.ext rfl (by dsimp only; omega)
            simp only [bt, this]; omega
        rw [hz0]; ring
      · intro c hc1
        obtain ⟨h1, h2, h3⟩ := hcor c hc1
        have hcs : c ∈ s := (Finset.mem_filter.1 hc1).1
        have hsh : Shp l (Function.update lam c.1 (lam c.1 - 1)) (s.erase c) := by
          intro i j
          rw [Finset.mem_erase, hs i j]
          by_cases hi : i = c.1
          · subst hi
            rw [Function.update_self]
            have : (c.1, j) ≠ c ↔ j ≠ c.2 := by
              constructor
              · intro h e; exact h (Prod.ext rfl e)
              · intro h e; exact h (congrArg Prod.snd e)
            rw [this]; omega
          · rw [Function.update_of_ne hi]
            have : (i, j) ≠ c := fun e => hi (congrArg Prod.fst e)
            simp [this]
        have hanti : ∀ i j, i ≤ j → j < l → Function.update lam c.1 (lam c.1 - 1) j ≤ Function.update lam c.1 (lam c.1 - 1) i := by
          intro i j hij hj
          have hh := hl i j hij hj
          by_cases hi : i = c.1
          · by_cases hj' : j = c.1
            · rw [hi, hj']
            · rw [hi, Function.update_self, Function.update_of_ne hj']
              have := hl (c.1+1) j (by omega) hj
              have := h3 (by omega)
              omega
          · rw [Function.update_of_ne hi]
            by_cases hj' : j = c.1
            · rw [hj', Function.update_self]; rw [hj'] at hh; omega
            · rwa [Function.update_of_ne hj']
        have := ih (s.erase c) _ hsh hanti (by rw [Finset.card_erase_of_mem hcs, hc]; rfl) c.1 h1.le
        have hbt : bt l (Function.update lam c.1 (lam c.1 - 1)) = Function.update (bt l lam) c.1 (bt l lam c.1 - 1) := by
          ext i
          by_cases hi : i = c.1
          · subst hi; simp only [bt, Function.update_self]; omega
          · simp only [bt, Function.update_of_ne hi]
        have h5 := ME_diff_pos z l (bt l lam) ⟨c.1, h1⟩ (by simp only [bt]; omega)
        dsimp only at h5
        rw [hbt, ← h5] at this
        rw [mul_right_comm, this]; ring
    rw [key, ← Finset.mul_sum, sum_weight _ _ _ _ hr, ME_top h0 hz hs, hc, qp_succ]
    ring

def hk (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  (s.filter fun q => (q.1 = p.1 ∧ p.2 < q.2) ∨ (q.2 = p.2 ∧ p.1 < q.1)).card + 1

lemma lower_range (S : Finset ℕ) (h : ∀ a ∈ S, ∀ b ≤ a, b ∈ S) : ∃ c, S = Finset.range c := by
  have hex : ∃ c, c ∉ S := Infinite.exists_notMem_finset S
  refine ⟨Nat.find hex, ?_⟩
  ext a
  rw [Finset.mem_range]
  constructor
  · intro ha
    by_contra hlt
    exact Nat.find_spec hex (h a ha _ (not_lt.1 hlt))
  · intro ha
    by_contra hna
    exact Nat.find_min hex ha hna

lemma shape_data (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ (l : ℕ) (lam cn : ℕ → ℕ), Shp l lam s ∧
    (∀ i j, i ≤ j → j < l → lam j ≤ lam i) ∧ (∀ i j, (i, j) ∈ s ↔ i < cn j) ∧ (∀ i j, i ≤ j → cn j ≤ cn i) := by
  have h1 : ∀ i, ∃ c, (s.filter (fun p => p.1 = i)).image Prod.snd = Finset.range c := by
    intro i
    apply lower_range
    intro a ha b hb
    simp only [Finset.mem_image, Finset.mem_filter] at ha ⊢
    obtain ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩ := ha
    dsimp only at h2 h3
    subst h2 h3
    exact ⟨(x, b), ⟨hs _ h1 _ (Prod.mk_le_mk.2 ⟨le_rfl, hb⟩), rfl⟩, rfl⟩
  have h2 : ∀ i, ∃ c, (s.filter (fun p => p.2 = i)).image Prod.fst = Finset.range c := by
    intro i
    apply lower_range
    intro a ha b hb
    simp only [Finset.mem_image, Finset.mem_filter] at ha ⊢
    obtain ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩ := ha
    dsimp only at h2 h3
    subst h2 h3
    exact ⟨(b, y), ⟨hs _ h1 _ (Prod.mk_le_mk.2 ⟨hb, le_rfl⟩), rfl⟩, rfl⟩
  choose lam hlam using h1
  choose cn hcn using h2
  have h3 : ∀ i j, (i, j) ∈ s ↔ j < lam i := by
    intro i j
    rw [← Finset.mem_range, ← hlam]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
  have h4 : ∀ i j, (i, j) ∈ s ↔ i < cn j := by
    intro i j
    rw [← Finset.mem_range, ← hcn]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
  refine ⟨s.sup Prod.fst + 1, lam, cn, ?_, ?_, h4, ?_⟩
  · intro i j
    rw [h3]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have := Finset.le_sup (f := Prod.fst) ((h3 i j).2 h)
    exact Nat.lt_succ_of_le this
  · intro i j hij _
    by_contra hlt
    have := hs _ ((h3 j (lam i)).2 (by omega)) (i, lam i) (Prod.mk_le_mk.2 ⟨hij, le_rfl⟩)
    rw [h3] at this; omega
  · intro i j hij
    by_contra hlt
    have := hs _ ((h4 (cn i) j).2 (by omega)) (cn i, i) (Prod.mk_le_mk.2 ⟨le_rfl, hij⟩)
    rw [h4] at this; omega

lemma hk_eq {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s) (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j)
    {i j : ℕ} (hp : (i, j) ∈ s) : hk s (i, j) = (lam i - j - 1) + (cn j - i - 1) + 1 := by
  have e : (s.filter fun q => (q.1 = i ∧ j < q.2) ∨ (q.2 = j ∧ i < q.1)) =
      (Finset.Ioo j (lam i)).image (fun b => (i, b)) ∪ (Finset.Ioo i (cn j)).image (fun a => (a, j)) := by
    have hp' := (h i j).1 hp
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · left; exact ⟨b, ⟨h2, ((h _ _).1 h1).2⟩, rfl, rfl⟩
      · right; exact ⟨a, ⟨h2, (hc _ _).1 h1⟩, rfl, rfl⟩
    · rintro (⟨x, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨x, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨(h _ _).2 ⟨hp'.1, h2⟩, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨(hc _ _).2 h2, Or.inr ⟨rfl, h1⟩⟩
  unfold hk
  dsimp only
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Nat.card_Ioo, Nat.card_Ioo]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq] at h1 h2
  obtain ⟨x, h1, h3, h4⟩ := h1
  obtain ⟨y, h5, h6, h7⟩ := h2
  omega

lemma row_hooks_gen {M : Type} [CommMonoid M] (f : ℕ → M) {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s)
    (hl : ∀ i j, i ≤ j → j < l → lam j ≤ lam i)
    (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j) (hca : ∀ i j, i ≤ j → cn j ≤ cn i) {i : ℕ} (hi : i < l) :
    (∏ j ∈ Finset.range (lam i), f (hk s (i, j))) * ∏ k ∈ Finset.Ioo i l, f (bt l lam i - bt l lam k) =
      ∏ x ∈ Finset.range (bt l lam i), f (x+1) := by
  have hcl : ∀ i j, i < cn j ↔ i < l ∧ j < lam i := fun i j => (hc i j).symm.trans (h i j)
  have hAinj : Set.InjOn (fun j => hk s (i, j) - 1) (Finset.range (lam i)) := by
    intro a ha b hb hab
    have ha := Finset.mem_range.1 ha
    have hb := Finset.mem_range.1 hb
    dsimp only at hab
    rw [hk_eq h hc ((h i a).2 ⟨hi, ha⟩), hk_eq h hc ((h i b).2 ⟨hi, hb⟩)] at hab
    have h1 := (hcl i a).2 ⟨hi, ha⟩
    have h2 := (hcl i b).2 ⟨hi, hb⟩
    rcases le_total a b with h3 | h3
    · have := hca _ _ h3; omega
    · have := hca _ _ h3; omega
  have hB : ∀ k ∈ Finset.Ioo i l, bt l lam k < bt l lam i ∧ lam k ≤ lam i ∧ i < k ∧ k < l := by
    intro k hk
    have := Finset.mem_Ioo.1 hk
    have h1 := hl i k this.1.le this.2
    unfold bt; omega
  have hBinj : Set.InjOn (fun k => bt l lam i - bt l lam k - 1) (Finset.Ioo i l) := by
    intro a ha b hb hab
    have h1 := hB a ha
    have h2 := hB b hb
    dsimp only at hab
    unfold bt at hab h1 h2
    rcases le_total a b with h3 | h3
    · have := hl _ _ h3 h2.2.2.2; omega
    · have := hl _ _ h3 h1.2.2.2; omega
  have hdisj : Disjoint ((Finset.range (lam i)).image (fun j => hk s (i, j) - 1))
      ((Finset.Ioo i l).image (fun k => bt l lam i - bt l lam k - 1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 h1
    obtain ⟨k, hk', h2⟩ := Finset.mem_image.1 h2
    have hj := Finset.mem_range.1 hj
    have h3 := hB k hk'
    rw [hk_eq h hc ((h i j).2 ⟨hi, hj⟩)] at h1
    have h4 := (hcl i j).2 ⟨hi, hj⟩
    have h5 := hcl k j
    unfold bt at h2 h3
    by_cases h6 : j < lam k
    · have := h5.2 ⟨h3.2.2.2, h6⟩; omega
    · have : ¬ (k < cn j) := fun h => h6 (h5.1 h).2
      omega
  have hun : (Finset.range (lam i)).image (fun j => hk s (i, j) - 1) ∪
      (Finset.Ioo i l).image (fun k => bt l lam i - bt l lam k - 1) = Finset.range (bt l lam i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_range]
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 hx
        have hj := Finset.mem_range.1 hj
        rw [hk_eq h hc ((h i j).2 ⟨hi, hj⟩)] at h1
        have h4 := (hcl i j).2 ⟨hi, hj⟩
        have h5 : cn j ≤ l := by
          by_contra hlt
          have := (hcl l j).1 (by omega)
          omega
        unfold bt; omega
      · obtain ⟨k, hk', h2⟩ := Finset.mem_image.1 hx
        have := hB k hk'
        omega
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hAinj, Finset.card_image_of_injOn hBinj]
      simp [bt]; omega
  rw [← hun, Finset.prod_union hdisj, Finset.prod_image hAinj, Finset.prod_image hBinj]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk'
  have := hB k hk'
  rw [Nat.sub_add_cancel (by omega)]

lemma row_hooks (z : ℂ) {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s)
    (hl : ∀ i j, i ≤ j → j < l → lam j ≤ lam i)
    (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j) (hca : ∀ i j, i ≤ j → cn j ≤ cn i) {i : ℕ} (hi : i < l) :
    (∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j))) * ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l lam i - bt l lam k)) =
      qp z (bt l lam i) := row_hooks_gen (fun j => 1 - z^j) h hl hc hca hi

lemma vdm_eq (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (hβ : ∀ i j, i < j → j < l → β j ≤ β i) :
    (Matrix.vandermonde fun i : Fin l => z^(β i)).det =
      (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(β k))) * ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z^(β i - β k)) := by
  rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  have : Finset.Ioo i.val l = (Finset.Ioi i).map Fin.valEmbedding := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_Ioi, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    · rintro ⟨y, h1, rfl⟩; exact ⟨h1, y.2⟩
  rw [this, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k hk'
  have hik : i < k := Finset.mem_Ioi.1 hk'
  have := hβ i k hik k.2
  simp only [Fin.valEmbedding_apply]
  have e : z^(β i) = z^(β k) * z^(β i - β k) := by rw [← pow_add]; congr 1; omega
  rw [e]; ring

lemma Shp_sum_row {l : ℕ} {lam : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s) :
    ∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, lam k = ∑ p ∈ s, p.1 := by
  have h1 : ∑ p ∈ s, p.1 = ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range (lam i), i := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab; simpa using (h a b).1 hab
    · rintro ⟨a, b⟩ hab; simpa [h a b] using hab
    · intros; rfl
    · intros; rfl
    · intros; rfl
  rw [h1, Finset.sum_comm' (s' := fun k => Finset.range k) (t' := Finset.range l)]
  · simp [mul_comm]
  · intro i k; simp only [Finset.mem_range, Finset.mem_Ioo]; omega

/-- The hook formula for the major index generating function; the exponent of the initial shift is
the sum of the leg lengths, that is, the sum of the row indices of the cells. -/
lemma hook_formula_gen (s : Finset (ℕ × ℕ)) (hs : straight s) : ∀ z : ℂ, z ≠ 0 → (∀ k : ℕ, z^(k+1) ≠ 1) →
    VV z s.card s 0 * ∏ p ∈ s, (1 - z ^ hk s p) = z ^ (∑ p ∈ s, p.1) * qp z s.card := by
  obtain ⟨l, lam, cn, h, hl, hc, hca⟩ := shape_data s hs
  rw [← Shp_sum_row h]
  intro z h0 hz
  have h1 := VV_closed h0 hz l s.card s lam h hl rfl 0 (Nat.zero_le _)
  have hp : ∏ p ∈ s, (1 - z ^ hk s p) = ∏ i ∈ Finset.range l, ∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab; simpa using (h a b).1 hab
    · rintro ⟨a, b⟩ hab; simpa [h a b] using hab
    · intros; rfl
    · intros; rfl
    · intros; rfl
  have hr : (∏ i ∈ Finset.range l, ∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j))) *
      ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l lam i - bt l lam k)) = ∏ i ∈ Finset.range l, qp z (bt l lam i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => row_hooks z h hl hc hca (Finset.mem_range.1 hi)
  have hb1 : ∀ i j, i < j → j < l → bt l lam j ≤ bt l lam i := by
    intro i j hij hj; have := hl i j hij.le hj; unfold bt; omega
  have hb0 : ∀ i j, i < j → j < l → bt l 0 j ≤ bt l 0 i := by
    intro i j hij hj; unfold bt; simp; omega
  have hr0 : ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l 0 i - bt l 0 k)) = ∏ i ∈ Finset.range l, qp z (bt l 0 i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hsh : Shp l 0 ∅ := by intro i j; simp
    have := row_hooks z (cn := 0) hsh (by simp) (by simp) (by simp) (Finset.mem_range.1 hi)
    simpa using this
  have hq : ∀ β : ℕ → ℕ, ∏ i ∈ Finset.range l, qp z (β i) ≠ 0 := fun β => Finset.prod_ne_zero_iff.2 fun i _ => qp_ne hz _
  have hinv : ∀ β : ℕ → ℕ, ∏ i : Fin l, (qp z (β i))⁻¹ = (∏ i ∈ Finset.range l, qp z (β i))⁻¹ := by
    intro β
    rw [Finset.prod_inv_distrib, Fin.prod_univ_eq_prod_range (fun i => qp z (β i)) l]
  rw [ME_zero_det h0 hz, ME_zero_det h0 hz, vdm_eq z l _ hb1, vdm_eq z l _ hb0, hinv, hinv, hr0] at h1
  have hq0 := hq (bt l 0)
  have hq1 := hq (bt l lam)
  rw [← hr] at hq1 h1
  rw [hp]
  have hpow : ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l lam k)) =
      z ^ (∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, lam k) * ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l 0 k)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    simp only [bt, Pi.zero_apply, zero_add, pow_add]
  rw [hpow] at h1
  have hN : (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l 0 k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ h0
  have hZ : (∏ j : Fin l, z^(j:ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ h0
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hq1
  generalize (∏ i ∈ Finset.range l, ∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j))) = A at *
  generalize (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l lam i - bt l lam k))) = B at *
  generalize (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l 0 k))) = N at *
  generalize (∏ j : Fin l, z^(j:ℕ)) = Z at *
  generalize (∏ i ∈ Finset.range l, qp z (bt l 0 i)) = Q at *
  generalize z ^ (∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, lam k) = P at *
  field_simp at h1
  linear_combination h1


end BksSkewNormality.Straight
