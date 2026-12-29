import Conjectures.UnitriangularCliques.Inner
import Conjectures.UnitriangularCliques.Pencil

/-!
# Enlarging the commuting families

For a strictly upper triangular matrix `X` of index `d` and a suitable space `W` of matrices
annihilated by `X` on both sides, consider the matrices `f(X) + w` of the same rank as `X`, where
`f` has no constant term and a nonzero linear coefficient and `w ∈ W`. They have the same index as
`X`. If `W` can be recovered from each of them, then the families of noncommuting matrices are
disjoint.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] {n δ : ℕ}

/-- The properties of a space of matrices attached to `X`. -/
structure Attached (X : Matrix (Fin n) (Fin n) F) (W : Submodule F (Matrix (Fin n) (Fin n) F)) :
    Prop where
  su : ∀ w ∈ W, StrictUpper w
  left : ∀ w ∈ W, X * w = 0
  right : ∀ w ∈ W, w * X = 0
  sq : ∀ w ∈ W, ∀ w' ∈ W, w * w' = 0
  rank_le : ∀ (r : ℕ) (c : Fin r → F), ∀ w ∈ W, (powSum X c + w).rank ≤ X.rank

/-- The matrices `f(X) + w` of the same rank as `X`, where `f` has degree at most `δ + 1`. -/
def Family (δ : ℕ) (X : Matrix (Fin n) (Fin n) F) (W : Submodule F (Matrix (Fin n) (Fin n) F)) :
    Set (Matrix (Fin n) (Fin n) F) :=
  {Y | ∃ (c : Fin (δ + 1) → F) (w : Matrix (Fin n) (Fin n) F), c 0 ≠ 0 ∧ w ∈ W ∧
    Y = powSum X c + w ∧ Y.rank = X.rank}

theorem powSum_mul_zero {r : ℕ} {X w : Matrix (Fin n) (Fin n) F} (h : X * w = 0) (c : Fin r → F) :
    powSum X c * w = 0 := by
  rw [powSum, sum_mul]
  exact sum_eq_zero fun j _ => by rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]

theorem mul_powSum_zero {r : ℕ} {X w : Matrix (Fin n) (Fin n) F} (h : w * X = 0) (c : Fin r → F) :
    w * powSum X c = 0 := by
  rw [powSum, mul_sum]
  exact sum_eq_zero fun j _ => by
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]

/-- Elements of the family have the index and nullity of `X`. -/
theorem family_subset_cls {r : ℕ} {X : Matrix (Fin n) (Fin n) F}
    {W : Submodule F (Matrix (Fin n) (Fin n) F)} (hX : X ∈ Cls F n (δ + 2) r)
    (hW : Attached X W) : Family δ X W ⊆ Cls F n (δ + 2) r := by
  rintro Y ⟨c, w, hc, hw, rfl, hr⟩
  obtain ⟨hSU, h0, h1, hrk⟩ := hX
  have hpw := powSum_mul_zero (hW.left w hw) c
  have hwp := mul_powSum_zero (hW.right w hw) c
  have hpow : ∀ j, (powSum X c + w) ^ (j + 2) = powSum X c ^ (j + 2) := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, pow_two, pow_two, add_mul, mul_add, mul_add, hpw, hwp, hW.sq w hw w hw]
      simp
    | succ j ih =>
      rw [pow_succ, show j + 1 + 1 = j + 2 from rfl, ih, mul_add, pow_succ (powSum X c) (j + 1),
        mul_assoc (powSum X c ^ (j + 1)) _ w, hpw, mul_zero, add_zero]
      rw [← pow_succ, ← pow_succ]
  have hlead : ∀ j, X ^ (j + 1) = 0 → powSum X c ^ j = c 0 ^ j • X ^ j := by
    intro j hj
    obtain ⟨Z, -, hZ⟩ := powSum_pow_eq X c j
    rw [hZ, hj, zero_mul, add_zero]
  refine ⟨(hSU.powSum c).add (hW.su w hw), ?_, ?_, by rw [hr]; exact hrk⟩
  · rw [hpow, hlead _ (by rw [pow_succ, h0, zero_mul]), h0, smul_zero]
  · rw [show δ + 2 - 1 = δ + 1 by omega] at h1 ⊢
    rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · intro h2
      have h2 : powSum X c + w = 0 := (pow_one _).symm.trans h2
      rw [h2, Matrix.rank_zero] at hr
      apply h1
      have : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hr.symm
      rw [LinearMap.range_eq_bot] at this
      rw [zero_add, pow_one]
      ext i j
      have := congrFun (LinearMap.congr_fun this (Pi.single j 1)) i
      simpa [mulVecLin_apply, mulVec_single_one] using this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hδ.ne'
      intro h2
      have h3 := (hpow j).symm.trans h2
      rw [hlead _ h0] at h3
      exact smul_ne_zero (pow_ne_zero _ hc) h1 h3

/-- Two matrices whose families meet commute, if they have the same attached space. -/
theorem commute_of_mem_family {d : ℕ} {X X' Y : Matrix (Fin n) (Fin n) F}
    {W : Submodule F (Matrix (Fin n) (Fin n) F)} (hX : X ^ d = 0) (hX' : X' ^ d = 0)
    (hW : Attached X W) (hY : Y ∈ Family δ X W) (hY' : Y ∈ Family δ X' W) :
    Commute X X' := by
  obtain ⟨c, w, hc, hw, hYe, -⟩ := hY
  obtain ⟨c', w', hc', hw', hYe', -⟩ := hY'
  have h1 : ∀ v ∈ W, Commute Y v := by
    intro v hv
    rw [Commute, SemiconjBy, hYe, add_mul, mul_add, powSum_mul_zero (hW.left v hv),
      mul_powSum_zero (hW.right v hv), hW.sq w hw v hv, hW.sq v hv w hw]
  have hp : powSum X c = Y - w := by rw [hYe, add_sub_cancel_right]
  have hp' : powSum X' c' = Y - w' := by rw [hYe', add_sub_cancel_right]
  have hww : Commute w w' := by
    rw [Commute, SemiconjBy, hW.sq w hw w' hw', hW.sq w' hw' w hw]
  have h2 : Commute (powSum X c) (powSum X' c') := by
    rw [hp, hp']
    exact ((Commute.refl Y).sub_right (h1 w' hw')).sub_left ((h1 w hw).symm.sub_right hww)
  exact (commute_of_powSum hX' hc' (commute_of_powSum hX hc h2).symm).symm

/-- Independence of the powers from the attached space. -/
theorem powSum_eq_last {X w : Matrix (Fin n) (Fin n) F} (h0 : X ^ (δ + 2) = 0)
    (h1 : X ^ (δ + 1) ≠ 0) (hw : X * w = 0) {c : Fin (δ + 1) → F} (h : powSum X c + w = 0) :
    (∀ j : Fin (δ + 1), j.1 < δ → c j = 0) ∧ w = -(c (Fin.last δ) • X ^ (δ + 1)) := by
  have hT : ∀ j, (LinearMap.mulLeft F X ^ j) X = X ^ (j + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, ← pow_succ']
  have h2 : X * powSum X c = 0 := by
    have := congrArg (X * ·) h
    simpa [mul_add, hw] using this
  have h3 : ∀ j < δ + 1, (if hj : 1 ≤ j ∧ j < δ + 1 then c ⟨j - 1, by omega⟩ else 0) = 0 := by
    refine chain_coeff_eq_zero (LinearMap.mulLeft F X) X (k := δ + 1) (by rw [hT]; exact h1)
      (by rw [hT]; exact h0) (fun j => if hj : 1 ≤ j ∧ j < δ + 1 then c ⟨j - 1, by omega⟩ else 0) ?_
    rw [powSum, mul_sum, Fin.sum_univ_castSucc] at h2
    simp only [mul_smul_comm, ← pow_succ', Fin.val_last, Fin.val_castSucc] at h2
    rw [h0, smul_zero, add_zero] at h2
    rw [sum_range_succ', ← h2, ← Fin.sum_univ_eq_sum_range (fun k =>
      (if hj : 1 ≤ k + 1 ∧ k + 1 < δ + 1 then c ⟨k + 1 - 1, by omega⟩ else 0) •
        (LinearMap.mulLeft F X ^ (k + 1)) X) δ]
    simp only [hT, show ¬ 1 ≤ 0 by omega, false_and, dite_false, zero_smul, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [dite_eq_left ⟨by omega, by omega⟩]
    rfl
  have h4 : ∀ j : Fin (δ + 1), j.1 < δ → c j = 0 := by
    intro j hj
    have := h3 (j.1 + 1) (by omega)
    simpa [hj] using this
  refine ⟨h4, ?_⟩
  have h5 : powSum X c = c (Fin.last δ) • X ^ (δ + 1) := by
    rw [powSum, sum_eq_single_of_mem (Fin.last δ) (mem_univ _), Fin.val_last]
    intro j _ hj
    rw [h4 j (Fin.val_lt_last hj), zero_smul]
  rw [← h5]
  exact (neg_eq_of_add_eq_zero_right h).symm

theorem powSum_sub {X : Matrix (Fin n) (Fin n) F} {r : ℕ} (c c' : Fin r → F) :
    powSum X (c - c') = powSum X c - powSum X c' := by
  simp [powSum, sub_smul, sum_sub_distrib]

section Finite

variable [Fintype F]

/-- A lower bound for the size of a family with a two-dimensional attached space. -/
theorem le_ncard_family_two {X : Matrix (Fin n) (Fin n) F}
    {W : Submodule F (Matrix (Fin n) (Fin n) F)} (hSU : StrictUpper X) (h0 : X ^ (δ + 2) = 0)
    (h1 : X ^ (δ + 1) ≠ 0) (hW : Attached X W) {w₁ w₂ : Matrix (Fin n) (Fin n) F} (hw₁ : w₁ ∈ W)
    (hw₂ : w₂ ∈ W) (hind : ∀ a s t : F, s • w₁ + t • w₂ = a • X ^ (δ + 1) → s = 0 ∧ t = 0) :
    (Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - n) * (Fintype.card F - n) ≤
      (Family δ X W).ncard := by
  let A : Set (Fin (δ + 1) → F) := {c | c 0 ≠ 0}
  let B : (Fin (δ + 1) → F) → Set F := fun c => {s | X.rank ≤ (powSum X c + s • w₁).rank}
  let A' : Set ((Fin (δ + 1) → F) × F) := {p | p.1 ∈ A ∧ p.2 ∈ B p.1}
  let B' : (Fin (δ + 1) → F) × F → Set F := fun p =>
    {t | X.rank ≤ (powSum X p.1 + p.2 • w₁ + t • w₂).rank}
  have e1 : (Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - n) ≤ A'.ncard := by
    rw [← ncard_coeff_ne_zero F δ]
    refine le_ncard_fibre A B _ fun c hc => ?_
    have := ncard_rank_ge (powSum X c) w₁
    rwa [rank_powSum hSU hc] at this
  have hrk : ∀ p : (Fin (δ + 1) → F) × F, p ∈ A' →
      (powSum X p.1 + p.2 • w₁).rank = X.rank := fun p hp =>
    le_antisymm (hW.rank_le _ _ _ (W.smul_mem _ hw₁)) hp.2
  have e2 := le_ncard_fibre A' B' (Fintype.card F - n) fun p hp => by
    have := ncard_rank_ge (powSum X p.1 + p.2 • w₁) w₂
    rwa [hrk p hp] at this
  refine (Nat.mul_le_mul_right _ e1).trans (e2.trans ?_)
  refine Set.ncard_le_ncard_of_injOn
    (fun p => powSum X p.1.1 + (p.1.2 • w₁ + p.2 • w₂)) ?_ ?_ (Set.toFinite _)
  · rintro ⟨⟨c, s⟩, t⟩ ⟨⟨hc, -⟩, h⟩
    have hmem := W.add_mem (W.smul_mem s hw₁) (W.smul_mem t hw₂)
    refine ⟨c, _, hc, hmem, rfl, le_antisymm (hW.rank_le _ _ _ hmem) ?_⟩
    rw [← add_assoc]; exact h
  · rintro ⟨⟨c, s⟩, t⟩ - ⟨⟨c', s'⟩, t'⟩ - h
    have hmem := W.add_mem (W.smul_mem (s - s') hw₁) (W.smul_mem (t - t') hw₂)
    have h2 : powSum X (c - c') + ((s - s') • w₁ + (t - t') • w₂) = 0 := by
      have h' : powSum X c + (s • w₁ + t • w₂) = powSum X c' + (s' • w₁ + t' • w₂) := h
      rw [powSum_sub, sub_smul, sub_smul, ← sub_eq_zero.2 h']
      abel
    obtain ⟨h3, h4⟩ := powSum_eq_last h0 h1 (hW.left _ hmem) h2
    rw [← neg_smul] at h4
    obtain ⟨h5, h6⟩ := hind _ _ _ h4
    rw [h5, h6, zero_smul, zero_smul, add_zero, eq_comm, smul_eq_zero, or_iff_left h1,
      neg_eq_zero] at h4
    have hc : c - c' = 0 := by
      ext j
      rcases eq_or_ne j (Fin.last δ) with rfl | hj
      · exact h4
      · exact h3 j (Fin.val_lt_last hj)
    rw [sub_eq_zero.1 hc, sub_eq_zero.1 h5, sub_eq_zero.1 h6]

/-- A lower bound for the size of a family if the attached space has an element outside the line
of the last power. -/
theorem le_ncard_family_one {X : Matrix (Fin n) (Fin n) F}
    {W : Submodule F (Matrix (Fin n) (Fin n) F)} (hSU : StrictUpper X) (h0 : X ^ (δ + 2) = 0)
    (h1 : X ^ (δ + 1) ≠ 0) (hW : Attached X W) {w : Matrix (Fin n) (Fin n) F} (hw : w ∈ W)
    (hind : ∀ a : F, w ≠ a • X ^ (δ + 1)) :
    (Fintype.card F - 1) * Fintype.card F ^ δ * (Fintype.card F - n) ≤ (Family δ X W).ncard := by
  let A : Set (Fin (δ + 1) → F) := {c | c 0 ≠ 0}
  let B : (Fin (δ + 1) → F) → Set F := fun c => {s | X.rank ≤ (powSum X c + s • w).rank}
  have e1 := le_ncard_fibre A B (Fintype.card F - n) fun c hc => by
    have := ncard_rank_ge (powSum X c) w
    rwa [rank_powSum hSU hc] at this
  rw [ncard_coeff_ne_zero] at e1
  refine e1.trans ?_
  refine Set.ncard_le_ncard_of_injOn (fun p => powSum X p.1 + p.2 • w) ?_ ?_ (Set.toFinite _)
  · rintro ⟨c, s⟩ ⟨hc, h⟩
    have hmem := W.smul_mem s hw
    exact ⟨c, _, hc, hmem, rfl, le_antisymm (hW.rank_le _ _ _ hmem) h⟩
  · rintro ⟨c, s⟩ - ⟨c', s'⟩ - h
    have hmem := W.smul_mem (s - s') hw
    have h2 : powSum X (c - c') + (s - s') • w = 0 := by
      have h' : powSum X c + s • w = powSum X c' + s' • w := h
      rw [powSum_sub, sub_smul, ← sub_eq_zero.2 h']
      abel
    obtain ⟨h3, h4⟩ := powSum_eq_last h0 h1 (hW.left _ hmem) h2
    rw [← neg_smul] at h4
    have h5 : s - s' = 0 := by
      by_contra hne
      refine hind ((s - s')⁻¹ * -(c - c') (Fin.last δ)) ?_
      rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [h5, zero_smul, eq_comm, smul_eq_zero, or_iff_left h1, neg_eq_zero] at h4
    have hc : c - c' = 0 := by
      ext j
      rcases eq_or_ne j (Fin.last δ) with rfl | hj
      · exact h4
      · exact h3 j (Fin.val_lt_last hj)
    rw [sub_eq_zero.1 hc, sub_eq_zero.1 h5]

/-- The packing bound for a noncommuting set in a class of given index and nullity. -/
theorem card_mul_le_of_attached {r s : ℕ} (I : Finset (Matrix (Fin n) (Fin n) F))
    (hI : Noncomm (I : Set (Matrix (Fin n) (Fin n) F)))
    (hcls : ∀ X ∈ I, X ∈ Cls F n (δ + 2) r)
    (W : Matrix (Fin n) (Fin n) F → Submodule F (Matrix (Fin n) (Fin n) F))
    (hW : ∀ X ∈ I, Attached X (W X))
    (hrec : ∀ X ∈ I, ∀ Y ∈ Family δ X (W X), W Y = W X)
    (hs : ∀ X ∈ I, s ≤ (Family δ X (W X)).ncard) :
    I.card * s ≤ (Cls F n (δ + 2) r).ncard := by
  refine card_mul_le_of_families I hI (fun X => Family δ X (W X)) _ s
    (fun X hX => family_subset_cls (hcls X hX) (hW X hX)) hs ?_
  intro X hX X' hX' Y hY hY'
  have h1 := hrec X hX Y hY
  have h2 := hrec X' hX' Y hY'
  have h3 : W X' = W X := h2.symm.trans h1
  rw [h3] at hY'
  exact commute_of_mem_family (hcls X hX).2.1 (hcls X' hX').2.1 (hW X hX) hY hY'

end Finite

end UnitriangularCliques
