import Conjectures.AugmentedChowSimplexMinimum.Section
import Conjectures.AugmentedChowSimplexMinimum.SemiStep

/-!
# The polytope of the faces that are seen on both sides

The configuration of the generators of a polytope together with a multiple of a point outside the
hyperplanes of the facets. Its face poset gives the two facts about the sides of a polytope that are used for
line shellings.
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

set_option linter.unusedSectionVars false

variable {N : ℕ}

section ext

variable (P : Polytope N) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤)
  {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
  (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1))
  {p : Eu N} (hp : p - q ∈ vectorSpan ℝ P.carrier) (hne : ∀ F, a F (p - q) ≠ 1)
  {s : Finset (Eu N)} (hs : P.carrier = convexHull ℝ (Set.range fun i : s => i.1)) (σ : ℝ)

/-- The generators of the polytope and a multiple of the point `p`. -/
def extPts (s : Finset (Eu N)) (p : Eu N) (σ : ℝ) : Option s → Eu N × ℝ :=
  fun o => o.elim (σ • (p, 1)) (lift fun i : s => i.1)

/-- The indices of the generators in a face. -/
noncomputable def idx (x : Face P) : Finset s := ((faceIso P _ hs).symm x).1

lemma mem_idx (x : Face P) (i : s) : i ∈ idx P hs x ↔ i.1 ∈ x.1 := by
  have h := mem_face_iff (fun i : s => i.1) ((faceIso P _ hs).symm x).2 i
  have h2 : (faceIso P _ hs ((faceIso P _ hs).symm x)).1 = x.1 := by rw [OrderIso.apply_symm_apply]
  rw [idx, ← h, ← h2]; rfl

lemma idx_le (x y : Face P) : idx P hs x ⊆ idx P hs y ↔ x ≤ y := (faceIso P _ hs).symm.le_iff_le

lemma rk_idx (x : Face P) : rk (lift fun i : s => i.1) (idx P hs x) = frank P x := by
  have := dimOne_faceIso P _ hs ((faceIso P _ hs).symm x)
  rw [OrderIso.apply_symm_apply] at this
  exact this.symm

/-- The face with the given set of generators. -/
lemma exists_face {I : Finset s} (hI : IsF (lift fun i : s => i.1) I) : ∃ x : Face P, idx P hs x = I :=
  ⟨faceIso P _ hs ⟨I, hI⟩, by rw [idx, OrderIso.symm_apply_apply]⟩

include hs in
lemma gen_mem (i : s) : i.1 ∈ P.carrier := by rw [hs]; exact subset_convexHull ℝ _ ⟨i, rfl⟩

include hs in
/-- A linear function that is nonpositive on the generators of `P` and whose zero set is the set of generators of `x`. -/
lemma support_of_idx {φ : Eu N × ℝ →ₗ[ℝ] ℝ} {x : Face P} (h1 : ∀ i : s, φ (i.1, 1) ≤ 0)
    (h2 : ∀ i : s, i ∈ idx P hs x ↔ φ (i.1, 1) = 0) :
    (∀ y ∈ P.carrier, φ (y, 1) ≤ 0) ∧ ∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1 := by
  obtain ⟨h3, h4⟩ := zero_set_eq (fun i : s => i.1) φ h1 h2
  have h5 : x.1 = convexHull ℝ ((fun i : s => i.1) '' (idx P hs x : Set s)) := by
    have h2 : (faceIso P _ hs ((faceIso P _ hs).symm x)).1 = x.1 := by rw [OrderIso.apply_symm_apply]
    exact h2.symm
  refine ⟨fun y hy => h3 y (hs ▸ hy), fun y hy => ?_⟩
  rw [h5, h4, ← hs]
  exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

include hq hp in
lemma top_support {φ : Eu N × ℝ →ₗ[ℝ] ℝ} (h : ∀ y ∈ P.carrier, φ (y, 1) = 0) : φ (p, 1) = 0 := by
  have h1 : ∀ z ∈ vectorSpan ℝ P.carrier, φ (z, 0) = 0 := by
    intro z hz
    rw [vectorSpan_eq_span_vsub_set_right ℝ hq] at hz
    refine Submodule.span_induction (p := fun z _ => φ (z, 0) = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y, hy, rfl⟩
      change φ (y - q, 0) = 0
      rw [map_lift_sub, h y hy, h q hq, sub_zero]
    · rw [show ((0 : Eu N), (0 : ℝ)) = 0 from rfl, map_zero]
    · intro a b _ _ h1 h2
      rw [show ((a + b, 0) : Eu N × ℝ) = (a, 0) + (b, 0) by simp, map_add, h1, h2, add_zero]
    · intro t a _ h1
      rw [show ((t • a, 0) : Eu N × ℝ) = t • (a, 0) by simp, map_smul, h1, smul_zero]
  have h2 := h1 _ hp
  rwa [map_lift_sub, h q hq, sub_zero] at h2

/-- The faces of the extended configuration that contain the additional vector. -/
def Both (a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ) (q p : Eu N) (σ : ℝ) (x : Face P) : Prop :=
  x = ⊤ ∨ (Side a q p σ x ∧ Side a q p (-σ) x)

include hq hq' ha in
lemma isF_map (x : Face P) (h : Side a q p (-σ) x) : IsF (extPts s p σ) ((idx P hs x).map Function.Embedding.some) := by
  obtain ⟨φ, h1, h2, h3⟩ := support_of_side P hq hq' ha h
  refine ⟨φ, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none => change φ (σ • (p, 1)) ≤ 0; rw [map_smul, smul_eq_mul]; exact h3.le
    | some i => exact h1 _ (gen_mem P hs i)
  · cases o with
    | none =>
      refine iff_of_false (by simp) ?_
      change φ (σ • (p, 1)) ≠ 0; rw [map_smul, smul_eq_mul]; exact h3.ne
    | some i =>
      rw [show (some i : Option s) = Function.Embedding.some i from rfl, mem_map', mem_idx]
      exact (h2 _ (gen_mem P hs i)).symm

include hq hq' ha hp in
lemma isF_insertNone (x : Face P) (h : Both P a q p σ x) : IsF (extPts s p σ) (insertNone (idx P hs x)) := by
  have h0 : ∃ φ : Eu N × ℝ →ₗ[ℝ] ℝ,
      (∀ y ∈ P.carrier, φ (y, 1) ≤ 0) ∧ (∀ y ∈ P.carrier, φ (y, 1) = 0 ↔ y ∈ x.1) ∧ φ (p, 1) = 0 := by
    rcases h with rfl | ⟨h, h'⟩
    · exact ⟨0, fun _ _ => le_rfl, fun y hy => ⟨fun _ => hy, fun _ => rfl⟩, rfl⟩
    · exact support_of_both P hq hq' ha h h'
  obtain ⟨φ, h1, h2, h3⟩ := h0
  have h4 : φ (σ • (p, 1)) = 0 := by rw [map_smul, h3, smul_zero]
  refine ⟨φ, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none => exact h4.le
    | some i => exact h1 _ (gen_mem P hs i)
  · cases o with
    | none => exact iff_of_true (by simp) h4
    | some i =>
      rw [some_mem_insertNone, mem_idx]
      exact (h2 _ (gen_mem P hs i)).symm

include hq hq' ha hp hne in
/-- The faces of the extended configuration. -/
lemma isF_cases (hσ : σ ≠ 0) {K : Finset (Option s)} (hK : IsF (extPts s p σ) K) :
    ∃ x : Face P, (Side a q p (-σ) x ∧ K = (idx P hs x).map Function.Embedding.some) ∨
      (Both P a q p σ x ∧ K = insertNone (idx P hs x)) := by
  classical
  obtain ⟨φ, h1, h2⟩ := hK
  have h3 : IsF (lift fun i : s => i.1) (eraseNone K) :=
    ⟨φ, fun i => h1 (some i), fun i => by rw [mem_eraseNone]; exact h2 (some i)⟩
  obtain ⟨x, hx⟩ := exists_face P hs h3
  obtain ⟨h4, h5⟩ := support_of_idx P hs (φ := φ) (x := x) (fun i => h1 (some i)) fun i => by
    rw [hx, mem_eraseNone]; exact h2 (some i)
  have h6 : ∀ c : ℝ, c * σ * φ (p, 1) = c * φ (extPts s p σ none) := fun c => by
    change _ = c * φ (σ • (p, 1)); rw [map_smul, smul_eq_mul, mul_assoc]
  have h7 : σ * φ (p, 1) ≤ 0 := by have := h6 1; rw [one_mul, one_mul] at this; rw [this]; exact h1 none
  refine ⟨x, ?_⟩
  by_cases h8 : none ∈ K
  · refine Or.inr ⟨?_, ?_⟩
    · have h9 : φ (p, 1) = 0 := by
        have h10 := h6 1
        rw [(h2 none).1 h8, mul_zero, one_mul] at h10
        exact (mul_eq_zero.1 h10).resolve_left hσ
      by_cases hxt : x = ⊤
      · exact Or.inl hxt
      · refine Or.inr ⟨?_, side_of_support P hq hq' ha hp hne hσ hxt h4 h5 h7⟩
        have := side_of_support P hq hq' ha hp hne (neg_ne_zero.2 hσ) hxt h4 h5 (by rw [h9, mul_zero])
        rwa [neg_neg] at this
    · rw [hx]; ext o; cases o with
      | none => simpa using h8
      | some i => simp
  · refine Or.inl ⟨side_of_support P hq hq' ha hp hne hσ ?_ h4 h5 h7, ?_⟩
    · rintro rfl
      refine h8 ((h2 none).2 ?_)
      have := top_support P hq hp fun y hy => (h5 y hy).2 hy
      change φ (σ • (p, 1)) = 0; rw [map_smul, this, smul_zero]
    · rw [hx]; ext o; cases o with
      | none => simpa using h8
      | some i => simp

/-- A face that is in a facet of the class `-σ`, as a face of the extended configuration. -/
noncomputable def mkA (x : Face P) (h : Side a q p (-σ) x) : CF (extPts s p σ) := ⟨_, isF_map P hq hq' ha hs σ x h⟩

/-- The face spanned by a face of `P` and the additional vector. -/
noncomputable def mkB (x : Face P) (h : Both P a q p σ x) : CF (extPts s p σ) := ⟨_, isF_insertNone P hq hq' ha hp hs σ x h⟩

lemma mkA_rk (x : Face P) (h : Side a q p (-σ) x) :
    rk (extPts s p σ) (mkA P hq hq' ha hs σ x h).1 = frank P x := by
  have e : extPts s p σ '' ((mkA P hq hq' ha hs σ x h).1 : Set (Option s)) =
      (lift fun i : s => i.1) '' (idx P hs x : Set s) := by
    ext z
    constructor
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_coe.1 ho)
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨some i, mem_coe.2 (mem_map_of_mem _ hi), rfl⟩
  rw [← rk_idx P hs, rk, rk, e]

include hq hq' ha hp hs in
lemma mkB_rk (x : Face P) (h : Side a q p σ x) (h' : Side a q p (-σ) x) :
    rk (extPts s p σ) (mkB P hq hq' ha hp hs σ x (Or.inr ⟨h, h'⟩)).1 = frank P x + 1 := by
  rw [← mkA_rk P hq hq' ha hs σ x h']
  refine (isEulerian_CF (extPts s p σ)).cov _ _ ⟨⟨fun o ho => ?_, fun h1 => ?_⟩, fun K h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_map.1 ho
    exact some_mem_insertNone.2 hi
  · have h2 : (none : Option s) ∈ (mkA P hq hq' ha hs σ x h').1 := h1 (none_mem_insertNone)
    simp [mkA] at h2
  · by_cases h3 : none ∈ K.1
    · refine h2.not_ge fun o ho => ?_
      cases o with
      | none => exact h3
      | some i => exact h1.le (mem_map_of_mem _ (some_mem_insertNone.1 ho))
    · refine h1.not_ge fun o ho => ?_
      cases o with
      | none => exact absurd ho h3
      | some i => exact mem_map_of_mem _ (some_mem_insertNone.1 (h2.le ho))

include hq hq' ha hp hs in
lemma mkB_top : rk (extPts s p σ) (mkB P hq hq' ha hp hs σ ⊤ (Or.inl rfl)).1 = frank P ⊤ := by
  have h1 : (p, 1) ∈ Submodule.span ℝ ((lift fun i : s => i.1) '' (idx P hs ⊤ : Set s)) := by
    by_contra h
    obtain ⟨φ, h2, h3⟩ := Submodule.exists_le_ker_of_notMem h
    have h4 : ∀ i : s, φ (i.1, 1) = 0 := fun i => h3 (Submodule.subset_span ⟨i, (mem_idx P hs _ _).2 (gen_mem P hs i), rfl⟩)
    obtain ⟨_, h5⟩ := support_of_idx P hs (φ := φ) (x := ⊤) (fun i => (h4 i).le) fun i =>
      iff_of_true ((mem_idx P hs _ _).2 (gen_mem P hs i)) (h4 i)
    exact h2 (top_support P hq hp fun y hy => (h5 y hy).2 hy)
  have e : Submodule.span ℝ (extPts s p σ '' ((mkB P hq hq' ha hp hs σ ⊤ (Or.inl rfl)).1 : Set (Option s))) =
      Submodule.span ℝ ((lift fun i : s => i.1) '' (idx P hs ⊤ : Set s)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨o, ho, rfl⟩
      cases o with
      | none => exact Submodule.smul_mem _ _ h1
      | some i => exact Submodule.subset_span ⟨i, some_mem_insertNone.1 ho, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨some i, some_mem_insertNone.2 hi, rfl⟩
  rw [← rk_idx P hs, rk, rk, e]

lemma mkA_le {x y : Face P} (h : Side a q p (-σ) x) (h' : Side a q p (-σ) y) :
    mkA P hq hq' ha hs σ x h ≤ mkA P hq hq' ha hs σ y h' ↔ x ≤ y := by
  rw [← idx_le P hs]; exact map_subset_map

lemma mkB_le {x y : Face P} (h : Both P a q p σ x) (h' : Both P a q p σ y) :
    mkB P hq hq' ha hp hs σ x h ≤ mkB P hq hq' ha hp hs σ y h' ↔ x ≤ y := by
  rw [← idx_le P hs]; exact insertNone.le_iff_le

lemma mkA_le_mkB {x y : Face P} (h : Side a q p (-σ) x) (h' : Both P a q p σ y) :
    mkA P hq hq' ha hs σ x h ≤ mkB P hq hq' ha hp hs σ y h' ↔ x ≤ y := by
  rw [← idx_le P hs]
  constructor
  · intro h1 i hi
    exact some_mem_insertNone.1 (h1 (mem_map_of_mem _ hi))
  · intro h1 o ho
    obtain ⟨i, hi, rfl⟩ := mem_map.1 ho
    exact some_mem_insertNone.2 (h1 hi)

include hne in
lemma isF_cases' (hσ : σ ≠ 0) (K : CF (extPts s p σ)) : (∃ x h, K = mkA P hq hq' ha hs σ x h) ∨
    ∃ x h, K = mkB P hq hq' ha hp hs σ x h := by
  obtain ⟨x, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := isF_cases P hq hq' ha hp hne hs σ hσ K.2
  · exact Or.inl ⟨x, h1, Subtype.ext h2⟩
  · exact Or.inr ⟨x, h1, Subtype.ext h2⟩

include hq hq' ha hp hne in
open scoped Classical in
/-- The Euler characteristic of the faces above `w` that are in no facet of the class `σ`, for a face `w` that is in a
facet of the other class. -/
theorem alt_side (hσ : σ ≠ 0) {w : Face P} (hw : Side a q p (-σ) w) :
    ∑ z ∈ Ico w ⊤ with ¬ Side a q p σ z, (-1 : ℝ) ^ frank P z = -(-1) ^ frank P ⊤ := by
  obtain ⟨s, hs⟩ := P.exists_family
  have hE := isEulerian_CF (extPts s p σ)
  let A := mkA P hq hq' ha hs σ w hw
  let T := mkB P hq hq' ha hp hs σ ⊤ (Or.inl rfl)
  have hAT : A < T := lt_of_le_of_ne ((mkA_le_mkB P hq hq' ha hp hs σ hw (Or.inl rfl)).2 le_top) fun h => by
    have h1 : (none : Option s) ∈ A.1 := by rw [h]; exact none_mem_insertNone
    simp [A, mkA] at h1
  have hT : ∀ K : CF (extPts s p σ), K ≤ T := fun K => by
    rcases isF_cases' P hq hq' ha hp hne hs σ hσ K with ⟨x, h, rfl⟩ | ⟨x, h, rfl⟩
    · exact (mkA_le_mkB P hq hq' ha hp hs σ h (Or.inl rfl)).2 le_top
    · exact (mkB_le P hq hq' ha hp hs σ h (Or.inl rfl)).2 le_top
  have h0 := hE.alt A T hAT
  rw [← sum_filter_add_sum_filter_not (Icc A T) fun K => none ∈ K.1] at h0
  have h1 : ∑ K ∈ Icc A T with none ∉ K.1, (-1 : ℝ) ^ rk (extPts s p σ) K.1 =
      ∑ z ∈ Ico w ⊤ with Side a q p (-σ) z, (-1 : ℝ) ^ frank P z := by
    symm
    refine sum_bij (fun z hz => mkA P hq hq' ha hs σ z (mem_filter.1 hz).2) ?_ ?_ ?_ ?_
    · intro z hz
      refine mem_filter.2 ⟨mem_Icc.2 ⟨(mkA_le P hq hq' ha hs σ hw _).2 (mem_Ico.1 (mem_filter.1 hz).1).1, hT _⟩, ?_⟩
      simp [mkA]
    · intro z hz z' hz' h
      exact le_antisymm ((mkA_le P hq hq' ha hs σ (mem_filter.1 hz).2 (mem_filter.1 hz').2).1 h.le)
        ((mkA_le P hq hq' ha hs σ (mem_filter.1 hz').2 (mem_filter.1 hz).2).1 h.ge)
    · intro K hK
      obtain ⟨h1, h2⟩ := mem_filter.1 hK
      rcases isF_cases' P hq hq' ha hp hne hs σ hσ K with ⟨x, h, rfl⟩ | ⟨x, h, rfl⟩
      · exact ⟨x, mem_filter.2 ⟨mem_Ico.2 ⟨(mkA_le P hq hq' ha hs σ hw h).1 (mem_Icc.1 h1).1, h.ne_top⟩, h⟩, rfl⟩
      · exact absurd none_mem_insertNone h2
    · intro z hz
      rw [mkA_rk P hq hq' ha hs σ z]
  have h2 : ∑ K ∈ Icc A T with none ∈ K.1, (-1 : ℝ) ^ rk (extPts s p σ) K.1 =
      ∑ z ∈ Icc w ⊤ with Both P a q p σ z, if z = ⊤ then (-1 : ℝ) ^ frank P ⊤ else -(-1) ^ frank P z := by
    symm
    refine sum_bij (fun z hz => mkB P hq hq' ha hp hs σ z (mem_filter.1 hz).2) ?_ ?_ ?_ ?_
    · intro z hz
      exact mem_filter.2 ⟨mem_Icc.2 ⟨(mkA_le_mkB P hq hq' ha hp hs σ hw _).2 (mem_Icc.1 (mem_filter.1 hz).1).1, hT _⟩,
        none_mem_insertNone⟩
    · intro z hz z' hz' h
      exact le_antisymm ((mkB_le P hq hq' ha hp hs σ (mem_filter.1 hz).2 (mem_filter.1 hz').2).1 h.le)
        ((mkB_le P hq hq' ha hp hs σ (mem_filter.1 hz').2 (mem_filter.1 hz).2).1 h.ge)
    · intro K hK
      obtain ⟨h1, h2⟩ := mem_filter.1 hK
      rcases isF_cases' P hq hq' ha hp hne hs σ hσ K with ⟨x, h, rfl⟩ | ⟨x, h, rfl⟩
      · simp [mkA] at h2
      · exact ⟨x, mem_filter.2 ⟨mem_Icc.2 ⟨(mkA_le_mkB P hq hq' ha hp hs σ hw h).1 (mem_Icc.1 h1).1, le_top⟩, h⟩, rfl⟩
    · intro z hz
      rcases (mem_filter.1 hz).2 with rfl | ⟨h3, h4⟩
      · rw [ite_eq_left rfl, mkB_top P hq hq' ha hp hs σ]
      · rw [ite_eq_right h3.ne_top.ne, mkB_rk P hq hq' ha hp hs σ z h3 h4, pow_succ]; ring
  have h3 : ∑ z ∈ Icc w ⊤ with Both P a q p σ z, (if z = ⊤ then (-1 : ℝ) ^ frank P ⊤ else -(-1) ^ frank P z) =
      (-1) ^ frank P ⊤ - ∑ z ∈ Ico w ⊤ with Side a q p σ z ∧ Side a q p (-σ) z, (-1 : ℝ) ^ frank P z := by
    rw [← Ico_insert_right (le_top : w ≤ ⊤), filter_insert, ite_eq_left (show Both P a q p σ ⊤ from Or.inl rfl),
      sum_insert (by simp), ite_eq_left rfl, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr (filter_congr fun z hz => ?_) fun z hz => ?_
    · exact ⟨fun h => h.resolve_left (mem_Ico.1 hz).2.ne, Or.inr⟩
    · rw [ite_eq_right (mem_Ico.1 (mem_filter.1 hz).1).2.ne]
  have h4 : ∑ z ∈ Ico w ⊤ with Side a q p (-σ) z, (-1 : ℝ) ^ frank P z =
      ∑ z ∈ Ico w ⊤ with Side a q p σ z ∧ Side a q p (-σ) z, (-1 : ℝ) ^ frank P z +
        ∑ z ∈ Ico w ⊤ with ¬ Side a q p σ z, (-1 : ℝ) ^ frank P z := by
    refine sum_filter_split _ (fun z => Side a q p σ z) _ _ fun z hz h => ?_
    obtain ⟨F, h5, h6⟩ := exists_coatom_le (mem_Ico.1 hz).2
    refine ⟨⟨F, h5⟩, h6, ?_⟩
    have h7 : ¬ 0 < σ * (a ⟨F, h5⟩ (p - q) - 1) := fun h8 => h ⟨⟨F, h5⟩, h6, h8⟩
    have h8 : σ * (a ⟨F, h5⟩ (p - q) - 1) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 (hne _))
    have := lt_of_le_of_ne (not_lt.1 h7) h8
    linarith
  rw [h1, h2, h3, h4] at h0
  exact (fun u v t (h : t - u + (u + v) = 0) => by linarith : ∀ u v t : ℝ, t - u + (u + v) = 0 → v = -t) _ _ _ h0

/-- Every interval in the face poset of a configuration is the face lattice of a polytope. -/
theorem exists_quotient_CF {ι : Type*} [Fintype ι] {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (u : ι → U) {I J : CF u} (hIJ : I < J) : ∃ (M : ℕ) (Q : Polytope M), cdIndex Q = cdx (fun K : CF u => rk u K.1) I J ∧
      Q.dim + 1 + rk u I.1 = rk u J.1 := by
  classical
  obtain ⟨j, hj, hjI⟩ := exists_of_ssubset (show I.1 ⊂ J.1 from hIJ)
  have : Nonempty {i // i ∈ J.1 \ I.1} := ⟨⟨j, mem_sdiff.2 ⟨hj, hjI⟩⟩⟩
  obtain ⟨M, Q, ⟨e⟩⟩ := exists_realize (quo_pos (J := J.1) I.2)
  let f : Face Q ↪o CF u := e.symm.toOrderEmbedding.trans (quoEmb I J hIJ.le)
  have hf : ∀ F, F ∈ Set.range f ↔ I ≤ F ∧ F ≤ J := by
    intro F
    rw [← quoEmb_range I J hIJ.le F]
    constructor
    · rintro ⟨G, rfl⟩; exact ⟨e.symm G, rfl⟩
    · rintro ⟨G, hG⟩; exact ⟨e G, by
        change quoEmb I J hIJ.le (e.symm (e G)) = F
        rw [e.symm_apply_apply, hG]⟩
  have h1 : f ⊥ = I := by
    obtain ⟨G, hG⟩ := (hf I).2 ⟨le_rfl, hIJ.le⟩
    exact le_antisymm (hG ▸ f.le_iff_le.2 bot_le) ((hf _).1 ⟨⊥, rfl⟩).1
  have h2 : f ⊤ = J := by
    obtain ⟨G, hG⟩ := (hf J).2 ⟨hIJ.le, le_rfl⟩
    exact le_antisymm ((hf _).1 ⟨⊤, rfl⟩).2 (hG ▸ f.le_iff_le.2 le_top)
  have hE := isEulerian_CF u
  have h3 : ∀ F, rk u I.1 ≤ rk u (f F).1 := fun F => hE.mono.monotone ((hf _).1 ⟨F, rfl⟩).1
  have h4 : IsEulerian fun F => rk u (f F).1 - rk u I.1 :=
    IsEulerian.of_embed f (k := rk u I.1) (fun F => by have := h3 F; omega)
      (fun a b c h1 h2 => (hf c).2 ⟨((hf _).1 ⟨a, rfl⟩).1.trans h1, h2.trans ((hf _).1 ⟨b, rfl⟩).2⟩) hE
  have h5 : ∀ F, rk u (f F).1 = frank Q F + rk u I.1 := fun F => by
    have := rank_unique h4 (isEulerian_face Q) (by simp [h1]) F
    have := h3 F
    omega
  refine ⟨M, Q, ?_, ?_⟩
  · rw [cdIndex, ← cdx_embed f (s := fun K : CF u => rk u K.1) h5 (fun a b c h4 h5 => (hf c).2 ⟨((hf _).1 ⟨a, rfl⟩).1.trans h4.le,
      h5.le.trans ((hf _).1 ⟨b, rfl⟩).2⟩), h1, h2]
  · rw [← frank_top, ← h5, h2]

include hq hq' ha hp hne in
/-- Every face that is in facets of both classes is contained in such a face of codimension two. -/
theorem exists_both_ridge (hσ : σ ≠ 0) {x : Face P} (hx : Side a q p σ x) (hx' : Side a q p (-σ) x) :
    ∃ y, x ≤ y ∧ Side a q p σ y ∧ Side a q p (-σ) y ∧ frank P y + 2 = frank P ⊤ := by
  classical
  obtain ⟨s, hs⟩ := P.exists_family
  have hE := isEulerian_CF (extPts s p σ)
  let B := mkB P hq hq' ha hp hs σ x (Or.inr ⟨hx, hx'⟩)
  let T := mkB P hq hq' ha hp hs σ ⊤ (Or.inl rfl)
  have hBT : B < T := lt_of_le_of_ne ((mkB_le P hq hq' ha hp hs σ _ (Or.inl rfl)).2 le_top) fun h =>
    hx.ne_top.not_ge ((mkB_le P hq hq' ha hp hs σ _ _).1 h.ge)
  obtain ⟨K, hK⟩ := (Ico B T).exists_maximal ⟨B, mem_Ico.2 ⟨le_rfl, hBT⟩⟩
  obtain ⟨h1, h2⟩ := mem_Ico.1 hK.1
  have h3 : K ⋖ T := ⟨h2, fun z h3 h4 => h3.not_ge (hK.2 (mem_Ico.2 ⟨h1.trans h3.le, h4⟩) h3.le)⟩
  have h4 := hE.cov _ _ h3
  rcases isF_cases' P hq hq' ha hp hne hs σ hσ K with ⟨y, h, rfl⟩ | ⟨y, h, rfl⟩
  · have h5 : (none : Option s) ∈ (mkA P hq hq' ha hs σ y h).1 := h1 none_mem_insertNone
    simp [mkA] at h5
  · have hy := (mkB_le P hq hq' ha hp hs σ _ h).1 h1
    rcases h with rfl | ⟨h5, h6⟩
    · exact absurd h2 (lt_irrefl _)
    · refine ⟨y, hy, h5, h6, ?_⟩
      simp only [T] at h4
      rw [mkB_top P hq hq' ha hp hs σ, mkB_rk P hq hq' ha hp hs σ y h5 h6] at h4
      omega

include hq hq' ha hp hne in
open scoped Classical in
/-- The faces that are in facets of both classes, together with a greatest element, are the faces of a polytope. -/
theorem exists_both_polytope (hσ : σ ≠ 0) (h0 : Side a q p σ ⊥) (h0' : Side a q p (-σ) ⊥) :
    ∃ (M : ℕ) (Q : Polytope M), Q.dim + 2 = frank P ⊤ ∧ cdIndex Q = ee (frank P ⊤ - 2) +
      (1 / 2 : ℝ) • ∑ x with x ≠ ⊥ ∧ Side a q p σ x ∧ Side a q p (-σ) x,
        cdx (frank P) ⊥ x * kap (frank P ⊤ - 1 - frank P x) := by
  obtain ⟨s, hs⟩ := P.exists_family
  have hE := isEulerian_CF (extPts s p σ)
  let B := mkB P hq hq' ha hp hs σ ⊥ (Or.inr ⟨h0, h0'⟩)
  let T := mkB P hq hq' ha hp hs σ ⊤ (Or.inl rfl)
  have hBT : B < T := lt_of_le_of_ne ((mkB_le P hq hq' ha hp hs σ _ (Or.inl rfl)).2 le_top) fun h =>
    h0.ne_top.not_ge ((mkB_le P hq hq' ha hp hs σ _ _).1 h.ge)
  have hB : rk (extPts s p σ) B.1 = 1 := by rw [mkB_rk P hq hq' ha hp hs σ ⊥ h0 h0', frank_bot]
  have hT : rk (extPts s p σ) T.1 = frank P ⊤ := mkB_top P hq hq' ha hp hs σ
  obtain ⟨M, Q, h1, h2⟩ := exists_quotient_CF (extPts s p σ) hBT
  rw [hB, hT] at h2
  refine ⟨M, Q, h2, ?_⟩
  have hlt : ∀ x h, B < mkB P hq hq' ha hp hs σ x h ↔ x ≠ ⊥ := fun x h => by
    rw [lt_iff_le_not_ge, show B ≤ mkB P hq hq' ha hp hs σ x h ↔ _ from mkB_le .., show mkB P hq hq' ha hp hs σ x h ≤ B ↔ _ from mkB_le .., le_bot_iff]; simp
  have hlt' : ∀ x h, mkB P hq hq' ha hp hs σ x h < T ↔ x ≠ ⊤ := fun x h => by
    rw [lt_iff_le_not_ge, show mkB P hq hq' ha hp hs σ x h ≤ T ↔ _ from mkB_le .., show T ≤ mkB P hq hq' ha hp hs σ x h ↔ _ from mkB_le .., top_le_iff]; simp
  let α₀ := {x : Face P // Side a q p σ x ∧ Side a q p (-σ) x}
  let g : α₀ ↪o Face P := OrderEmbedding.subtype _
  let g' : α₀ ↪o CF (extPts s p σ) := OrderEmbedding.ofMapLEIff
    (fun x => mkB P hq hq' ha hp hs σ x.1 (Or.inr x.2)) fun x y => mkB_le P hq hq' ha hp hs σ _ _
  have hcd : ∀ x h, cdx (fun K : CF (extPts s p σ) => rk (extPts s p σ) K.1) B (mkB P hq hq' ha hp hs σ x (Or.inr h)) =
      cdx (frank P) ⊥ x := by
    intro x h
    have e1 := cdx_embed g (r := fun y => frank P y.1) (s := frank P) (k := 0) (fun _ => rfl)
      (fun a b c _ h2 => ⟨⟨c, b.2.1.mono P h2.le, b.2.2.mono P h2.le⟩, rfl⟩) ⟨⊥, h0, h0'⟩ ⟨x, h⟩
    have e2 := cdx_embed g' (r := fun y => frank P y.1) (s := fun K => rk (extPts s p σ) K.1) (k := 1)
      (fun y => mkB_rk P hq hq' ha hp hs σ y.1 y.2.1 y.2.2)
      (fun a b c h1 h2 => by
        rcases isF_cases' P hq hq' ha hp hne hs σ hσ c with ⟨y, h, rfl⟩ | ⟨y, h, rfl⟩
        · have h5 : (none : Option s) ∈ (mkA P hq hq' ha hs σ y h).1 := h1.le none_mem_insertNone
          simp [mkA] at h5
        · have h3 := (mkB_le P hq hq' ha hp hs σ h (Or.inr b.2)).1 h2.le
          exact ⟨⟨y, b.2.1.mono P h3, b.2.2.mono P h3⟩, rfl⟩) ⟨⊥, h0, h0'⟩ ⟨x, h⟩
    exact e2.trans e1.symm
  rw [h1, cdx_eq, hT, hB, show frank P ⊤ - 1 - 1 = frank P ⊤ - 2 by omega]
  congr 2
  symm
  refine sum_bij (fun x hx => mkB P hq hq' ha hp hs σ x (Or.inr (mem_filter.1 hx).2.2)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, h3, h4⟩ := mem_filter.1 hx
    exact mem_Ioo.2 ⟨(hlt _ _).2 h3, (hlt' _ _).2 h4.1.ne_top.ne⟩
  · intro x hx y hy h
    exact le_antisymm ((mkB_le P hq hq' ha hp hs σ _ _).1 h.le) ((mkB_le P hq hq' ha hp hs σ _ _).1 h.ge)
  · intro K hK
    obtain ⟨h3, h4⟩ := mem_Ioo.1 hK
    rcases isF_cases' P hq hq' ha hp hne hs σ hσ K with ⟨y, h, rfl⟩ | ⟨y, h, rfl⟩
    · have h5 : (none : Option s) ∈ (mkA P hq hq' ha hs σ y h).1 := h3.le none_mem_insertNone
      simp [mkA] at h5
    · have h5 := (hlt' _ _).1 h4
      exact ⟨y, mem_filter.2 ⟨mem_univ _, (hlt _ _).1 h3, h.resolve_left h5⟩, rfl⟩
  · intro x hx
    have h3 := (mem_filter.1 hx).2.2
    rw [hcd x h3, mkB_rk P hq hq' ha hp hs σ x h3.1 h3.2, show frank P ⊤ - 1 - frank P x = frank P ⊤ - (frank P x + 1) by omega]

end ext

end AugmentedChowSimplexMinimum
