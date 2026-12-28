import Conjectures.ErdosPurdyIsoscelesTriangles.Parts
import Conjectures.ErdosPurdyIsoscelesTriangles.Planes
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Recovering the common center, the radii and the line

Parts in the class of a plane `P l` have direction `P l`.  Since almost all triples of parts that
could satisfy a distance identity do satisfy one, almost all parts of all classes lie on circles
with one common center, and in odd dimension on the perpendicular line through it.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Perpendicularity of the directions of two parts. -/
def padj (X Y : Finset E) : Prop := dir X ⟂ dir Y

/-- The identity predicate on triples of parts. -/
def PId (t : Finset E × Finset E × Finset E) : Prop := TripleId t.1 t.2.1 t.2.2

/-- Volume bound for triples of parts that could satisfy an identity but do not. -/
def DefectLE (w : Finset E → ℝ) (Q : Finset (Finset E)) (h : ℝ) : Prop :=
  ∀ F : Finset (Finset E × Finset E × Finset E),
    (∀ t ∈ F, t ∈ Q ×ˢ Q ×ˢ Q ∧ Pot Sph padj t ∧ ¬ PId t) → vol w F ≤ h

lemma avg_two {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {X Y : Finset ι} {g : ι → ι → ℝ}
    {h c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hh : 0 ≤ h) (hX : c ≤ ∑ i ∈ X, w i)
    (hY : c' ≤ ∑ i ∈ Y, w i)
    (H : ∑ i ∈ X, ∑ j ∈ Y, w i * w j * g i j ≤ h) :
    ∃ i ∈ X, ∃ j ∈ Y, g i j ≤ h / (c * c') := by
  by_contra hno
  push Not at hno
  have h1 : (∑ i ∈ X, w i) * (∑ j ∈ Y, w j) * (h / (c * c')) ≤
      ∑ i ∈ X, ∑ j ∈ Y, w i * w j * g i j := by
    rw [sum_mul_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [sum_mul]
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hno i hi j hj).le (mul_nonneg (hw i) (hw j))
  -- strictness comes from a pair of positive weights
  have hXp : 0 < ∑ i ∈ X, w i := hc.trans_le hX
  have hYp : 0 < ∑ i ∈ Y, w i := hc'.trans_le hY
  obtain ⟨i, hi, hwi⟩ := exists_lt_of_sum_lt (s := X) (f := fun _ => (0 : ℝ)) (g := w)
    (by simpa using hXp)
  obtain ⟨j, hj, hwj⟩ := exists_lt_of_sum_lt (s := Y) (f := fun _ => (0 : ℝ)) (g := w)
    (by simpa using hYp)
  have h2 : (∑ i ∈ X, w i) * (∑ j ∈ Y, w j) * (h / (c * c')) <
      ∑ i ∈ X, ∑ j ∈ Y, w i * w j * g i j := by
    rw [sum_mul_sum, sum_mul]
    refine sum_lt_sum (fun i hi => ?_) ⟨i, hi, ?_⟩
    · rw [sum_mul]
      exact sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hno i hi j hj).le (mul_nonneg (hw i) (hw j))
    · rw [sum_mul]
      refine sum_lt_sum (fun j hj =>
        mul_le_mul_of_nonneg_left (hno i hi j hj).le (mul_nonneg (hw i) (hw j))) ⟨j, hj, ?_⟩
      exact mul_lt_mul_of_pos_left (hno i hi j hj) (mul_pos hwi hwj)
  have h3 : h ≤ (∑ i ∈ X, w i) * (∑ j ∈ Y, w j) * (h / (c * c')) := by
    have h4 : c * c' ≤ (∑ i ∈ X, w i) * (∑ j ∈ Y, w j) :=
      mul_le_mul hX hY hc'.le hXp.le
    calc h = c * c' * (h / (c * c')) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

section
variable {w : Finset E → ℝ} (hw : ∀ X, 0 ≤ w X) {Q : Finset (Finset E)} {h : ℝ}
  (hF : DefectLE w Q h) (hne : ∀ X ∈ Q, X.Nonempty)
include hw hF hne

/-- The defect set of apices in `K` and base pairs in `C`. -/
lemma defect_apex {K C : Finset (Finset E)} (hK : K ⊆ Q) (hC : C ⊆ Q)
    (hCs : ∀ X ∈ C, Sph X) (hadj : ∀ k ∈ K, ∀ i ∈ C, padj k i)
    (honly : ∀ k ∈ K, ∀ i ∈ C, ∀ j ∈ C, ¬ ApexId i k j) :
    ∑ k ∈ K, ∑ i ∈ C, ∑ j ∈ C, (if ApexId k i j then 0 else w k * w i * w j) ≤ h := by
  have h1 := hF {t ∈ K ×ˢ C ×ˢ C | ¬ ApexId t.1 t.2.1 t.2.2} (by
    rintro ⟨k, i, j⟩ ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨hk, hij⟩ := mem_product.1 h1
    obtain ⟨hi, hj⟩ := mem_product.1 hij
    dsimp only at hk hi hj h2
    refine ⟨mem_product.2 ⟨hK hk, mem_product.2 ⟨hC hi, hC hj⟩⟩, ?_, ?_⟩
    · by_cases hs : Sph k
      · exact Or.inl ⟨hs, hCs i hi, hCs j hj, Or.inl (hadj k hk i hi)⟩
      · exact Or.inr (Or.inl ⟨hs, hCs i hi, hCs j hj, hadj k hk i hi, hadj k hk j hj⟩)
    · rintro (h3 | h3 | h3)
      · exact h2 h3
      · exact honly k hk i hi j hj h3
      · exact honly k hk j hj i hi h3)
  refine le_trans (le_of_eq ?_) h1
  rw [vol, sum_filter, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h2 : ApexId k i j <;> simp [h2]

lemma exists_apex_base {K C : Finset (Finset E)} (hK : K ⊆ Q) (hC : C ⊆ Q)
    (hCs : ∀ X ∈ C, Sph X) (hadj : ∀ k ∈ K, ∀ i ∈ C, padj k i)
    (honly : ∀ k ∈ K, ∀ i ∈ C, ∀ j ∈ C, ¬ ApexId i k j) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hh : 0 ≤ h) (h1 : c ≤ ∑ k ∈ K, w k) (h2 : c' ≤ ∑ i ∈ C, w i) :
    ∃ k ∈ K, ∃ i ∈ C, ∑ j ∈ C with ¬ ApexId k i j, w j ≤ h / (c * c') := by
  refine avg_two hw hc hc' hh h1 h2 (le_trans (le_of_eq ?_)
    (defect_apex hw hF hne hK hC hCs hadj honly))
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h2 : ApexId k i j <;> simp [h2]

lemma exists_base_base {K C : Finset (Finset E)} (hK : K ⊆ Q) (hC : C ⊆ Q)
    (hCs : ∀ X ∈ C, Sph X) (hadj : ∀ k ∈ K, ∀ i ∈ C, padj k i)
    (honly : ∀ k ∈ K, ∀ i ∈ C, ∀ j ∈ C, ¬ ApexId i k j) {c : ℝ} (hc : 0 < c)
    (hh : 0 ≤ h) (h2 : c ≤ ∑ i ∈ C, w i) :
    ∃ i ∈ C, ∃ j ∈ C, ∑ k ∈ K with ¬ ApexId k i j, w k ≤ h / (c * c) := by
  refine avg_two hw hc hc hh h2 h2 (le_trans (le_of_eq ?_)
    (defect_apex hw hF hne hK hC hCs hadj honly))
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (sum_comm (s := C) (t := K))
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h2 : ApexId k i j <;> simp [h2]
  ring

/-- Almost all parts perpendicular to a plane have a common projection to that plane. -/
lemma exists_common_proj {P : Submodule ℝ E} (hP : P ≠ ⊥) {K C : Finset (Finset E)}
    (hK : K ⊆ Q) (hC : C ⊆ Q) (hCs : ∀ X ∈ C, Sph X ∧ dir X = P)
    (hKP : ∀ k ∈ K, dir k ⟂ P) {c : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (h2 : c ≤ ∑ i ∈ C, w i) :
    ∃ v : E, ∃ K' ⊆ K, ∑ k ∈ K \ K', w k ≤ h / (c * c) ∧
      ∀ k ∈ K', ∀ x ∈ k, x - v ∈ Pᗮ := by
  obtain ⟨i, hi, j, hj, hij⟩ := exists_base_base hw hF hne hK hC (fun X hX => (hCs X hX).1)
    (fun k hk i hi => by unfold padj; rw [(hCs i hi).2]; exact hKP k hk)
    (fun k hk i hi j hj hid => by
      have := (hid.symm).ortho (hne k (hK hk))
      rw [(hCs i hi).2, (hCs j hj).2, Submodule.isOrtho_self] at this
      exact hP this) hc hh h2
  set K' := {k ∈ K | ApexId k i j}
  have hsd : K \ K' = {k ∈ K | ¬ ApexId k i j} := by
    ext k; simp only [K', mem_sdiff, mem_filter]; tauto
  rcases (K'.biUnion id).eq_empty_or_nonempty with he | ⟨v, hv⟩
  · refine ⟨0, K', filter_subset _ _, by rw [hsd]; exact hij, fun k hk x hx => ?_⟩
    have : x ∈ K'.biUnion id := mem_biUnion.2 ⟨k, hk, hx⟩
    rw [he] at this; simp at this
  · obtain ⟨k0, hk0, hv0⟩ := mem_biUnion.1 hv
    refine ⟨v, K', filter_subset _ _, by rw [hsd]; exact hij, fun k hk x hx => ?_⟩
    have hjn := hne j (hC hj)
    have a1 := (mem_filter.1 hk).2
    have a0 := (mem_filter.1 hk0).2
    have : dir ({x, v} : Finset E) ⟂ dir i := by
      refine dir_isOrtho_of fun a ha b hb y hy y' hy' => inner_diff_eq_zero ?_ ?_
      · rcases mem_insert.1 ha with rfl | ha
        · exact a1.const_left hjn hx hy hy'
        · rw [mem_singleton.1 ha]; exact a0.const_left hjn hv0 hy hy'
      · rcases mem_insert.1 hb with rfl | hb
        · exact a1.const_left hjn hx hy hy'
        · rw [mem_singleton.1 hb]; exact a0.const_left hjn hv0 hy hy'
    rw [(hCs i hi).2] at this
    exact this (sub_mem_dir (by simp) (by simp))

/-- The parts of the class of `P`. -/
noncomputable def cls (Q : Finset (Finset E)) (P : Submodule ℝ E) : Finset (Finset E) :=
  {X ∈ Q | Sph X ∧ dir X = P}

variable [FiniteDimensional ℝ E]

/-- A common center: off a small exceptional set of parts, all points have the projection of `o`
on every plane perpendicular to their part. -/
lemma exists_center {p : ℕ} {P : Fin p → Submodule ℝ E} (hP : IsFrame P)
    {G : Finset (Finset E)} (hG : G ⊆ Q) {c : ℝ} (hc : 0 < c) (hh : 0 ≤ h)
    (hcl : ∀ l, c ≤ ∑ i ∈ cls Q (P l), w i) :
    ∃ o : E, ∃ G' ⊆ G, ∑ k ∈ G \ G', w k ≤ p * (h / (c * c)) ∧
      ∀ k ∈ G', ∀ m, dir k ⟂ P m → ∀ x ∈ k, x - o ∈ (P m)ᗮ := by
  have hPne : ∀ l, P l ≠ ⊥ := fun l h0 => by
    have := hP.two l; rw [h0, finrank_bot] at this; omega
  have hv := fun l => exists_common_proj hw hF hne (hPne l) (K := {k ∈ G | dir k ⟂ P l})
    (C := cls Q (P l)) ((filter_subset _ _).trans hG) (filter_subset _ _)
    (fun X hX => (mem_filter.1 hX).2) (fun k hk => (mem_filter.1 hk).2) hc hh (hcl l)
  choose v K' hK' hwt hort using hv
  refine ⟨∑ l, (P l).starProjection (v l), {k ∈ G | ∀ m, dir k ⟂ P m → k ∈ K' m},
    filter_subset _ _, ?_, ?_⟩
  · have hsub : G \ {k ∈ G | ∀ m, dir k ⟂ P m → k ∈ K' m} ⊆
        univ.biUnion fun m => {k ∈ G | dir k ⟂ P m} \ K' m := by
      intro k hk
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hk
      have : ¬ ∀ m, dir k ⟂ P m → k ∈ K' m := fun h3 => h2 (mem_filter.2 ⟨h1, h3⟩)
      push Not at this
      obtain ⟨m, h3, h4⟩ := this
      exact mem_biUnion.2 ⟨m, mem_univ _, mem_sdiff.2 ⟨mem_filter.2 ⟨h1, h3⟩, h4⟩⟩
    calc _ ≤ ∑ k ∈ univ.biUnion fun m => {k ∈ G | dir k ⟂ P m} \ K' m, w k :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw _
      _ ≤ ∑ m : Fin p, ∑ k ∈ {k ∈ G | dir k ⟂ P m} \ K' m, w k :=
          sum_biUnion_le_sum_sum hw _ _
      _ ≤ ∑ _m : Fin p, h / (c * c) := sum_le_sum fun m _ => hwt m
      _ = _ := by simp
  · intro k hk m hkm x hx
    have h1 := hort m k ((mem_filter.1 hk).2 m hkm) x hx
    rw [← add_sum_erase _ _ (mem_univ m)]
    have e : x - ((P m).starProjection (v m) + ∑ l ∈ univ.erase m, (P l).starProjection (v l)) =
        (x - v m) + (v m - (P m).starProjection (v m)) -
          ∑ l ∈ univ.erase m, (P l).starProjection (v l) := by abel
    rw [e]
    refine Submodule.sub_mem _ (Submodule.add_mem _ h1
      (Submodule.sub_starProjection_mem_orthogonal _)) (Submodule.sum_mem _ fun l hl => ?_)
    exact (hP.ortho l m (ne_of_mem_erase hl)) (Submodule.starProjection_apply_mem _ _)

end

end ErdosPurdyIsoscelesTriangles
