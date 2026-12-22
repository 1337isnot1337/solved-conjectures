module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Bernoulli.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphBasic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod

/-! Independent Bernoulli choices, with arbitrary real success probabilities.
    All sums are on the original sample space, including the truncated tests. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section
namespace Erdos66
variable {V I : Type*}

/-- Probability of selecting exactly X among the coordinates in U. -/
def bernoulliWeight (U : Finset V) (p : V → ℝ) (X : Finset V) : ℝ :=
  (∏ v ∈ X, p v) * ∏ v ∈ U \ X, (1 - p v)

theorem bernoulli_total (U : Finset V) (p : V → ℝ) :
    ∑ X ∈ U.powerset, bernoulliWeight U p X = 1 := by
  unfold bernoulliWeight
  rw [← prod_add p (fun v ↦ 1 - p v)]
  simp

theorem bernoulli_joint {U T : Finset V} (p : V → ℝ) (ht : T ⊆ U) :
    ∑ X ∈ U.powerset with T ⊆ X, bernoulliWeight U p X = ∏ v ∈ T, p v := by
  let q (v : V) := if v ∈ T then (0 : ℝ) else 1 - p v
  have he : (∏ v ∈ U, (p v + q v)) = ∏ v ∈ T, p v := by
    calc
      _ = ∏ v ∈ U, if v ∈ T then p v else 1 := by
        refine prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ T <;> simp [q, hv]
      _ = _ := by rw [prod_ite_mem, inter_eq_right.mpr ht]
  rw [← he, prod_add, sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  by_cases h : T ⊆ X
  · simp only [h, ↓reduceIte, bernoulliWeight]
    congr 1
    refine prod_congr rfl fun v hv ↦ ?_
    have hvt : v ∉ T := fun hv' ↦ (mem_sdiff.mp hv).2 (h hv')
    simp [q, hvt]
  · obtain ⟨v, hv, hv'⟩ := not_subset.mp h
    have hz : (∏ i ∈ U \ X, q i) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨ht hv, hv'⟩) (by simp [q, hv])
    simp [h, hz]

theorem bernoulli_law (U : Finset V) (p : V → ℝ) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) :
    SelectionLaw U.powerset (bernoulliWeight U p) id U p where
  nonneg _ hX := mul_nonneg
    (prod_nonneg fun v hv ↦ (hp v (mem_powerset.mp hX hv)).1)
    (prod_nonneg fun v hv ↦ sub_nonneg.mpr (hp v (mem_sdiff.mp hv).1).2)
  prob_nonneg v hv := (hp v hv).1
  joint _ ht := bernoulli_joint p ht

/-- A statistic sees only the choices indexed by S. -/
def usesOnly (S : Finset V) (F : Finset V → ℝ) : Prop :=
  ∀ X Y : Finset V, (∀ v ∈ S, v ∈ X ↔ v ∈ Y) → F X = F Y

def bernoulliMean (U : Finset V) (p : V → ℝ) (F : Finset V → ℝ) : ℝ :=
  ∑ X ∈ U.powerset, bernoulliWeight U p X * F X

theorem bernoulli_const (U : Finset V) (p : V → ℝ) (x : ℝ) :
    bernoulliMean U p (fun _ ↦ x) = x := by
  rw [bernoulliMean, ← sum_mul, bernoulli_total, one_mul]

theorem bernoulli_split {S T : Finset V} (p : V → ℝ) (h : Disjoint S T)
    (F : Finset V → ℝ) :
    bernoulliMean (S ∪ T) p F =
      bernoulliMean S p (fun Y ↦ bernoulliMean T p (fun Z ↦ F (Y ∪ Z))) := by
  unfold bernoulliMean
  simp only [mul_sum]
  rw [← sum_product']
  have hd := disjoint_left.mp h
  refine sum_bij' (fun X _ ↦ (X ∩ S, X ∩ T)) (fun P _ ↦ P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro X _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨Y, Z⟩ hP
    simp only [mem_product, mem_powerset] at hP
    exact mem_powerset.mpr (union_subset_union hP.1 hP.2)
  · intro X hX
    have hsub := mem_powerset.mp hX
    change X ∩ S ∪ X ∩ T = X
    rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
  · rintro ⟨Y,Z⟩ hP
    simp only [mem_product, mem_powerset] at hP
    apply Prod.ext <;> ext v <;> simp only [mem_union, mem_inter] <;> grind
  · intro X hX
    have hsub := mem_powerset.mp hX
    have hu : X ∩ S ∪ X ∩ T = X := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
    have hx : Disjoint (X ∩ S) (X ∩ T) := h.mono inter_subset_right inter_subset_right
    have hu' : (S ∪ T) \ X = (S \ (X ∩ S)) ∪ (T \ (X ∩ T)) := by
      ext v
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have hx' : Disjoint (S \ (X ∩ S)) (T \ (X ∩ T)) := h.mono sdiff_subset sdiff_subset
    have hprod : (∏ v ∈ X, p v) = (∏ v ∈ X ∩ S, p v) * ∏ v ∈ X ∩ T, p v := by
      rw [← prod_union hx, hu]
    simp only [bernoulliWeight, hu, hu', hprod, prod_union hx']
    ring

theorem bernoulli_restrict {U S : Finset V} (p : V → ℝ) {F : Finset V → ℝ}
    (hs : S ⊆ U) (hf : usesOnly S F) : bernoulliMean U p F = bernoulliMean S p F := by
  conv_lhs => rw [← union_sdiff_of_subset hs]
  rw [bernoulli_split p disjoint_sdiff]
  congr 1
  funext Y
  refine Eq.trans ?_ (bernoulli_const (U \ S) p (F Y))
  unfold bernoulliMean
  refine sum_congr rfl fun Z hZ ↦ congrArg _ (hf _ _ ?_)
  intro v hv
  have hn : v ∉ Z := fun h ↦ (mem_sdiff.mp (mem_powerset.mp hZ h)).2 hv
  simp [hn]


theorem bernoulli_independent {U S T : Finset V} (p : V → ℝ) {F G : Finset V → ℝ}
    (hs : S ⊆ U) (ht : T ⊆ U) (h : Disjoint S T) (hf : usesOnly S F) (hg : usesOnly T G) :
    bernoulliMean U p (fun X ↦ F X * G X) =
      bernoulliMean U p F * bernoulliMean U p G := by
  have hfg : usesOnly (S ∪ T) (fun X ↦ F X * G X) :=
    fun X Y he ↦ congrArg₂ (· * ·) (hf X Y fun v hv ↦ he v (mem_union_left _ hv))
      (hg X Y fun v hv ↦ he v (mem_union_right _ hv))
  rw [bernoulli_restrict p (union_subset hs ht) hfg, bernoulli_restrict p hs hf,
      bernoulli_restrict p ht hg, bernoulli_split p h]
  unfold bernoulliMean
  rw [sum_mul]
  refine sum_congr rfl fun Y hY ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun Z hZ ↦ ?_
  have hf' : F (Y ∪ Z) = F Y := by
    apply hf
    intro v hv
    have hn : v ∉ Z := fun hv' ↦ disjoint_left.mp h hv (mem_powerset.mp hZ hv')
    simp [hn]
  have hg' : G (Y ∪ Z) = G Z := by
    apply hg
    intro v hv
    have hn : v ∉ Y := fun hv' ↦ disjoint_left.mp h (mem_powerset.mp hY hv') hv
    simp [hn]
  dsimp only
  rw [hf', hg']
  ring

theorem bernoulli_product {U : Finset V} (p : V → ℝ) (s : Finset I)
    (S : I → Finset V) (F : I → Finset V → ℝ)
    (hs : ∀ i ∈ s, S i ⊆ U)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ s, usesOnly (S i) (F i)) :
    bernoulliMean U p (fun X ↦ ∏ i ∈ s, F i X) =
      ∏ i ∈ s, bernoulliMean U p (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [bernoulli_const]
  | @insert a s ha ih =>
    have h1 := mem_insert_self a s
    have h2 : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ mem_insert_of_mem hi
    have hsub : s.biUnion S ⊆ U := by
      intro v hv
      obtain ⟨i, hi, hv'⟩ := mem_biUnion.mp hv
      exact hs i (h2 i hi) hv'
    have hd' : Disjoint (S a) (s.biUnion S) := by
      refine disjoint_left.mpr fun v hv hv' ↦ ?_
      obtain ⟨i, hi, hv''⟩ := mem_biUnion.mp hv'
      exact disjoint_left.mp (hd a h1 i (h2 i hi) (by grind)) hv hv''
    have hf' : usesOnly (s.biUnion S) (fun X ↦ ∏ i ∈ s, F i X) := by
      intro X Y h
      exact prod_congr rfl fun i hi ↦ hf i (h2 i hi) X Y fun v hv ↦
        h v (mem_biUnion.mpr ⟨i, hi, hv⟩)
    simp only [prod_insert ha]
    rw [bernoulli_independent p (hs a h1) hsub hd' (hf a h1) hf']
    rw [ih (fun i hi ↦ hs i (h2 i hi))
      (fun i hi j hj ↦ hd i (h2 i hi) j (h2 j hj)) (fun i hi ↦ hf i (h2 i hi))]

end Erdos66
