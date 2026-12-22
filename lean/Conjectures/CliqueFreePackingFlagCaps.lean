import Conjectures.CliqueFreePackingResourceTests

/-!
# Maximum change from a single flag

On the tested board, a proposal belongs to at most one of the other
resources and at most one conflict test. Count second endpoints by
reversing the incidence relation. A proposal then sees just two
resource masses and one conflict load.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {p μ P Λ : ℝ}

theorem incident_union [DecidableEq A] (S T : Finset A) (a : A) :
    incident (S ∪ T) a ≤ incident S a + incident T a := by
  by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> simp [incident,hs,ht]

theorem first_union [DecidableEq A] (R : Finset I) (S T : I → Finset A) {x : I → ℝ}
    (hp : 0 ≤ p) (hx : ∀ i, 0 ≤ x i) (a : A) :
    firstCost R (fun i => S i ∪ T i) x p a ≤ firstCost R S x p a + firstCost R T x p a := by
  unfold firstCost
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hp
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (incident_union _ _ _) (hx i)

theorem distinct_reads {X : Finset I} {F : I → Finset A} (h : Set.PairwiseDisjoint (↑X) F)
    (a : A) : readsCount X F a ≤ 1 := by
  have hc : (X.filter fun i => a ∈ F i).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    by_contra ne
    exact disjoint_left.mp (h hi hj ne) ha hb
  unfold readsCount
  exact_mod_cast hc

theorem reversed_cost {X : Finset I} {F : I → Finset I} {x : I → ℝ}
    (hp : 0 ≤ p) (hx : ∀ i, 0 ≤ x i) (hP : 0 ≤ P)
    {active : I → Prop} (ha : ∀ i ∈ X, active i)
    (reverse : ∀ i j, active j → i ∈ F j → active i ∧ j ∈ F i)
    (bound : ∀ i, active i → p*(∑ j ∈ F i, x j) ≤ P) (a : I) :
    firstCost X F x p a ≤ P := by
  simp only [firstCost,incident,mul_ite,mul_one,mul_zero,← sum_filter]
  by_cases h : active a
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) (bound a h)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hx i)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact (reverse a i (ha i hi) he).2
  have eq : (X.filter fun i => a ∈ F i) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact h (reverse a i (ha i hi) he).1
  rw [eq,sum_empty,mul_zero]
  exact hP

private theorem proposal_abstract [DecidableEq I]
    {R : Finset I} {N T Z : I → Finset I} {x : I → ℝ}
    (disj : Set.PairwiseDisjoint (↑R) N) (other : Set.PairwiseDisjoint (↑R) T)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ) (a : I)
    (h₄ : firstCost (R.biUnion N) N x p a ≤ p*Λ)
    (h₅ : firstCost (R.biUnion N) Z x p a ≤ 4) :
    influence R N (fun i => N i ∪ T i) (fun i => N i ∪ Z i) x p a ≤
      μ*(2*p+(p*Λ+4)) := by
  have h₁ := first_cap hp hm cap (distinct_reads disj a)
  have h₂ := first_cap hp hm cap (distinct_reads other a)
  have h₃ := (first_union R N T hp hx a).trans (add_le_add h₁ h₂)
  have h₆ := (first_union (R.biUnion N) N Z hp hx a).trans (add_le_add h₄ h₅)
  unfold influence
  exact (add_le_add h₃ (second_cap hp hm hx cap disj h₆)).trans (le_of_eq (by ring))

private theorem resource_in {S : Finset I} {f : I → A} {a : A} {i : I} :
    i ∈ resource S f a ↔ i ∈ S ∧ f i = a := mem_filter

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ} {G : SimpleGraph V}
    {D : B → Board k V} {t : B} {R : Finset (Cell B k V)}
    {T : Cell B k V → Finset (Cell B k V)} {x : Cell B k V → ℝ}

private theorem part {i : Cell B k V} (hi : i ∈ support D t) : i.1 = t :=
  (mem_filter.mp hi).2.1

private theorem resource_reverse (D : B → Board k V) (f : Cell B k V → A)
    (i j : Cell B k V) (hj : j ∈ support D j.1)
    (h : i ∈ resource (support D j.1) f (f j)) :
    i ∈ support D i.1 ∧ j ∈ resource (support D i.1) f (f i) := by
  obtain ⟨hs,he⟩ := resource_in.mp h
  rw [part hs]
  exact ⟨hs,resource_in.mpr ⟨hj,he.symm⟩⟩

theorem distinct_on_row (D : B → Board k V) (t : B) (r : Fin k) :
    Set.PairwiseDisjoint (↑(resource (support D t) row r)) (colSet D) := by
  intro i hi j hj ne
  obtain ⟨hi,hr⟩ := resource_in.mp hi
  obtain ⟨hj,hr'⟩ := resource_in.mp hj
  refine disjoint_left.mpr fun a ha ha' => ne (Prod.ext ((part hi).trans (part hj).symm)
    (Prod.ext (hr.trans hr'.symm) ?_))
  exact (resource_in.mp ha).2.symm.trans (resource_in.mp ha').2

theorem distinct_on_col (D : B → Board k V) (t : B) (c : V) :
    Set.PairwiseDisjoint (↑(resource (support D t) col c)) (rowSet D) := by
  intro i hi j hj ne
  obtain ⟨hi,hc⟩ := resource_in.mp hi
  obtain ⟨hj,hc'⟩ := resource_in.mp hj
  refine disjoint_left.mpr fun a ha ha' => ne (Prod.ext ((part hi).trans (part hj).symm)
    (Prod.ext ?_ (hc.trans hc'.symm)))
  exact (resource_in.mp ha).2.symm.trans (resource_in.mp ha').2

variable [DecidableEq B] [DecidableEq V]

def both (D : B → Board k V) (i : Cell B k V) := rowSet D i ∪ colSet D i

theorem other_weight (hp : 0 ≤ p) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i ∈ support D i.1, p*(∑ j ∈ rowSet D i, x j) ≤ 2)
    (hc : ∀ i ∈ support D i.1, p*(∑ j ∈ colSet D i, x j) ≤ 2)
    (G : SimpleGraph V) (R : Finset (Cell B k V)) (a : Cell B k V) :
    firstCost (R.biUnion (boardNeighbors G D)) (both D) x p a ≤ 4 := by
  have active (i) (hi : i ∈ R.biUnion (boardNeighbors G D)) : i ∈ support D i.1 := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hi
    exact neighbor_mem h
  refine (first_union _ (rowSet D) (colSet D) hp hx a).trans ?_
  have h₁ := reversed_cost hp hx (by norm_num : (0:ℝ) ≤ 2) active (resource_reverse D row) hr a
  have h₂ := reversed_cost hp hx (by norm_num : (0:ℝ) ≤ 2) active (resource_reverse D col) hc a
  exact (add_le_add h₁ h₂).trans (by norm_num)

theorem restoration_cap (matching : CoverMatching G D) (sub : R ⊆ support D t)
    (other : Set.PairwiseDisjoint (↑R) T) (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ)
    (hr : ∀ i ∈ support D i.1, p*(∑ j ∈ rowSet D i, x j) ≤ 2)
    (hc : ∀ i ∈ support D i.1, p*(∑ j ∈ colSet D i, x j) ≤ 2) (a : Cell B k V) :
    influence R (boardNeighbors G D) T (both D) x p a ≤ μ*(p+4) := by
  simpa only [mul_one] using influence_cap hp hm hx cap (disjoint_neighborhoods matching sub)
    (distinct_reads other a) (other_weight hp hx hr hc G R a)

theorem proposal_cap (matching : CoverMatching G D) (sub : R ⊆ support D t)
    (other : Set.PairwiseDisjoint (↑R) T) (hp : 0 ≤ p) (hm : 0 ≤ μ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ)
    (light : ∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ)
    (hr : ∀ i ∈ support D i.1, p*(∑ j ∈ rowSet D i, x j) ≤ 2)
    (hc : ∀ i ∈ support D i.1, p*(∑ j ∈ colSet D i, x j) ≤ 2) (a : Cell B k V) :
    let N := boardNeighbors G D
    influence R N (fun i => N i ∪ T i) (fun i => N i ∪ both D i) x p a ≤
      μ*(2*p+(p*Λ+4)) := by
  intro N
  refine proposal_abstract (N:=N) (Z:=both D) (disjoint_neighborhoods matching sub)
    other hp hm hx cap a ?_ (other_weight hp hx hr hc G R a)
  refine reversed_cost (active:=fun i => i ∈ support D i.1) hp hx
    (mul_nonneg hp hΛ) ?_ ?_ (fun i hi => mul_le_mul_of_nonneg_left (light i hi) hp) a
  · intro i hi
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hi
    exact neighbor_mem h
  exact fun _ _ hj hi => ⟨neighbor_mem hi,reverse_neighbor hj hi⟩

theorem adjustment_cap (matching : CoverMatching G D) (sub : R ⊆ support D t)
    (hp : 0 ≤ p) (hm : 0 ≤ μ) (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ)
    {J : Cell B k V → Finset A} (a : A) (count : readsCount (support D t) J a ≤ P)
    (weight : ∑ i, x i * incident (J i) a ≤ P) :
    influence R (boardNeighbors G D) J J x p a ≤ μ*(2*p*P) := by
  have h : firstCost (R.biUnion (boardNeighbors G D)) J x p a ≤ p*P := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ weight) hp
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (hx i) (incident_nonneg _ _))
  refine (influence_cap hp hm hx cap (disjoint_neighborhoods matching sub)
    ((readsCount_mono J a sub).trans count) h).trans ?_
  exact le_of_eq (by ring)

end
end CliqueFreePacking.Drift
