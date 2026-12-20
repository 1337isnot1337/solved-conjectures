import Conjectures.ABSSRowsBlocks

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}

def rowCost (b d m : ℝ) := (8*b^2*d/m)^40

omit [Fintype V] in
theorem image_inter (σ : Perm V) (S A : Finset V) :
    (S.image σ ∩ A).card = (S.filter fun z => σ z ∈ A).card := by
  have h : S.image σ ∩ A = (S.filter fun z => σ z ∈ A).image σ := by
    ext y
    constructor
    · intro m
      obtain ⟨l,r⟩ := mem_inter.mp m
      obtain ⟨u,g,rfl⟩ := mem_image.mp l
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨g,r⟩,rfl⟩
    intro m
    obtain ⟨u,g,rfl⟩ := mem_image.mp m
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp g).1,(mem_filter.mp g).2⟩
  rw [h,card_image_of_injective _ σ.injective]

omit [Fintype V] in
theorem agrees {x : Finset V} {σ τ : Perm V} (h : ∀ z ∈ x, σ z = τ z) :
    x.image σ = x.image τ := image_congr h

theorem charge_by_count {I : Type} {T : Finset I} {B : I → Finset (Perm V)}
    {δ r : ℝ} (mass : vol T * δ ≤ r)
    (cost : ∀ i ∈ T, vol (B i) ≤ δ * Fintype.card (Perm V)) :
    ∑ i ∈ T, vol (B i) ≤ r * Fintype.card (Perm V) := by
  refine (sum_le_sum cost).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg _)


variable [Nonempty V]

theorem crowded_price {I : Type} (T : Finset I) (U W : I → Finset V)
    (A : I → Perm V → Finset V) {r : ℝ}
    (pos : 0 ≤ b) (hd : 0 ≤ d) (room : 8*b ≤ Fintype.card V)
    (width : ∀ i ∈ T, (U i).Nonempty ∧ vol (U i) ≤ 2*b ∧ vol (W i) ≤ 2*b)
    (sep : ∀ i ∈ T, Disjoint (W i) (U i))
    (read : ∀ i ∈ T, Reads (W i) (A i))
    (cap : ∀ i ∈ T, ∀ σ, vol (A i σ) ≤ 2*b*d)
    (mass : vol T * rowCost b d (Fintype.card V) ≤ r) :
    Priced (4*b) r (fun σ => ∀ i ∈ T, ((U i).image σ ∩ A i σ).card < 40) := by
  refine Priced.of_total T (fun i => W i ∪ U i)
    (fun i => crowded (U i) (A i) 40) ?_ ?_ (charge_by_count mass ?_) ?_
  · intro i m σ u τ v
    have w : A i τ = A i σ := read _ m τ σ fun _ l => mem_block.mp v _ (mem_union_left _ l)
    have eq : ((U i).filter fun z => τ z ∈ A i τ) =
        ((U i).filter fun z => σ z ∈ A i σ) := by
      refine filter_congr ?_
      intro z h
      rw [w,mem_block.mp v z (mem_union_right _ h)]
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact (mem_filter.mp u).2⟩
  · intro i m
    obtain ⟨u,h,v⟩ := width _ m
    refine ⟨u.mono subset_union_right,vol_union.trans ?_⟩
    linarith
  · intro i m
    obtain ⟨_,h,v⟩ := width _ m
    refine (crowded_bound (read _ m) (sep _ m) (cap _ m) (by linarith) 40).trans ?_
    have le : 2*vol (U i)*(2*b*d) ≤ 8*b^2*d := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ 2*b*d)).trans ?_
      exact le_of_eq (by ring)
    unfold rowCost
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by have := vol_nonneg (U i); positivity)
      (div_le_div_of_nonneg_right le (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)
  intro σ h i m
  rw [image_inter]
  exact lt_of_not_ge (fun n => h _ m (mem_filter.mpr ⟨mem_univ _,n⟩))
end
end ABSS.Rows
