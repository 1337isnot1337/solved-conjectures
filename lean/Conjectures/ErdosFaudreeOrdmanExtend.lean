import Conjectures.ErdosFaudreeOrdmanDual

/-! Extending a dual matrix by zero outside a subset preserves
all list inequalities. Simply delete all positions whose type is
outside the subset, keeping the remaining positions distinct. -/

namespace ErdosFaudreeOrdmanRectangle.Dual
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} {s : Finset I} {S : C → Finset I} {T : C → Finset (↥s)}
  {Y : ↥s → ↥s → ℝ}

def extend (Y : ↥s → ↥s → ℝ) (i j : I) :=
  if hi : i ∈ s then if hj : j ∈ s then Y ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem inside (i j : ↥s) : extend Y i.val j.val = Y i j := by
  simp [extend,i.property,j.property]

private theorem restrict_sum {V : Type} [Fintype V] (L : Finset V) (f : V → ℝ)
    (hz : ∀ i, i ∉ L → f i = 0) : ∑ i, f i = ∑ i : ↥L, f i.val := by
  exact (sum_subset (subset_univ L) (fun i _ => hz i)).symm.trans (sum_attach L f).symm

theorem extend_dual (d : Dual T Y)
    (same : ∀ i j : ↥s, meet T i j ↔ meet S i.val j.val) : Dual S (extend Y) := by
  constructor
  · intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [extend,hi,hj]
    exact d.sym _ _
  · intro i j nh
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · exact (same ⟨i,hi⟩ ⟨j,hj⟩).mp (d.present _ _ (fun eq => nh (by simp [extend,hi,hj,eq])))
      exact (nh (by simp [extend,hj])).elim
    exact (nh (by simp [extend,hi])).elim
  intro V _ f hf
  let L := univ.filter fun i => f i ∈ s
  let g (i : ↥L) : ↥s := ⟨f i,(mem_filter.mp i.property).2⟩
  have bound := d.profile (↥L) g (fun i j ne =>
    (same _ _).mpr (hf _ _ (fun e => ne (Subtype.ext e))))
  apply le_trans _ bound
  apply le_of_eq
  rw [restrict_sum L _ (by
    intro i h
    have hi : f i ∉ s := fun m => h (mem_filter.mpr ⟨mem_univ _,m⟩)
    simp [extend,hi])]
  apply sum_congr rfl
  intro i _
  rw [restrict_sum L _ (by
    intro j h
    have hj : f j ∉ s := fun m => h (mem_filter.mpr ⟨mem_univ _,m⟩)
    simp [extend,hj])]
  exact congrArg₂ (· - ·) (sum_congr rfl fun j _ => inside (g i) (g j)) (inside (g i) (g i))

variable [Fintype I]

theorem extend_value (Y : ↥s → ↥s → ℝ) (x : I → ℝ) :
    bilinear x (extend Y) x = bilinear (fun i => x i.val) Y (fun i => x i.val) := by
  unfold bilinear
  rw [restrict_sum s _ (by intro i hi; simp [extend,hi])]
  apply sum_congr rfl
  intro i _
  rw [restrict_sum s _ (by intro j hj; simp [extend,hj])]
  simp only [inside]

end
end ErdosFaudreeOrdmanRectangle.Dual
