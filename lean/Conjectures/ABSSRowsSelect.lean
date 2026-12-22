import Conjectures.ABSSRowsCost

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}
    {C : Type} {I : Finset C} {w : V → C → ℝ} {e : C → C → ℝ} {Z : Finset (Finset V)}

structure Picked (g : V → V) (R : V → V → Prop) (I : Finset C) (Z : Finset (Finset V))
    (w : V → C → ℝ) (e : C → C → ℝ) (b : ℝ) : Prop where
  layout : Layout g b
  apart : ∀ x y, R x y → g x ≠ g y
  cross : ∀ z t, z ≠ t → (tile g z ∩ around R (tile g t)).card < 40
  side : ∀ z, ∀ A ∈ Z, (tile g z ∩ A).card < 40
  col : ∀ z, ∀ i ∈ I, column w (tile g z) i
  pair : ∀ z, ∀ i ∈ I, ∀ j ∈ I, correlation w e (tile g z) (i,j)

theorem move_tile (σ : Perm V) (g : V → V) (z : V) :
    tile (g ∘ σ.symm) z = (tile g z).image σ := by
  ext x
  rw [mem_tile,mem_image]
  constructor
  · exact fun h => ⟨σ.symm x,mem_tile.mpr h,σ.apply_symm_apply _⟩
  rintro ⟨y,m,rfl⟩
  simpa only [comp_apply,Equiv.symm_apply_apply] using (mem_tile.mp m)

theorem move_layout (l : Layout g b) (σ : Perm V) : Layout (g ∘ σ.symm) b := by
  have same (z) : vol (tile (g ∘ σ.symm) z) = vol (tile g z) := by
    rw [move_tile,vol,card_image_of_injective _ σ.injective]
    rfl
  refine ⟨?_,fun z => (same z).le.trans (l.high z),l.positive,l.room⟩
  intro z m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  rw [same]
  exact l.low _ (name g _)

theorem selected (l : Layout g b) (a : Sparse R d) (m : Input I w e K)
    (bound : ∀ A ∈ Z, vol A ≤ 2*b*d) (nZ : vol Z ≤ 2*Fintype.card V*d)
    (fee : 8*(4*b)*charge b d (Fintype.card V) (Fintype.card V) K ≤ 1) :
    ∃ h, Picked h R I Z w e b := by
  have n := a.big
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have avoid := ((((collision_priced l a).combine (cross_price a l)).combine
    (external_price l a.nonneg bound nZ)).combine (column_price l m)).combine
      (correlation_price l m)
  have b0 := zero_le_one.trans l.positive
  obtain ⟨σ,⟨⟨⟨⟨adj,cross⟩,side⟩,col⟩,pair⟩⟩ :=
    avoid.possible (charge_nn b0 a.nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fee
  refine ⟨g ∘ σ.symm,move_layout l σ,?_,?_,?_,?_,?_⟩
  · intro x y edge eq
    apply adj _ (name g (σ.symm y))
    refine mem_filter.mpr ⟨mem_univ _,σ.symm x,mem_tile.mpr eq,σ.symm y,
      mem_tile.mpr rfl,?_⟩
    simpa using edge
  · intro z t ne
    rw [move_tile,move_tile]
    rcases (tile g z).eq_empty_or_nonempty with zero|nz
    · simp [zero]
    rcases (tile g t).eq_empty_or_nonempty with zero|nt
    · simp [zero,around]
    exact cross (z,t) (mem_offDiag.mpr ⟨active.mpr nz,active.mpr nt,ne⟩)
  · intro z A h
    rw [move_tile]
    rcases (tile g z).eq_empty_or_nonempty with zero|nz
    · simp [zero]
    exact side (z,A) (mem_product.mpr ⟨active.mpr nz,h⟩)
  · intro z i h
    rw [move_tile]
    rcases (tile g z).eq_empty_or_nonempty with zero|nz
    · simp [zero,column,vol]
    exact col _ (active.mpr nz) _ h
  intro z i hi j hj
  rw [move_tile]
  rcases (tile g z).eq_empty_or_nonempty with zero|nz
  · simp [zero,correlation,vol]
  exact pair _ (active.mpr nz) _ (mem_product.mpr ⟨hi,hj⟩)
end
end ABSS.Rows
