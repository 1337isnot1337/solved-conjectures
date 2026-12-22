import Conjectures.ABSSRowsBlocks

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}

def selfCost (b d m : ℝ) := (2*b)*(2*b)*(2*d/m)

theorem collision_local (R : V → V → Prop) (g : V → V) :
    Local (names g) (tile g) (fun i => collision R (tile g i)) := by
  intro i _ σ m τ h
  obtain ⟨x,r,y,z,e⟩ := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,x,r,y,z,by rwa [mem_block.mp h x r,mem_block.mp h y z]⟩

theorem collision_rows (l : Layout g b) (a : Sparse R d) (x : V) :
    (∑ z ∈ names g, if x ∈ tile g z then vol (collision R (tile g z)) else 0) ≤
      selfCost b d (Fintype.card V) * Fintype.card (Perm V) := by
  have h := collision_bound a (holds_all x) (l.high (g x))
  simp only [mem_tile,sum_ite_eq,name,ite_true]
  simpa only [inter_univ,vol,card_univ,selfCost] using h

theorem collision_labels (l : Layout g b) (a : Sparse R d) (x : V) :
    (∑ z ∈ names g, vol ((collision R (tile g z)).filter fun σ : Perm V =>
        x ∈ (tile g z).image σ)) ≤ selfCost b d (Fintype.card V) * Fintype.card (Perm V) := by
  have n := a.nonneg
  have p : 0 < b := by linarith [l.positive]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (assigned_sum g x) (by unfold selfCost; positivity))
  simp only [mul_sum]
  refine sum_le_sum ?_
  intro z _
  have sub : (collision R (tile g z)).filter (fun σ : Perm V => x ∈ (tile g z).image σ) ⊆
      (tile g z).biUnion (fun u => collision R (tile g z) ∩ assigned u x) := by
    intro σ m
    obtain ⟨s,r⟩ := mem_filter.mp m
    obtain ⟨u,h,e⟩ := mem_image.mp r
    exact mem_biUnion.mpr ⟨u,h,mem_inter.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩
  exact (vol_cover sub).trans (sum_le_sum fun u _ =>
    collision_bound a (holds_assign u x) (l.high z))

theorem collision_priced (l : Layout g b) (a : Sparse R d) :
    Priced (4*b) (selfCost b d (Fintype.card V))
      (fun σ => ∀ z ∈ names g, σ ∉ collision R (tile g z)) := by
  exact ⟨V,names g,tile g,fun i => collision R (tile g i),collision_local _ _,
    fun i m => ⟨active.mp m,by linarith [l.high i,l.positive]⟩,
    collision_rows l a,collision_labels l a,fun _ h => h⟩
end
end ABSS.Rows
