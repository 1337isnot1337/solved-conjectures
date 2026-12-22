import Conjectures.ABSSRowsLoad

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}

def names (g : V → V) : Finset V := univ.image g

abbrev tile (g : V → V) (z : V) := fiber univ g z

structure Layout (g : V → V) (b : ℝ) : Prop where
  low : ∀ z ∈ names g, b ≤ vol (tile g z)
  high : ∀ z, vol (tile g z) ≤ 2*b
  positive : 1 ≤ b
  room : 8*b ≤ Fintype.card V

@[simp] theorem mem_tile : x ∈ tile g z ↔ g x = z := by simp [tile]

theorem name (g : V → V) (x : V) : g x ∈ names g :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem active : z ∈ names g ↔ (tile g z).Nonempty := by
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact ⟨i,mem_tile.mpr rfl⟩
  rintro ⟨i,m⟩
  exact mem_image.mpr ⟨i,mem_univ _,mem_tile.mp m⟩

theorem tile_sum (g : V → V) (f : V → ℝ) :
    ∑ z ∈ names g, ∑ x ∈ tile g z, f x = ∑ x, f x :=
  sum_fiberwise_of_maps_to (g:=g) (s:=univ) (fun x _ => name g x) _

theorem assigned_sum (g : V → V) (x : V) :
    (∑ z ∈ names g, ∑ u ∈ tile g z, vol (assigned u x)) ≤ Fintype.card (Perm V) := by
  rw [tile_sum]
  have sum : ∑ u : V, vol (assigned u x) = ∑ u : V, ∑ σ : Perm V,
      if σ u = x then (1:ℝ) else 0 := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [sum,sum_comm]
  have h (σ : Perm V) (_ : σ ∈ univ) : (∑ u, if σ u = x then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single (σ.symm x)]
    · simp
    · intro y _ ne
      exact ite_eq_right (fun e => ne (σ.injective (e.trans (σ.apply_symm_apply _).symm)))
    · simp
  exact le_of_eq ((sum_congr rfl h).trans (by simp))
end
end ABSS.Rows
