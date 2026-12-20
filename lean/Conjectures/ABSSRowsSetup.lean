import Conjectures.ABSSRowsSelect

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

def pulled (X A : Finset V) : Finset X := X.attach.filter fun x => x.val ∈ A

def forget {X : Finset V} (S : Finset X) : Finset V := S.image Subtype.val

@[simp] theorem mem_pulled {X A : Finset V} {x : X} : x ∈ pulled X A ↔ x.val ∈ A := by
  simp [pulled]

@[simp] theorem forget_card {X : Finset V} (S : Finset X) : (forget S).card = S.card :=
  card_image_of_injective _ Subtype.val_injective

theorem pulled_size (X A : Finset V) : vol (pulled X A) ≤ vol A := by
  have h : forget (pulled X A) ⊆ A := by
    intro x m
    obtain ⟨v,l,rfl⟩ := mem_image.mp m
    exact mem_pulled.mp l
  have le := vol_mono h
  rwa [vol,forget_card] at le

theorem forget_inter {X : Finset V} (S : Finset X) (A : Finset V) :
    forget S ∩ A = forget (S ∩ pulled X A) := by
  ext x
  constructor
  · intro m
    obtain ⟨r,t⟩ := mem_inter.mp m
    obtain ⟨u,a,rfl⟩ := mem_image.mp r
    exact mem_image.mpr ⟨u,mem_inter.mpr ⟨a,mem_pulled.mpr t⟩,rfl⟩
  intro m
  obtain ⟨u,r,rfl⟩ := mem_image.mp m
  exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp r).1,
    mem_pulled.mp (mem_inter.mp r).2⟩

def inside (X : Finset V) (R : V → V → Prop) (x y : X) := R x.val y.val

theorem pulled_around [Fintype V] {X : Finset V} (R : V → V → Prop) (S : Finset X) :
    pulled X (around R (forget S)) = around (inside X R) S := by
  ext x
  simp [mem_around,forget,inside]

def project (X : Finset V) (f : X → X) (x : V) : V :=
  if h : x ∈ X then (f ⟨x,h⟩).val else x

@[simp] theorem project_val {X : Finset V} (f : X → X) (x : X) :
    project X f x.val = (f x).val := by simp [project,x.property]

theorem project_mem {X : Finset V} (f : X → X) (x) (h : x ∈ X) : project X f x ∈ X := by
  rw [project,dite_eq_left h]
  exact (f _).property

theorem project_tile {X : Finset V} (f : X → X) (z : X) :
    fiber X (project X f) z.val = forget (tile f z) := by
  ext x
  constructor
  · intro m
    obtain ⟨u,e⟩ := mem_fiber.mp m
    refine mem_image.mpr ⟨⟨x,u⟩,mem_tile.mpr (Subtype.ext ?_),rfl⟩
    rw [project,dite_eq_left u] at e
    exact e
  intro m
  obtain ⟨y,u,rfl⟩ := mem_image.mp m
  exact mem_fiber.mpr ⟨y.property,(project_val f y).trans (congrArg Subtype.val (mem_tile.mp u))⟩
end
end ABSS.Rows
