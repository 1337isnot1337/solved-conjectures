import Conjectures.YanPengPlaceDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

namespace Place
variable {ι V : Type} [DecidableEq ι] {D S : Finset ι} {m r : ℕ} {x : ι}
  {A : D × Fin m → V} {f₀ f : ι → V}

def change (z : D) (j : D × Fin m) (ρ ω : Draw D m) : Draw D m :=
  (ω.1.trans (Equiv.swap (ρ.1 z) j.1),
   fun i => if i = z then Equiv.swap (ρ.2 z) j.2 (ω.2 i) else ω.2 i)

theorem change_involutive (z : D) (j : D × Fin m) (ρ : Draw D m) :
    Function.Involutive (change z j ρ) := by
  intro ω
  apply Prod.ext
  · apply Equiv.ext
    intro i
    simp [change]
  · funext i
    by_cases h : i = z <;> simp [change,h]

variable {ω ρ : Draw D m}

theorem change_at (ha : Function.Injective A) (hx : x ∈ D)
    (h : ω ∈ fiber A f₀ (insert x S) f) (g : ρ ∈ fiber A f₀ (insert x S) f)
    (j : D × Fin m) :
    sample A f₀ (change ⟨x,hx⟩ j ρ ω) x = A j := by
  obtain ⟨e,d⟩ := fiber_eq ha h g hx (mem_insert_self _ _)
  rw [sample_mem _ hx]
  simp [change,e,d]

def occupied (hs : S ⊆ D) (ρ : Draw D m) :=
  S.attach.image fun i => ρ.1 ⟨i.val, hs i.property⟩

theorem change_mem (ha : Function.Injective A) (hx : x ∈ D) (ne : x ∉ S) (hs : S ⊆ D)
    (h : ω ∈ fiber A f₀ (insert x S) f) (g : ρ ∈ fiber A f₀ (insert x S) f)
    {j : D × Fin m} (hj : j.1 ∉ occupied hs ρ) :
    change ⟨x,hx⟩ j ρ ω ∈ fiber A f₀ S f := by
  apply mem_fiber.mpr
  intro i hi
  have ig : i ∈ insert x S := mem_insert_of_mem hi
  obtain ⟨e,_⟩ := fiber_eq ha h g (hs hi) ig
  have neq : (⟨i,hs hi⟩ : D) ≠ ⟨x,hx⟩ := by
    intro H
    have e : i = x := congrArg Subtype.val H
    exact ne (e ▸ hi)
  have d : ρ.1 ⟨i,hs hi⟩ ≠ j.1 := fun H => hj (mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,H⟩)
  rw [← mem_fiber.mp h i ig,sample_mem _ (hs hi),sample_mem ω (hs hi)]
  simp [change,neq,e,Equiv.swap_apply_of_ne_of_ne (ρ.1.injective.ne neq) d]

end Place

end
end YanPengSparsePerfection.Turan
