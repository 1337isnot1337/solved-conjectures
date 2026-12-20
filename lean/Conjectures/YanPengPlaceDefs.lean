import Conjectures.YanPengCoreDefs
import Mathlib.Data.Fintype.Perm

/-! Permute the available classes, then choose one of the same number of
representatives in each class. Indices outside D have a fixed image. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

namespace Place
variable {ι V : Type} [DecidableEq ι] {D S : Finset ι} {m r : ℕ} {x : ι}
  {A : D × Fin m → V} {f₀ f : ι → V}

abbrev Draw (D : Finset ι) (m : ℕ) := Equiv.Perm D × (D → Fin m)

def sample (A : D × Fin m → V) (f₀ : ι → V) (ω : Draw D m) (i : ι) : V :=
  if h : i ∈ D then A (ω.1 ⟨i,h⟩, ω.2 ⟨i,h⟩) else f₀ i

theorem sample_mem (ω : Draw D m) (hx : x ∈ D) :
    sample A f₀ ω x = A (ω.1 ⟨x,hx⟩,ω.2 ⟨x,hx⟩) := by simp [sample,hx]

def fiber (A : D × Fin m → V) (f₀ : ι → V) (S : Finset ι) (f : ι → V) :=
  univ.filter fun ω : Draw D m => ∀ i ∈ S, sample A f₀ ω i = f i

theorem mem_fiber {ω : Draw D m} :
    ω ∈ fiber A f₀ S f ↔ ∀ i ∈ S, sample A f₀ ω i = f i := by
  simp [fiber]

theorem fiber_eq (ha : Function.Injective A) {ω ρ : Draw D m}
    (h : ω ∈ fiber A f₀ S f) (g : ρ ∈ fiber A f₀ S f) (hx : x ∈ D) (hs : x ∈ S) :
    ω.1 ⟨x,hx⟩ = ρ.1 ⟨x,hx⟩ ∧ ω.2 ⟨x,hx⟩ = ρ.2 ⟨x,hx⟩ := by
  have e := (mem_fiber.mp h x hs).trans (mem_fiber.mp g x hs).symm
  rw [sample_mem _ hx, sample_mem _ hx] at e
  exact Prod.mk.inj (ha e)

end Place

end
end YanPengSparsePerfection.Turan
