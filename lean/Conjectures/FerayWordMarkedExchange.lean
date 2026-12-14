import Conjectures.FerayWordMarkedTrace

/-! At the least marking size, freeing one letter kills the stabilizer
average of a marked vector. Compute this average with single exchanges. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {x : Fin n}

private theorem free_image {g : S n} (hg : g ∈ markStab (A.erase x)) (u : Fin n) :
    g u ∈ (A.erase x)ᶜ ↔ u ∈ (A.erase x)ᶜ := by
  rw [Finset.mem_compl, Finset.mem_compl, not_congr]
  constructor
  · intro h
    rwa [show u = g u from (g.injective ((mem_markStab _ _).mp hg (g u) h)).symm]
  · intro h
    rwa [(mem_markStab _ _).mp hg u h]

private theorem exchange_fixed {g : S n} (hg : g ∈ markStab (A.erase x))
    {u : Fin n} (hu : u ∈ (A.erase x)ᶜ) :
    (swap x (g u))⁻¹ * (g * swap x u) ∈ markStab A := by
  rw [swap_inv, mem_markStab]
  intro z hz
  by_cases he : z = x
  · subst z
    simp [Perm.mul_apply]
  have hmem := Finset.mem_erase.mpr ⟨he,hz⟩
  have hzu : z ≠ u := by
    intro e
    exact Finset.mem_compl.mp hu (e ▸ hmem)
  have hzgu : z ≠ g u := by
    intro e
    exact Finset.mem_compl.mp ((free_image hg u).mpr hu) (e ▸ hmem)
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne he hzu,
    (mem_markStab _ _).mp hg z hmem, swap_apply_of_ne_of_ne he hzgu]

theorem exchange_sum_zero (V : FDRep ℂ (S n)) (v : V)
    (hv : ∀ g ∈ markStab A, V.ρ g v = v)
    (hmin : ¬ hasMarkedVector V (A.erase x)) :
    (∑ u ∈ (A.erase x)ᶜ, V.ρ (swap x u) v) = 0 := by
  by_contra he
  refine hmin ⟨_, he, ?_⟩
  intro g hg
  rw [map_sum]
  apply Finset.sum_equiv g (fun z => (free_image hg z).symm)
  intro u hu
  have h := hv _ (exchange_fixed hg hu)
  rw [← Module.End.mul_apply, ← map_mul]
  have hh := congrArg (V.ρ (swap x (g u))) h
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hh
  exact hh


/-- Zero-sum relation when the mark at x is freed. -/
theorem marked_coefficient_exchange (V : FDRep ℂ (S n)) (v : V) (f : Module.Dual ℂ V)
    (hv : ∀ g ∈ markStab A, V.ρ g v = v)
    (hmin : ¬ hasMarkedVector V (A.erase x)) (g : S n) :
    (∑ u ∈ (A.erase x)ᶜ, f (V.ρ (g * swap x u) v)) = 0 := by
  simp only [map_mul, Module.End.mul_apply, ← map_sum, exchange_sum_zero V v hv hmin, map_zero]

/-- When both images fall outside the marked set, the swap on the right
is equivalent to a swap on the left that fixes every mark. -/
theorem exchange_unchanged (V : FDRep ℂ (S n)) (v : V) (f : Module.Dual ℂ V)
    (hf : ∀ t ∈ markStab A, ∀ w : V, f (V.ρ t w) = f w)
    {u : Fin n} {g : S n} (hx : g x ∉ A) (hu : g u ∉ A) :
    f (V.ρ (g * swap x u) v) = f (V.ρ g v) := by
  have he : g * swap x u = swap (g x) (g u) * g := by
    apply Equiv.ext
    intro z
    simp [Perm.mul_apply, swap_apply_def, apply_ite g]
  have hs : swap (g x) (g u) ∈ markStab A := by
    rw [mem_markStab]
    intro z hz
    exact swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hu (h ▸ hz))
  rw [he, map_mul, Module.End.mul_apply, hf _ hs]


end
end FerayConjugatePowerWord.Mixture
