module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteKernel.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteLinear

/-! A uniform endomorphism is singular only if it kills at least p−1
nonzero vectors. This event can be discarded in the simultaneous draw. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F]

def killed (U : Endo F) : Finset (Planes F) := (univ.erase 0).filter (fun x ↦ U x = 0)

theorem killed_lower {U : Endo F} (hu : ¬ Function.Injective U) :
    Fintype.card F - 1 ≤ (killed U).card := by
  obtain ⟨x,y,h,hne⟩ := Function.not_injective_iff.mp hu
  let z := x-y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hu' : U z = 0 := by rw [show z=x-y from rfl, map_sub, h,sub_self]
  obtain ⟨f,hf⟩ := exists_functional hz
  have h' (t : F) : f (t • z) = t := by simp [hf]
  rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : F))]
  refine card_le_card_of_injOn (fun t ↦ t • z) ?_ ?_
  · intro t ht
    have ht' := (mem_erase.mp ht).1
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
    · exact fun he ↦ ht' ((h' t).symm.trans ((congrArg f he).trans (map_zero _)))
    · rw [map_smul,hu',smul_zero]
  · exact fun t _ u _ he ↦ (h' t).symm.trans ((congrArg f he).trans (h' u))

variable [Fintype (Endo F)]

theorem killed_mean :
    (∑ U : Endo F, uniform (Endo F) U * (killed U).card) ≤ 1 := by
  let S := (univ.erase 0 : Finset (Planes F))
  have h0 : (0 : ℝ) < (Fintype.card F : ℝ)^32 := by positivity
  simp only [killed,← sum_boole, mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ S, 1 / (Fintype.card F : ℝ)^32 :=
      sum_congr rfl fun _ hx ↦ uniform_value (mem_erase.mp hx).1 0
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one h0]
      have hs := card_le_card (erase_subset (0 : Planes F) univ)
      rw [card_univ,plane_card] at hs
      exact_mod_cast hs

theorem singular_probability (hp : 5 ≤ Fintype.card F) :
    eventMass univ (uniform (Endo F)) (fun U ↦ ¬ Function.Injective U) ≤ 1/4 := by
  refine uniform_markov (f := fun U : Endo F ↦ ((killed U).card : ℝ)) (x := 4)
    (fun _ ↦ Nat.cast_nonneg _) (by norm_num) ?_ (killed_mean.trans (by norm_num))
  intro U h
  exact_mod_cast (show 4 ≤ Fintype.card F - 1 by omega).trans (killed_lower h)

end Erdos66.Remote
