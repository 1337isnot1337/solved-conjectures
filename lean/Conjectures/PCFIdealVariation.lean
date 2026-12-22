import Conjectures.PCFIdealLaw
import Conjectures.PCFVariation

/-! Swapping two colors within a group changes the singleton
count by at most four, regardless of which vertices are tested. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}


def lossCount (F : Ω → V → Option D) (U : Finset V) (ω : Ω) :=
  -((singles (F ω) U).card : ℝ)

omit [Fintype Ω] in
theorem System.Law.swap_loss (h : M.Law F) {ρ ν : Ω} (U : Finset V)
    (he : ∀ i, F ν i = if i ∈ M.group x then (F ρ i).map (Equiv.swap c d) else F ρ i) :
    |lossCount F U ρ - lossCount F U ν| ≤ 4 := by
  let X := (M.group x).filter fun i => F ρ i = some c ∨ F ρ i = some d
  have inj : Set.InjOn (F ρ) ↑X := by
    intro i hi j hj e
    obtain ⟨a,ha⟩ := h.full ρ i
    apply (h.valid ρ).inj j i _ a (e.symm.trans ha) ha
    rw [(M.same (mem_filter.mp hj).1).1]
    exact (mem_filter.mp hi).1
  have size : X.card ≤ 2 := by
    have sub : X.image (F ρ) ⊆ {some c, some d} := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      simpa only [mem_insert,mem_singleton] using (mem_filter.mp hi).2
    rw [← card_image_of_injOn inj]
    refine (card_le_card sub).trans ?_
    exact (card_insert_le _ _).trans (by simp)
  have eq (i : V) (_ : i ∈ U) (hi : i ∉ X) : F ρ i = F ν i := by
    rw [he]
    split
    · rename_i hi'
      obtain ⟨a,ha⟩ := h.full ρ i
      have ac : a ≠ c := by
        rintro rfl
        exact hi (mem_filter.mpr ⟨hi',Or.inl ha⟩)
      have ad : a ≠ d := by
        rintro rfl
        exact hi (mem_filter.mpr ⟨hi',Or.inr ha⟩)
      rw [ha,Option.map_some,Equiv.swap_apply_of_ne_of_ne ac ad]
    rfl
  have b : ((singles (F ρ) U).card:ℝ) ≤ (singles (F ν) U).card + 4 := by
    exact_mod_cast (show (singles (F ρ) U).card ≤ (singles (F ν) U).card + 4 from
      (singles_loss eq).trans (by omega))
  have a : ((singles (F ν) U).card:ℝ) ≤ (singles (F ρ) U).card + 4 := by
    exact_mod_cast (show (singles (F ν) U).card ≤ (singles (F ρ) U).card + 4 from
      (singles_loss (fun i hi hX => (eq i hi hX).symm)).trans (by omega))
  unfold lossCount
  rw [abs_le]
  constructor <;> linarith only [a,b]

end
end PCF
