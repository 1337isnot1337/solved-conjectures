import Conjectures.FourierNoiseClose

namespace FourierDim.Info
open Finset
open scoped Classical
noncomputable section

variable {Y G : Type} [Fintype Y] [AddCommGroup G] [Fintype G]

def noise (e : Y → G) (q t : ℕ) := push (flat (Tape Y q t)) (tSum e t)

theorem noise_law [Nonempty Y] (e : Y → G) (q t : ℕ) : Law (noise e q t) :=
  uniform_law.push_law _

theorem noise_size [DecidableEq G] (e : Y → G) (q t : ℕ) :
    (univ.filter fun x => 0 < noise e q t x).card ≤ Fintype.card Y ^ (q*t) := by
  rw [← tape_card (q:=q) (Y:=Y) t]
  refine (card_le_card (t:=univ.image (tSum (q:=q) e t)) ?_).trans
    (card_image_le.trans_eq card_univ)
  intro x hx
  by_contra h
  have ne : ∀ z : Tape Y q t, tSum e t z ≠ x := by simpa using h
  have pos := (mem_filter.mp hx).2
  simp [noise,push,ne] at pos

omit [Fintype G] in
theorem at_shift (e : Y → G) (q t : ℕ) (a x : G) :
    shifted e q t a x = noise e q t (x-a) := by
  unfold shifted noise push
  apply sum_congr rfl
  intro z _
  simp only [add_comm a,eq_sub_iff_add_eq]

theorem shift_tv (e : Y → G) (q t : ℕ) (a b : G) :
    tv (shifted e q t a) (shifted e q t b) =
      tv (noise e q t) (fun x => noise e q t (x+(a-b))) := by
  unfold tv
  rw [← (Equiv.addRight a).sum_comp] <;> try simp only [coe_univ, Set.subset_univ]
  simp only [Equiv.coe_addRight,at_shift,add_sub_cancel_right,add_sub_assoc]

end
end FourierDim.Info
