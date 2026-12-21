import Conjectures.CostelloPull

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

abbrev Colors (a : I → ℤ) (n : ℕ) := Palette (scale a) (ringSize a n)

def redMass (a : I → ℤ) (χ : Fin n → Bool) (x : ZMod (ringSize a n)) : ℝ :=
  if ∃ j, enc a j = x ∧ χ j = true then 1 else 0

omit [DecidableEq I] in
theorem redMass_le (a : I → ℤ) (χ : Fin n → Bool) (x : ZMod (ringSize a n)) :
    redMass a χ x ≤ mask (scale a) x := by
  unfold redMass
  split
  · rename_i h;obtain ⟨j,rfl,_⟩ := h
    exact (ite_eq_left (inside_enc a j) : mask (scale a) (enc a j) = 1).ge
  · exact (mask_unit _ _).1

def push (a : I → ℤ) (χ : Fin n → Bool) : Colors a n where
  red := redMass a χ
  blue x := mask (scale a) x - redMass a χ x
  hr x := by unfold redMass;split <;> simp
  hb x := sub_nonneg.mpr (redMass_le _ _ _)
  total x := by ring

omit [DecidableEq I] in
theorem push_red (a : I → ℤ) (χ : Fin n → Bool) : (push a χ).red ∘ enc a = red χ := by
  funext j
  simp [push,redMass,(enc_inj a).eq_iff,red]

omit [DecidableEq I] in
theorem blue_pull (a : I → ℤ) (P : Colors a n) :
    P.blue ∘ enc a = other (P.red ∘ enc a) := by
  funext j
  have h := P.total (enc a j)
  rw [mask,ite_eq_left (inside_enc a j)] at h
  simp only [Function.comp_apply,other]
  linarith

theorem pull_both (ha : Rich a) (P : Colors a n) :
    P.both a = objective a (P.red ∘ enc a) / denom a n := by
  have h (x : ZMod (ringSize a n)) (hx : ¬ Inside (scale a) x) :
      P.red x = 0 ∧ P.blue x = 0 := by
    have hs := P.total x
    rw [mask,ite_eq_right hx] at hs
    exact (add_eq_zero_iff_of_nonneg (P.hr x) (P.hb x)).mp hs
  rw [Palette.both,pull_mono ha (fun x hx => (h x hx).1),pull_mono ha (fun x hx => (h x hx).2),
    blue_pull,← add_div,objective]

theorem push_both (ha : Rich a) (χ : Fin n → Bool) :
    (push a χ).both a = (score a χ:ℝ) / denom a n := by
  have : Nonempty I := ⟨ha.choose⟩
  rw [pull_both ha,push_red,obj_binary]

end
end Costello
