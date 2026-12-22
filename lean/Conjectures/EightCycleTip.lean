import Conjectures.EightCycleMap

namespace EightCycle.Base.Frame
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}
variable {G : Frame C Z} {a b c d e u v w : X} {φ : X → Z} {H : SimpleGraph X}

def Tip (G : Frame C Z) (n : ℕ) (r : Z) (i : C) (x : Z) :=
  (n ≤ 3 ∧ x = G.step i r) ∨ ∃ j, i ≠ j ∧ x = G.step j (G.step i r)

theorem Near.step (h : G.Near n (G.step i x) y) : G.Near (n+1) x y := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨i::l,Nat.succ_le_succ hl,he⟩

theorem Tip.six (ht : G.Tip n x i y) (hn : G.Near n y z) (hdm : n ≤ 4) : G.Near 6 x z := by
  rcases ht with ⟨ht,rfl⟩|⟨j,_,rfl⟩
  · exact hn.step.le (by omega)
  · exact hn.step.step.le (by omega)

theorem Tip.first (ht : G.Tip n x i y) (hn : G.Near n y z) (hdm : n ≤ 4)
    (hg : Good (j::l₁)) (hl : (j::l₁).length ≤ 6) (he : walk G.step x (j::l₁) = z)
    (hd : 2 < (j::l₁).length) : i = j := by
  simp only [List.length_cons] at hl hd
  by_contra hij
  rcases ht with ⟨ht,rfl⟩|⟨k,hk,rfl⟩
  · have hs := hn.min (l₁:=i::j::l₁) (by omega) (by simp only [List.length_cons];omega)
      (by rw [Good];exact ⟨hij,hg⟩) (by rw [walk,G.turn];exact he)
    simp only [List.length_cons] at hs
    omega
  · have hs := hn.min (l₁:=k::i::j::l₁) (by omega) (by simp only [List.length_cons];omega)
      (by rw [Good,Good];exact ⟨hk.symm,hij,hg⟩) (by rw [walk,G.turn,walk,G.turn];exact he)
    simp only [List.length_cons] at hs
    omega

theorem tips {r : Z} (hi : G.Tip n r i x) (hj : G.Tip n r j y) (hne : i ≠ j)
    (hx : G.Near n x z) (hy : G.Near n y z) (hdm : n ≤ 4) : G.Near 2 r z := by
  obtain ⟨l,hg,hl,he⟩ := (hi.six hx hdm).good
  refine ⟨l,?_,he⟩
  by_contra! hd
  cases l with
  | nil => simp at hd
  | cons k l => exact hne ((hi.first hx hdm hg hl he hd).trans (hj.first hy hdm hg hl he hd).symm)

end
end EightCycle.Base.Frame
