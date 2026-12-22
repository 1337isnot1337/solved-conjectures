import Conjectures.CoverProductCompetition
import Conjectures.CoverProductRemainders
import Conjectures.CoverProductEleven
import Conjectures.CoverProductNine

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

def Special (n k q d r : ℕ) : Prop :=
  d+1 = r ∨ q = 1 ∧ ((n = 7 ∧ k = 3) ∨ (n = 11 ∧ k = 5) ∨
    (n = 13 ∧ k = 6) ∨ (n = 15 ∧ k = 7))

instance (n k q d r) : Decidable (Special n k q d r) := by unfold Special; infer_instance

theorem Bad.first_cases (g : Bad V E r 1 d 1) (hk : k+r = V.card)
    (h : Competitive k 1 r) : Special V.card k 1 d r := by
  have h₀ := g.order
  have h₁ := g.large
  have h₂ := g.residue
  have h₃ := g.small
  have h₄ := h.small h₁
  have hh := g.blocks
  have h₅ := hh.large (by omega)
  have h₆ := hh.ceiling
  by_cases hd : d = 3
  · subst d
    by_cases hv : V.card = 9
    · exact (hh.nine hv).elim
    exact Or.inl (by omega)
  unfold Special
  omega

theorem Bad.other_cases (g : Bad V E r q d 1) (hk : k+r = V.card)
    (h : Competitive k q r) (hq : 2 ≤ q) : d+1 = r := by
  have hr := g.large
  have hn := g.order
  have hd := g.residue
  have hl := g.small
  have hu := h.nine hr hq (hk.trans hn) hd
  obtain ⟨R,M,f⟩ := g.reduce hq
  by_contra hne
  by_cases h₁ : d = 1
  · subst d
    apply f.code _ hu
    apply f.peel (by decide : 1 ≤ 1)
    intro S N u
    have := u.blocks.ceiling
    have := u.order
    omega
  by_cases h₂ : d = 2 ∧ r = 4
  · obtain ⟨rfl,rfl⟩ := h₂
    exact f.eleven
  have hm : d = 2 ∨ d = 3 ∧ r = 5 := by
    by_cases h' : d = 2
    · exact .inl h'
    have := h.five hr hq (hk.trans hn) (by omega)
    omega
  apply f.not_full (by omega)
  apply f.peel (by decide : 1 ≤ 1)
  intro S N u
  have hh := u.blocks.ceiling
  have ho := u.order
  rcases hm with he|⟨he,he'⟩
  · omega
  subst d r
  exact u.blocks.nine (by omega)

theorem Bad.critical (g : Bad V E r q d 1) (hk : k+r = V.card)
    (h : Competitive k q r) : Special V.card k q d r := by
  by_cases hq : q = 1
  · subst q
    exact g.first_cases hk h
  exact .inl (g.other_cases hk h (by have := g.pos;omega))

end
end CoverProduct
