import Conjectures.EightCycleCore

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
/-- Local hypotheses for the incident-edge strengthening. The pivot z is
an anchor. The auxiliary connector may avoid any one left vertex. -/
structure Router (G : SimpleGraph α) (w z : α) (P B S : Finset α) : Prop where
  separate : Disjoint (insert w P) B
  outside : w ∉ P
  span : ∀ ⦃u v⦄, G.Adj u v → u ∈ insert w P ∧ v ∈ B ∨ v ∈ insert w P ∧ u ∈ B
  hub : ∀ ⦃b⦄, b ∈ B → G.Adj w b
  extra : ∀ ⦃u⦄, u ∈ P → ∀ b, ∃ c ∈ B, b ≠ c ∧ G.Adj u c
  anchor : ∀ ⦃u⦄, u ∈ P → ∃ a ∈ S, G.Adj u a
  part : S ⊆ B
  pin : z ∈ S
  pivot : ∀ ⦃a⦄, a ∈ B → a ≠ z → ∀ t, ∃ p ∈ P, p ≠ t ∧ G.Adj p a ∧ G.Adj p z
  link : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b → ∃ p ∈ P, G.Adj p a ∧ G.Adj p b

variable {P : Finset α}

theorem Router.not_hub (r : Router G w z P B S) (hp : p ∈ P) : p ≠ w :=
  fun he => r.outside (he ▸ hp)

theorem Router.distinct (r : Router G w z P B S) (hp : p ∈ insert w P) (hb : b ∈ B) : p ≠ b :=
  fun he => disjoint_left.mp r.separate hp (he.symm ▸ hb)

theorem square (h₁ : G.Adj a b) (h₂ : G.Adj c b) (h₃ : G.Adj c d) (h₄ : G.Adj a d)
    (hac : a ≠ c) (hbd : b ≠ d) : Circuit G a [b,c,d] := by
  refine ⟨by simp [h₁.ne,h₂.ne',h₃.ne,h₄.ne,hac,hbd],by simp,?_⟩
  simp [steps,h₁,h₂.symm,h₃,h₄.symm]

theorem Circuit.join6 {l : List α} (h : Circuit G a l) (hk : (a::l).length ≤ 6)
    (h₁ : Uses a l x u) (h₂ : Uses a l y v) : Joins G 6 x u y v := ⟨a,l,h,hk,h₁,h₂⟩

theorem Circuit.join8 {l : List α} (h : Circuit G a l) (hk : (a::l).length ≤ 8)
    (h₁ : Uses a l x u) (h₂ : Uses a l y v) : Joins G 8 x u y v := ⟨a,l,h,hk,h₁,h₂⟩

end
end EightCycle
