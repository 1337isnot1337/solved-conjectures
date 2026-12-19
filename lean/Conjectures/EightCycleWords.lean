import Conjectures.EightCycleEvents

namespace EightCycle.Base
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}

def Good : List C → Prop
  | [] => True
  | [_] => True
  | i::j::l => i ≠ j ∧ Good (j::l)

theorem Good.tail (h : Good (i::l₁)) : Good l₁ := by
  cases l₁ with
  | nil => trivial
  | cons _ _ => exact (Good.eq_3 .. ▸ h : _ ∧ _).2

def walk (s : C → Z → Z) (x : Z) : List C → Z
  | [] => x
  | i::l => walk s (s i x) l

structure Frame (C Z : Type*) where
  step : C → Z → Z
  turn : ∀ i, Involutive (step i)
  tint : Z → Bool
  color : ∀ i x, tint (step i x) ≠ tint x
  unique : ∀ x a b, a.length ≤ 8 → b.length ≤ 8 → Good a → Good b →
    walk step x a = walk step x b → a = b

namespace Frame

variable (G : Frame C Z)

theorem step_inj (x : Z) : Injective (fun i => G.step i x) := by
  intro i j h
  have he := G.unique x [i] [j] (by simp) (by simp) (by simp [Good]) (by simp [Good]) h
  exact (List.cons.inj he).1

theorem reduce (x : Z) (a : List C) :
    ∃ b, Good b ∧ walk G.step x a = walk G.step x b ∧
      (a=b ∨ b.length < a.length) := by
  induction a generalizing x with
  | nil => exact ⟨[],trivial,rfl,Or.inl rfl⟩
  | cons i a ih =>
    obtain ⟨b,hb,he,ht⟩ := ih (G.step i x)
    by_cases h : Good (i::b)
    · refine ⟨i::b,h,he,?_⟩
      rcases ht with rfl|ht
      · exact Or.inl rfl
      · exact Or.inr (Nat.succ_lt_succ ht)
    cases b with
    | nil => exact (h (by simp [Good])).elim
    | cons j b =>
      have hi : i = j := by by_contra hn; exact h (by rw [Good];exact ⟨hn,hb⟩)
      subst j
      refine ⟨b,hb.tail,?_,?_⟩
      · rw [walk,he,walk,G.turn i x]
      · simp only [List.length_cons] at *
        right
        rcases ht with rfl|ht
        · simp only [List.length_cons];omega
        · omega

theorem shortest (ha : l₁.length ≤ 8) (hb : l₂.length ≤ 8) (hg : Good l₁)
    (he : walk G.step x l₁ = walk G.step x l₂) : l₁=l₂ ∨ l₁.length < l₂.length := by
  obtain ⟨b,hb',he',ht⟩ := G.reduce x l₂
  have hc : b.length ≤ 8 := by rcases ht with rfl|ht <;> omega
  have hh := G.unique x l₁ b ha hc hg hb' (he.trans he')
  rw [hh]
  exact ht.imp_left Eq.symm

end Frame

end
end EightCycle.Base
