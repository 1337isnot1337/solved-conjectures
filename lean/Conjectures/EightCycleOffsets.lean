import Conjectures.EightCycleNode

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}

def drift (z : Z) (i : C) (u : I) := if P.B.tint z then -P.delta i u else P.delta i u

def advance (z : Z) (i : C) (x : M × M) (u : I) := x + P.drift z i u

def hue (z : Z) (p : (M × M) × (M × M)) := if P.B.tint z then P.paint p.swap else P.paint p

theorem drift_reverse (z : Z) (i : C) (u : I) :
    P.drift (P.B.step i z) i u = -P.drift z i u := by
  have he := P.B.color i z
  unfold drift
  cases h₀ : P.B.tint z <;> cases h₁ : P.B.tint (P.B.step i z) <;> simp_all

theorem hue_reverse (z : Z) (i : C) (x y : M × M) :
    P.hue (P.B.step i z) (y,x) = P.hue z (x,y) := by
  have he := P.B.color i z
  unfold hue
  cases h₀ : P.B.tint z <;> cases h₁ : P.B.tint (P.B.step i z) <;> simp_all

theorem advance_inj (z : Z) (i : C) (x : M × M) : Injective (P.advance z i x) := by
  intro u v he
  have ht : P.drift z i u = P.drift z i v := add_left_cancel he
  apply P.inj i
  unfold drift at ht
  split at ht <;> simpa using ht

theorem advance_reverse (z : Z) (i : C) (x : M × M) (u : I) :
    P.advance (P.B.step i z) i (P.advance z i x u) u = x := by
  simp [advance,P.drift_reverse]

theorem free_at (hg : rectangle_free n P.paint) (z : Z) : rectangle_free n (P.hue z) := by
  unfold hue
  cases P.B.tint z with
  | false => exact hg
  | true =>
    intro A B ha hb c hc
    apply hg B A hb ha c
    rintro ⟨x,y⟩ he
    exact hc (y,x) (mem_product.mpr (mem_product.mp he).symm)

end
end EightCycle.Net
