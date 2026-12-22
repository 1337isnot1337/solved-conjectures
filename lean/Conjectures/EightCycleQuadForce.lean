import Conjectures.EightCycleQuadRoute
import Conjectures.EightCycleQuadCount

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

def forced (R : A → B → Prop) (U : Finset A) (T : Finset B) : Finset (A × B) :=
  (U ×ˢ T).image fun p => (p.1,(Quad.step R p.2 p.1).2)

/-- The test depends just on the two sets and the original graph. -/
def hits (R : A → B → Prop) (m : ℕ) (c : Bool) (U : Finset A) (T : Finset B)
    (w : A × B → Bool) := m ≤ (forced R U T).card ∧ ∀ p ∈ forced R U T, w p = c

variable {S R : A → B → Prop} {m h : ℕ}
    {x : A} {U : Finset A} {T : Finset B} {w : A × B → Bool} {c : Bool}

theorem Closed.hits (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃a b⦄, S a b → keep R c w a b)
    (hu : U ⊆ farSet S x) (ht : T ⊆ links S x) (hm : m ≤ T.card * U.card) :
    hits R m c U T w := by
  have sr : ∀ ⦃a b⦄, S a b → R a b := fun _ _ e => (sub e).1
  constructor
  · unfold forced
    rw [card_image_of_injOn,card_product,mul_comm]
    · exact hm
    · rintro ⟨a,b⟩ hab ⟨z,d⟩ hzd eq
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨_,hd⟩ := mem_product.mp hzd
      have ae : a = z := congrArg Prod.fst eq
      subst z
      exact Prod.ext rfl (g.inj u sr (hu ha) (ht hb) (ht hd) (Prod.mk.inj eq).2)
  · intro p hp
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact (sub (g.last u sr (ht hb) (hu ha))).2

theorem prob_hits [DecidableEq A] [DecidableEq B] (R : A → B → Prop) (m : ℕ)
    (c : Bool) (U : Finset A) (T : Finset B) :
    prob (hits R m c U T) ≤ (1/2:ℝ)^m := by
  by_cases hm : m ≤ (forced R U T).card
  · refine (prob_mono (fun w ew => ew.2)).trans ?_
    rw [force_prob]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  · simp only [hits,hm,false_and,prob,ite_false,avg_const]
    positivity

end
end EightCycle.Quad
