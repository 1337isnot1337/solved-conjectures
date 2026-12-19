import Conjectures.NonpowerWordCounting

/-! Uniform bounds on orders of a multiset with a bounded number of errors.
Store at most B pairs of a vertex and a corrected value, padding unused slots. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {V A : Type*} {B : ℕ}

def CloseRows (f u : V → A) (B : ℕ) : Prop :=
  ∃ E : Finset V, E.card ≤ B ∧ ∀ v ∉ E, u v = f v

def Records (f u : V → A) (c : Fin B → Option (V × A)) : Prop :=
  (∀ v, u v ≠ f v → ∃ j, c j = some (v, u v)) ∧
    ∀ j v a, c j = some (v, a) → u v = a

theorem closeRows_code {f u : V → A} (h : CloseRows f u B) :
    ∃ c : Fin B → Option (V × A), Records f u c := by
  obtain ⟨E,hE,he⟩ := h
  let e : E ↪ Fin B := (Fintype.equivFin E).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card E ≤ B by simpa only [Fintype.card_coe] using hE))
  let c : Fin B → Option (V × A) := fun j =>
    if h : ∃ v, e v = j then some (h.choose.val, u h.choose.val) else none
  refine ⟨c, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ E := Classical.byContradiction fun hn => hv (he v hn)
    let x : E := ⟨v,hv'⟩
    refine ⟨e x,?_⟩
    have hex : ∃ w, e w = e x := ⟨x,rfl⟩
    simp only [c, dite_eq_left hex, e.injective hex.choose_spec]
    rfl
  · intro j v a hj
    unfold c at hj
    split at hj
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hj)
      exact h1 ▸ h2
    · contradiction

theorem Records.unique {f u u' : V → A} {c : Fin B → Option (V × A)}
    (h : Records f u c) (h' : Records f u' c) : u = u' := by
  funext v
  by_cases hu : u v = f v
  · by_cases hu' : u' v = f v
    · exact hu.trans hu'.symm
    obtain ⟨j,hj⟩ := h'.1 v hu'
    exact h.2 j v _ hj
  obtain ⟨j,hj⟩ := h.1 v hu
  exact (h'.2 j v _ hj).symm

variable [Fintype V] [Fintype A]

theorem closeRows_card (f : V → A) (B : ℕ) :
    Fintype.card {u // CloseRows f u B} ≤ (Fintype.card V * Fintype.card A + 1) ^ B := by
  choose code ok using fun u : {u // CloseRows f u B} => closeRows_code u.property
  have inj : Function.Injective code := by
    intro u v he
    exact Subtype.ext ((ok u).unique (he.symm ▸ ok v))
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_prod] using
    Fintype.card_le_of_injective code inj

/-- A random permutation has exactly card(V)! possible orders. The bound
counts the possible nearby words, then all permutations realizing each one. -/
theorem close_orders_le (f t : V → A) (B : ℕ) :
    Fintype.card {g : Equiv.Perm V // CloseRows f (t ∘ g) B} ≤
      (Fintype.card V * Fintype.card A + 1) ^ B * fiberOrders t := by
  let U := {u // CloseRows f u B}
  let S := {g : Equiv.Perm V // CloseRows f (t ∘ g) B}
  let T := fun u : U => {g : Equiv.Perm V // ∀ v, t (g v) = u.val v}
  let pack : S → Σ u : U, T u := fun g => ⟨⟨t ∘ g.val, g.property⟩, g.val, fun _ => rfl⟩
  have inj : Function.Injective pack := by
    intro g h he
    exact Subtype.ext (congrArg (fun z : Σ u : U, T u => z.2.val) he)
  refine (Fintype.card_le_of_injective pack inj).trans ?_
  rw [Fintype.card_sigma]
  refine (sum_le_sum (fun (u : U) _ => exact_orders_le u.val t)).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (closeRows_card f B)

end
end FerayNonpower
