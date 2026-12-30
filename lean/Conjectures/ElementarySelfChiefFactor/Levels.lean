import Mathlib.Data.Finsupp.Encodable
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.PiLex

/-!
# The self-similar set of levels

For a countable linear order `Λ` and `a ∈ Λ`, `Lvl Λ a` is the set `𝕃` of the sequences `l₀, l₁, …` in `Λ`
with `l k = a` for all but finitely many `k`, with the lexicographic order.  Adding a first term gives an
order isomorphism `consIso` from `Λ × 𝕃` with the lexicographic order onto `𝕃`.
-/

namespace ElementarySelfChiefFactor

open Filter

/-- The sequences in `Λ` that are eventually equal to `a`, with the lexicographic order. -/
def Lvl (Λ : Type*) (a : Λ) : Type _ := {l : Lex (ℕ → Λ) // ∀ᶠ k in cofinite, ofLex l k = a}

variable {Λ : Type*} {a : Λ}

noncomputable instance [LinearOrder Λ] : LinearOrder (Lvl Λ a) :=
  inferInstanceAs (LinearOrder {l : Lex (ℕ → Λ) // ∀ᶠ k in cofinite, ofLex l k = a})

instance : Nonempty (Lvl Λ a) := ⟨⟨toLex fun _ => a, .of_forall fun _ => rfl⟩⟩

instance [Countable Λ] : Countable (Lvl Λ a) := by
  classical
  let _ : Zero Λ := ⟨a⟩
  let f : Lvl Λ a → (ℕ →₀ Λ) := fun l => ⟨Set.Finite.toFinset l.2, ofLex l.1, fun k => by simp; rfl⟩
  exact Function.Injective.countable (f := f) fun l m h =>
    Subtype.ext (congrArg (fun g : ℕ →₀ Λ => toLex (g : ℕ → Λ)) h)

theorem Lvl.lt_iff [LinearOrder Λ] {l m : Lvl Λ a} :
    l < m ↔ ∃ i, (∀ j < i, ofLex l.1 j = ofLex m.1 j) ∧ ofLex l.1 i < ofLex m.1 i := Iff.rfl

/-- The sequence `b, l₀, l₁, …`. -/
def Lvl.cons (b : Λ) (l : Lvl Λ a) : Lvl Λ a :=
  ⟨toLex fun k => Nat.casesOn k b fun k => ofLex l.1 k, by
    have h : {k | ofLex l.1 k ≠ a}.Finite := l.2
    refine ((h.image Nat.succ).insert 0).subset fun k hk => ?_
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨k, hk, rfl⟩⟩

/-- The sequence `l₁, l₂, …`. -/
def Lvl.tail (l : Lvl Λ a) : Lvl Λ a :=
  ⟨toLex fun k => ofLex l.1 (k + 1), (show {k | ofLex l.1 k ≠ a}.Finite from l.2).preimage
    (Nat.succ_injective.injOn)⟩

theorem Lvl.cons_lt_cons [LinearOrder Λ] {b d : Λ} {l m : Lvl Λ a} :
    Lvl.cons b l < Lvl.cons d m ↔ b < d ∨ b = d ∧ l < m := by
  rw [Lvl.lt_iff, Lvl.lt_iff]
  constructor
  · rintro ⟨i, hi, hi'⟩
    cases i with
    | zero => exact .inl hi'
    | succ i =>
      exact .inr ⟨hi 0 i.succ_pos, i, fun j hj => hi (j + 1) (Nat.succ_lt_succ hj), hi'⟩
  · rintro (h | ⟨h, i, hi, hi'⟩)
    · exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), h⟩
    · refine ⟨i + 1, fun j hj => ?_, hi'⟩
      cases j with
      | zero => exact h
      | succ j => exact hi j (Nat.lt_of_succ_lt_succ hj)

/-- `𝕃` is the ordered sum of the copies `b 𝕃` of `𝕃`, `b ∈ Λ`. -/
noncomputable def consIso (Λ : Type*) [LinearOrder Λ] (a : Λ) : Λ ×ₗ Lvl Λ a ≃o Lvl Λ a :=
  StrictMono.orderIsoOfSurjective (fun p => Lvl.cons (ofLex p).1 (ofLex p).2)
    (fun _ _ h => Lvl.cons_lt_cons.2 (Prod.Lex.lt_iff.1 h))
    fun l => ⟨toLex (ofLex l.1 0, l.tail), Subtype.ext (congrArg toLex (funext fun k => by
      cases k <;> rfl))⟩

end ElementarySelfChiefFactor
