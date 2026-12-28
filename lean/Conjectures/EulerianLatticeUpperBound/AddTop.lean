import Conjectures.EulerianLatticeUpperBound.Basic
import Mathlib.Algebra.BigOperators.Option

/-!
# Adding a top element

An Eulerian lattice from the poset of its elements different from the top.
-/

namespace EulerianLatticeUpperBound

open Finset

universe u

section

variable {α : Type u} [Fintype α]

lemma sum_withTop (p : WithTop α → Prop) [DecidablePred p] (g : WithTop α → ℤ) :
    ∑ z ∈ univ.filter (fun z => p z), g z = (if p ⊤ then g ⊤ else 0) +
      ∑ z ∈ univ.filter (fun z : α => p (z : WithTop α)), g (z : WithTop α) := by
  rw [sum_filter, sum_filter]
  exact Fintype.sum_option (α := α) (fun z : WithTop α => if p z then g z else 0)

omit [Fintype α] in
/-- The rank function after a top element of rank `R` has been added. -/
def topRk (rank : α → ℕ) (R : ℕ) : WithTop α → ℕ
  | ⊤ => R
  | (x : α) => rank x

omit [Fintype α] in
@[simp] lemma topRk_top (rank : α → ℕ) (R : ℕ) : topRk rank R ⊤ = R := rfl
omit [Fintype α] in
@[simp] lemma topRk_coe (rank : α → ℕ) (R : ℕ) (x : α) : topRk rank R x = rank x := rfl

variable (α) [SemilatticeInf α] [OrderBot α] [DecidableLE α]

/-- Adding a top of rank `R` to a finite meet-semilattice with bottom. -/
noncomputable def EulerianLattice.ofProper (rank : α → ℕ) (R : ℕ) (h0 : rank ⊥ = 0)
    (hs : StrictMono rank) (hR : ∀ x, rank x < R)
    (hgap : ∀ x y, x < y → rank x + 1 < rank y → ∃ z, x < z ∧ z < y)
    (htop : ∀ x, rank x + 1 < R → ∃ z, x < z)
    (hl : ∀ x y, x < y → ∑ z with x ≤ z ∧ z ≤ y, sg (rank z) = 0)
    (hu : ∀ x, ∑ z with x ≤ z, sg (rank z) = -sg R) : EulerianLattice.{u} := by
  classical
  exact EulerianLattice.ofInf (WithTop α) (topRk rank R) (by exact h0)
    (by
      intro x y h
      cases y with
      | top =>
        cases x with
        | top => exact absurd h (lt_irrefl _)
        | coe x => exact hR x
      | coe y =>
        cases x with
        | top => exact absurd h not_top_lt
        | coe x => exact hs (WithTop.coe_lt_coe.1 h))
    (by
      intro x y h hr
      cases x with
      | top => exact absurd h not_top_lt
      | coe x =>
        cases y with
        | top =>
          obtain ⟨z, hz⟩ := htop x hr
          exact ⟨z, WithTop.coe_lt_coe.2 hz, WithTop.coe_lt_top z⟩
        | coe y =>
          obtain ⟨z, hz, hz'⟩ := hgap x y (WithTop.coe_lt_coe.1 h) hr
          exact ⟨z, WithTop.coe_lt_coe.2 hz, WithTop.coe_lt_coe.2 hz'⟩)
    (by
      intro x y h
      cases x with
      | top => exact absurd h not_top_lt
      | coe x =>
        rw [sum_withTop]
        cases y with
        | top =>
          have := hu x
          simp only [le_top, and_self, ite_true, topRk_top, WithTop.coe_le_coe, and_true, topRk_coe]
          rw [this]; ring
        | coe y =>
          have := hl x y (WithTop.coe_lt_coe.1 h)
          simpa using this)

variable (rank : α → ℕ) (R : ℕ) (h0 : rank ⊥ = 0)
    (hs : StrictMono rank) (hR : ∀ x, rank x < R)
    (hgap : ∀ x y, x < y → rank x + 1 < rank y → ∃ z, x < z ∧ z < y)
    (htop : ∀ x, rank x + 1 < R → ∃ z, x < z)
    (hl : ∀ x y, x < y → ∑ z with x ≤ z ∧ z ≤ y, sg (rank z) = 0)
    (hu : ∀ x, ∑ z with x ≤ z, sg (rank z) = -sg R)

lemma EulerianLattice.ofProper_topRank :
    (EulerianLattice.ofProper α rank R h0 hs hR hgap htop hl hu).topRank = R := rfl

lemma EulerianLattice.ofProper_f (i : ℕ) (hi : i + 1 < R) :
    (EulerianLattice.ofProper α rank R h0 hs hR hgap htop hl hu).f i =
      #{x : α | rank x = i + 1} := by
  classical
  have h1 : (EulerianLattice.ofProper α rank R h0 hs hR hgap htop hl hu).f i =
      Nat.card {x : WithTop α // topRk rank R x = i + 1} := rfl
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 := sum_withTop (fun x => topRk rank R x = i + 1) (fun _ => (1 : ℤ))
  rw [ite_eq_right (show ¬topRk rank R ⊤ = i + 1 from hi.ne'), zero_add] at h2
  simp only [sum_const, nsmul_eq_mul, mul_one, topRk_coe] at h2
  exact_mod_cast h2

end

end EulerianLatticeUpperBound
