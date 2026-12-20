import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {A : Finset ι} {B : ι → Finset Ω} {N : ι → Finset ι}

def vol {α : Type} (S : Finset α) : ℝ := S.card

theorem vol_nonneg {α : Type} (S : Finset α) : 0 ≤ vol S := Nat.cast_nonneg _

theorem vol_pos {α : Type} {S : Finset α} : 0 < vol S ↔ S.Nonempty := by
  rw [vol,Nat.cast_pos,card_pos]

theorem vol_mono {α : Type} {S T : Finset α} (h : S ⊆ T) : vol S ≤ vol T :=
  Nat.cast_le.mpr (card_le_card h)

theorem vol_union {α : Type} {S T : Finset α} [DecidableEq α] :
    vol (S ∪ T) ≤ vol S + vol T := by
  simpa [vol] using Nat.cast_le (α:=ℝ) |>.mpr (card_union_le S T)

theorem vol_cover {α β : Type} [DecidableEq α] {S : Finset α} {T : Finset β}
    {f : β → Finset α} (h : S ⊆ T.biUnion f) :
    vol S ≤ ∑ i ∈ T, vol (f i) := by
  unfold vol
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)

def avoid (B : ι → Finset Ω) (A : Finset ι) : Finset Ω :=
  univ.filter fun σ => ∀ i ∈ A, σ ∉ B i

omit [DecidableEq ι] in
theorem mem_avoid {σ : Ω} : σ ∈ avoid B A ↔ ∀ i ∈ A, σ ∉ B i :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- Lopsided events with a bound on the sum of neighboring event sizes.
Each event counts among its own neighbors. -/
structure Rare (A : Finset ι) (B : ι → Finset Ω) (N : ι → Finset ι) : Prop where
  self : ∀ i ∈ A, i ∈ N i
  small : ∀ i ∈ A, 4 * (∑ j ∈ N i, vol (B j)) ≤ Fintype.card Ω
  remote : ∀ i ∈ A, ∀ S ⊆ A, Disjoint S (N i) →
    vol (B i ∩ avoid B S) * Fintype.card Ω ≤ vol (B i) * vol (avoid B S)
end
end ABSS.Part
