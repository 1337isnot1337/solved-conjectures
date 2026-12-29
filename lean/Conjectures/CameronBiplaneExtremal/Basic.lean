import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith

/-!
# Block systems for Cameron's biplane problem

`IsSystem lam 𝓑` says that the set `𝓑` of subsets of `α` satisfies conditions (a) and (b) of the
written theorem: two different blocks meet in at most `lam` points and two different points lie
together in at least `lam` blocks. `IsFamily` is the same for an indexed family, in which equal
blocks may occur and are counted separately. `minBlocks` and `minBlocksMulti` are the two least
numbers of blocks on `n` points.

The file also has Cameron's lower bound: if `lam ≥ 2` and there are at least two points, then there
are at least as many blocks as points.
-/

namespace CameronBiplaneExtremal

variable {α ι : Type*} [DecidableEq α]

/-- A set `𝓑` of distinct blocks with (a) pairwise intersections of size at most `lam`, and
(b) every pair of different points in at least `lam` blocks. -/
structure IsSystem (lam : ℕ) (𝓑 : Finset (Finset α)) : Prop where
  inter_le : ∀ A ∈ 𝓑, ∀ B ∈ 𝓑, A ≠ B → (A ∩ B).card ≤ lam
  le_cover : ∀ x y : α, x ≠ y → lam ≤ (𝓑.filter fun B => x ∈ B ∧ y ∈ B).card

/-- The same conditions for an indexed family of blocks; equal blocks are counted separately. -/
structure IsFamily [Fintype ι] (lam : ℕ) (B : ι → Finset α) : Prop where
  inter_le : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ lam
  le_cover : ∀ x y : α, x ≠ y → lam ≤ (Finset.univ.filter fun i => x ∈ B i ∧ y ∈ B i).card

/-- The least number of distinct blocks on `n` points. -/
noncomputable def minBlocks (lam n : ℕ) : ℕ :=
  sInf {m | ∃ 𝓑 : Finset (Finset (Fin n)), 𝓑.card = m ∧ IsSystem lam 𝓑}

/-- The least number of blocks on `n` points if repeated blocks are allowed. -/
noncomputable def minBlocksMulti (lam n : ℕ) : ℕ :=
  sInf {m | ∃ B : Fin m → Finset (Fin n), IsFamily lam B}

/-- A set of blocks is a system if and only if it is a family indexed by itself. -/
lemma isFamily_coe_iff {lam : ℕ} {𝓑 : Finset (Finset α)} :
    IsFamily lam (fun B : 𝓑 => (B : Finset α)) ↔ IsSystem lam 𝓑 := by
  have key : ∀ x y : α, (𝓑.filter fun B => x ∈ B ∧ y ∈ B).card
      = (Finset.univ.filter fun B : 𝓑 => x ∈ (B : Finset α) ∧ y ∈ (B : Finset α)).card := by
    intro x y
    refine (Finset.card_bij (fun (B : 𝓑) _ => (B : Finset α)) ?_ ?_ ?_).symm
    · intro B hB
      simpa using hB
    · intro B _ B' _ h
      exact Subtype.ext h
    · intro B hB
      rw [Finset.mem_filter] at hB
      exact ⟨⟨B, hB.1⟩, by simpa using hB.2, rfl⟩
  constructor
  · intro h
    exact ⟨fun A hA B hB hne => h.inter_le ⟨A, hA⟩ ⟨B, hB⟩ fun e => hne (congrArg Subtype.val e),
      fun x y hxy => (h.le_cover x y hxy).trans_eq (key x y).symm⟩
  · intro h
    exact ⟨fun i j hij => h.inter_le i i.2 j j.2 fun e => hij (Subtype.ext e),
      fun x y hxy => (h.le_cover x y hxy).trans_eq (key x y)⟩

lemma IsFamily.comp_equiv {κ : Type*} [Fintype ι] [Fintype κ] {lam : ℕ} {B : ι → Finset α}
    (h : IsFamily lam B) (e : κ ≃ ι) : IsFamily lam (B ∘ e) where
  inter_le i j hij := h.inter_le _ _ (e.injective.ne hij)
  le_cover x y hxy := by
    refine (h.le_cover x y hxy).trans_eq (Finset.card_equiv e (by simp)).symm

/-- Counting quadruples of two different points and two different blocks, both ordered. -/
lemma double_count [Fintype α] [Fintype ι] [DecidableEq ι] (B : ι → Finset α) :
    ∑ p ∈ (Finset.univ : Finset α).offDiag,
        ((Finset.univ.filter fun i => p.1 ∈ B i ∧ p.2 ∈ B i).offDiag).card
      = ∑ e ∈ (Finset.univ : Finset ι).offDiag, ((B e.1 ∩ B e.2).offDiag).card := by
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset α).offDiag) (t := (Finset.univ : Finset ι).offDiag)
    (fun p e => (p.1 ∈ B e.1 ∧ p.2 ∈ B e.1) ∧ p.1 ∈ B e.2 ∧ p.2 ∈ B e.2)
  convert h1 using 3 with p hp e he
  · ext e; simp [Finset.bipartiteAbove]; tauto
  · ext p; simp [Finset.bipartiteBelow]; tauto

/-- `c ↦ c² - c` is monotone. -/
lemma mul_self_sub_mono {a b : ℕ} (h : a ≤ b) : a * a - a ≤ b * b - b := by
  rw [← Nat.mul_sub_one, ← Nat.mul_sub_one]
  exact Nat.mul_le_mul h (by omega)

variable [Fintype α] [Fintype ι] [DecidableEq ι] {lam : ℕ} {B : ι → Finset α}

omit [DecidableEq ι] in
lemma IsFamily.pair_le (h : IsFamily lam B) : ∀ p ∈ (Finset.univ : Finset α).offDiag,
    lam * lam - lam ≤ ((Finset.univ.filter fun i => p.1 ∈ B i ∧ p.2 ∈ B i).offDiag).card := by
  intro p hp
  rw [Finset.offDiag_card]
  exact mul_self_sub_mono (h.le_cover p.1 p.2 (Finset.mem_offDiag.1 hp).2.2)

omit [Fintype α] [DecidableEq ι] in
lemma IsFamily.block_le (h : IsFamily lam B) : ∀ e ∈ (Finset.univ : Finset ι).offDiag,
    ((B e.1 ∩ B e.2).offDiag).card ≤ lam * lam - lam := by
  intro e he
  rw [Finset.offDiag_card]
  exact mul_self_sub_mono (h.inter_le e.1 e.2 (Finset.mem_offDiag.1 he).2.2)

/-- **Cameron's lower bound**, for families in which blocks may be repeated. There must be at least
two points: on one point the empty family satisfies both conditions. -/
theorem IsFamily.card_le (hlam : 2 ≤ lam) (hα : 2 ≤ Fintype.card α) (h : IsFamily lam B) :
    Fintype.card α ≤ Fintype.card ι := by
  have hlow := Finset.card_nsmul_le_sum _ _ _ h.pair_le
  have hup := Finset.sum_le_card_nsmul _ _ _ h.block_le
  rw [smul_eq_mul] at hlow hup
  have hpos : 0 < lam * lam - lam := by
    rw [← Nat.mul_sub_one]; exact Nat.mul_pos (by omega) (by omega)
  have := Nat.le_of_mul_le_mul_right (hlow.trans ((double_count B).trans_le hup)) hpos
  rw [Finset.offDiag_card, Finset.offDiag_card, Finset.card_univ, Finset.card_univ,
    ← Nat.mul_sub_one, ← Nat.mul_sub_one] at this
  by_contra! hlt
  have : Fintype.card ι * (Fintype.card ι - 1) < Fintype.card α * (Fintype.card α - 1) := by
    calc _ ≤ Fintype.card ι * (Fintype.card α - 1) := Nat.mul_le_mul_left _ (by omega)
      _ < _ := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  omega

end CameronBiplaneExtremal
