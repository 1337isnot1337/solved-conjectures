module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTally.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsProfile

/-! The same product rule controls conditional degrees and loops, with
arbitrary separate predicates on the two labels in each position. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section
namespace Erdos66.Digit.Labeled

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Weighted enumeration by actual ordered digit pairs equals weighted
enumeration by the table of label multiplicities. -/
theorem weighted_entries {R : Type*} [CommSemiring R]
    (A : Labeled α β) (t : ℕ) (h e : Bool) (w : α → β → R) :
    (∑ u, ∑ v, w u v * (A.entry t h e u v : R)) =
      ∑ p ∈ A.pairs t h e, w (A.l p.1) (A.r p.2) := by
  have H : (∑ z : α × β, ∑ p ∈ A.pairs t h e with (A.l p.1, A.r p.2) = z, w z.1 z.2) =
      ∑ p ∈ A.pairs t h e, w (A.l p.1) (A.r p.2) := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ by simp
  rw [Fintype.sum_prod_type] at H
  rw [← H]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [entry_eq, sum_const, nsmul_eq_mul, mul_comm]

def rowTally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :=
  ∑ u, ∑ v, if P u v then A.entry t h e u v else 0

def tally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h : Bool) :=
  ∑ e, A.rowTally P t h e

theorem rowTally_card (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e = #((A.pairs t h e).filter (fun p ↦ P (A.l p.1) (A.r p.2))) := by
  have H := A.weighted_entries t h e (fun u v ↦ if P u v then (1 : ℕ) else 0)
  simpa only [rowTally, ite_mul, one_mul, zero_mul, Nat.cast_id, sum_boole] using H

theorem rowTally_le (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e ≤ #(A.pairs t h e) := by
  rw [rowTally_card]
  exact card_filter_le _ _

theorem tally_le (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h : Bool) :
    A.tally P t h ≤ A.cyclic t h :=
  sum_le_sum fun e _ ↦ rowTally_le A P t h e

theorem rowTally_tally (A : Labeled α β) (P : α → β → Prop) (t : ℕ) (h e : Bool) :
    A.rowTally P t h e ≤ A.tally P t h := by
  unfold tally
  rw [Fintype.sum_bool]
  cases e <;> omega

theorem rowTally_join (A : Labeled α β) (B : Labeled γ δ) (P : α → β → Prop)
    (Q : γ → δ → Prop) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    (A.join B).rowTally (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (t+A.q*s) h e =
      ∑ z, A.rowTally P t h z * B.rowTally Q s z e := by
  have H (p : α × γ) (r : β × δ) :
      (@ite ℕ (P p.1 r.1 ∧ Q p.2 r.2) (Classical.propDecidable _)
        ((A.join B).entry (t + A.q*s) h e p r) 0) =
        ∑ z, ((if P p.1 r.1 then A.entry t h z p.1 r.1 else 0) *
          (if Q p.2 r.2 then B.entry s z e p.2 r.2 else 0)) := by
    rw [A.entry_join B ht]
    by_cases hp : P p.1 r.1 <;> by_cases hr : Q p.2 r.2 <;> simp [hp, hr, compose]
  unfold rowTally
  simp_rw [H, sum_comm (s := (univ : Finset (β × δ))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦
    sum_pairs_product (fun u v ↦ if P u v then A.entry t h z u v else 0)
      (fun w r ↦ if Q w r then B.entry s z e w r else 0)

theorem tally_join (A : Labeled α β) (B : Labeled γ δ) (P : α → β → Prop)
    (Q : γ → δ → Prop) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).tally (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (t+A.q*s) h =
      ∑ z, A.rowTally P t h z * B.tally Q s z := by
  unfold tally
  simp_rw [A.rowTally_join B P Q ht, mul_sum]
  rw [sum_comm]

def LocalBound (A : Labeled α β) (P : α → β → Prop) (M : ℝ) : Prop :=
  ∀ t < A.q, ∀ h, (A.tally P t h : ℝ) ≤ M

theorem LocalBound.join {A : Labeled α β} {B : Labeled γ δ} {P : α → β → Prop}
    {Q : γ → δ → Prop} {M N : ℝ}
    (ha : A.LocalBound P M) (hb : B.LocalBound Q N) :
    (A.join B).LocalBound (fun u v ↦ P u.1 v.1 ∧ Q u.2 v.2) (M*N) := by
  intro k hk h
  have ht := Nat.mod_lt k A.pos
  have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hk)
  have hN := (Nat.cast_nonneg (α := ℝ) _).trans (hb _ hs false)
  have H := A.tally_join B P Q ht (k/A.q) h
  rw [Nat.mod_add_div] at H
  rw [H, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha _ ht h) hN)
  rw [tally, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun z _ ↦ ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hb _ hs z) (Nat.cast_nonneg _)

/-- Per output state, the equal-value condition leaves at most one
ordered pair. There may be a different one for the other output bit. -/
theorem bound_diagonal (A : Labeled α β) (P : α → β → Prop)
    (he : ∀ x ∈ A.left, ∀ y ∈ A.right, P (A.l x) (A.r y) → x = y) :
    A.LocalBound P 2 := by
  intro t _ h
  have H (e : Bool) : A.rowTally P t h e ≤ 1 := by
    rw [rowTally_card, card_le_one]
    rintro ⟨x,y⟩ hp ⟨z,w⟩ hp'
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    obtain ⟨hp', hzw⟩ := mem_filter.mp hp'
    obtain ⟨⟨hx, hy⟩, hs⟩ := Block.mem_pairs.mp hp
    obtain ⟨⟨hz, hw⟩, hs'⟩ := Block.mem_pairs.mp hp'
    have h₁ := he _ hx _ hy hxy
    have h₂ := he _ hz _ hw hzw
    exact Prod.ext (by omega) (by omega)
  rw [tally, Fintype.sum_bool]
  exact_mod_cast (show A.rowTally P t h true + A.rowTally P t h false ≤ 2 from
    Nat.add_le_add (H true) (H false))

theorem bound_unique (A : Labeled α β) (P : α → β → Prop)
    (hu : ∀ x ∈ A.left, ∀ y ∈ A.right, ∀ z ∈ A.left, ∀ w ∈ A.right,
      P (A.l x) (A.r y) → P (A.l z) (A.r w) → x = z ∨ y = w) :
    A.LocalBound P 1 := by
  intro t _ h
  let S := fun e ↦ (A.pairs t h e).filter (fun p ↦ P (A.l p.1) (A.r p.2))
  have H {e e' : Bool} {p p' : ℕ × ℕ} (hp : p ∈ S e) (hp' : p' ∈ S e') :
      p = p' ∧ e = e' := by
    obtain ⟨hp, hxy⟩ := mem_filter.mp hp
    obtain ⟨hp', hzw⟩ := mem_filter.mp hp'
    obtain ⟨⟨hx, hy⟩, hs⟩ := Block.mem_pairs.mp hp
    obtain ⟨⟨hz, hw⟩, hs'⟩ := Block.mem_pairs.mp hp'
    rcases hu _ hx _ hy _ hz _ hw hxy hzw with h₁ | h₂
    · rw [h₁] at hs
      have H := free_unique (A.right_lt _ hy) (A.right_lt _ hw) hs hs'
      exact ⟨Prod.ext h₁ H.1, H.2⟩
    · rw [Nat.add_comm p.1, h₂] at hs
      rw [Nat.add_comm p'.1] at hs'
      have H := free_unique (A.left_lt _ hx) (A.left_lt _ hz) hs hs'
      exact ⟨Prod.ext H.1 h₂, H.2⟩
  have hd : Disjoint (S true) (S false) := by
    rw [disjoint_left]
    intro p hp hp'
    cases (H hp hp').2
  have hc : #(S true ∪ S false) ≤ 1 := by
    rw [card_le_one]
    intro p hp p' hp'
    rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hp' with hp' | hp' <;>
      exact (H hp hp').1
  rw [card_union_of_disjoint hd] at hc
  rw [tally, Fintype.sum_bool, rowTally_card, rowTally_card]
  exact_mod_cast hc

theorem bound_left (A : Labeled α β) (hi : Set.InjOn A.l A.left) (u : α) :
    A.LocalBound (fun x _ ↦ x = u) 1 :=
  A.bound_unique _ fun _ hx _ _ _ hz _ _ h₁ h₂ ↦ Or.inl (hi hx hz (h₁.trans h₂.symm))

theorem bound_right (A : Labeled α β) (hi : Set.InjOn A.r A.right) (v : β) :
    A.LocalBound (fun _ y ↦ y = v) 1 :=
  A.bound_unique _ fun _ _ _ hy _ _ _ hw h₁ h₂ ↦ Or.inr (hi hy hw (h₁.trans h₂.symm))

theorem bound_of_cyclic (A : Labeled α β) (P : α → β → Prop) {M : ℝ}
    (hb : ∀ t < A.q, ∀ h, (A.cyclic t h : ℝ) ≤ M) : A.LocalBound P M := by
  intro t ht h
  exact (Nat.cast_le.mpr (A.tally_le P t h)).trans (hb t ht h)

end Erdos66.Digit.Labeled
