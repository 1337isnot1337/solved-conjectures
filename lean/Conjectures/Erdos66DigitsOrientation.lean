module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsOrientation.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsMaps

/-! Restoring order and separating the single equal-column test. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def selfIndices (L : Finset ℕ) (s : ℕ) :=
  ((univ : Finset Bool) ×ˢ L).filter (fun p ↦ p.2+p.2+p.1.toNat = s)

theorem mem_selfIndices {L : Finset ℕ} {s : ℕ} {p : Bool × ℕ} :
    p ∈ selfIndices L s ↔ p.2 ∈ L ∧ p.2+p.2+p.1.toNat = s := by
  simp [selfIndices]

theorem selfIndices_card (L : Finset ℕ) (s : ℕ) : #(selfIndices L s) ≤ 1 := by
  rw [card_le_one]
  intro p hp p' hp'
  have H := self_unique (mem_selfIndices.mp hp).2 (mem_selfIndices.mp hp').2
  exact Prod.ext H.2 H.1

namespace Block

def orderedPart (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) (f g : ℕ → ℝ) :=
  ∑ i ∈ indices L R (n/A.q) e, A.component (n%A.q) e i.1 i.2 f g

def equalPart (A : Block) (L : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ selfIndices L (n/A.q), A.component (n%A.q) p.1 p.2 p.2 f g

def term (A : Block) (n : ℕ) (e : Bool) (a b : ℕ) (f g : ℕ → ℝ) :=
  if a+b+e.toNat = n/A.q then A.component (n%A.q) e a b f g else 0

theorem conv_terms (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, ∑ a ∈ L, ∑ b ∈ R, A.term n e a b f g := by
  have H := A.conv_carries L R f g (Nat.mod_lt n A.pos) (n/A.q)
  rw [Nat.mod_add_div] at H
  rw [H, sum_comm (s := (univ : Finset Bool))]
  simp_rw [sum_comm (s := (univ : Finset Bool)) (t := R)]
  rfl

theorem ordered_terms (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) (f g : ℕ → ℝ) :
    A.orderedPart L R n e f g =
      ∑ a ∈ L, ∑ b ∈ R, if a < b then A.term n e a b f g else 0 := by
  rw [orderedPart, indices, sum_filter, sum_product]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases h : a < b <;> simp [h, term]

theorem equal_terms (A : Block) (L : Finset ℕ) (n : ℕ) (f g : ℕ → ℝ) :
    A.equalPart L n f g = ∑ e, ∑ a ∈ L, ∑ b ∈ L,
      if a = b then A.term n e a b f g else 0 := by
  rw [equalPart, selfIndices, sum_filter, sum_product]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun a ha ↦ ?_
  simp [ha, term]

theorem term_nonneg (A : Block) (n : ℕ) (e : Bool) (a b : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ A.term n e a b f g := by
  unfold term
  split
  · exact sum_nonneg fun p _ ↦ mul_nonneg (hf _) (hg _)
  · exact le_rfl

theorem orderedPart_le (A : Block) (L R : Finset ℕ) (n : ℕ) (e : Bool) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    A.orderedPart L R n e f g ≤ conv (masked A.q A.left L f) (masked A.q A.right R g) n := by
  rw [conv_terms, ordered_terms]
  refine le_trans ?_ (single_le_sum (f := fun z ↦ ∑ a ∈ L, ∑ b ∈ R, A.term n z a b f g)
    (fun z _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ A.term_nonneg n z a b hf hg)
    (mem_univ e))
  exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ by
    split
    · exact le_rfl
    · exact A.term_nonneg n e a b hf hg

theorem conv_cross (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ)
    (h : ∀ a ∈ L, ∀ b ∈ R, a < b) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, A.orderedPart L R n e f g := by
  rw [conv_terms]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [ordered_terms]
  exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ (ite_eq_left (h a ha b hb)).symm

theorem component_comm {A : Block} (hA : A.left = A.right) (t : ℕ) (e : Bool)
    (a b : ℕ) (f : ℕ → ℝ) :
    A.component t e a b f f = A.component t e b a f f := by
  have H (p : ℕ × ℕ) (hp : p ∈ A.pairs t false e) : p.swap ∈ A.pairs t false e := by
    rw [mem_pairs, hA] at hp ⊢
    exact ⟨⟨hp.1.2,hp.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm p.2]; exact hp.2⟩
  refine sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) H H (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  exact fun _ _ ↦ mul_comm _ _

theorem term_comm {A : Block} (hA : A.left = A.right) (n : ℕ) (e : Bool)
    (a b : ℕ) (f : ℕ → ℝ) :
    A.term n e a b f f = A.term n e b a f f := by
  rw [term, term, Nat.add_comm a b, component_comm hA _ _ a b]

theorem conv_self {A : Block} (hA : A.left = A.right) (L : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right L f) n =
      2 * (∑ e, A.orderedPart L L n e f f) + A.equalPart L n f f := by
  have H (e : Bool) :
      (∑ a ∈ L, ∑ b ∈ L, if b < a then A.term n e a b f f else 0) =
        A.orderedPart L L n e f f := by
    rw [sum_comm, ordered_terms]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by rw [term_comm hA _ _ a b]
  rw [conv_terms, equal_terms, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [two_mul]
  conv_rhs =>
    lhs
    lhs
    rw [← H e]
  rw [ordered_terms, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy b a with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne']
  · simp [h]
  · simp [h, not_lt.mpr h.le, h.ne]

end Block

namespace ColumnMaps

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {f g : ℕ → ℝ} {C : Finset V}

theorem Encodes.productMean (h : B.Encodes A L R p f g) (n : ℕ) (e : Bool) :
    (B.test A L R e n).productMean p (B.test A L R e n).weight =
      A.orderedPart L R n e f g := by
  rw [B.test_mean]
  refine sum_congr rfl fun i hi ↦ ?_
  exact h.component (mem_indices.mp hi).1.1 (mem_indices.mp hi).1.2 _ _

theorem Encodes.raw (h : B.Encodes A L R (selected C) f g) (n : ℕ) (e : Bool) :
    (B.test A L R e n).raw C = A.orderedPart L R n e f g := by
  rw [B.raw_selected, h.productMean]

theorem Encodes.cross (h : B.Encodes A L R p f g)
    (ho : ∀ a ∈ L, ∀ b ∈ R, a < b) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ e, (B.test A L R e n).productMean p (B.test A L R e n).weight := by
  rw [A.conv_cross L R f g n ho]
  exact sum_congr rfl fun e _ ↦ (h.productMean n e).symm

theorem Encodes.self (h : B.Encodes A L L p f f)
    (hA : A.left = A.right) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right L f) n =
      2 * (∑ e, (B.test A L L e n).productMean p (B.test A L L e n).weight) +
        A.equalPart L n f f := by
  rw [Block.conv_self hA]
  simp_rw [h.productMean]

end ColumnMaps
end Erdos66.Digit
