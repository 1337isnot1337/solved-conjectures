module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteCyclic.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsCounts
public import Conjectures.Erdos66RemoteProduct
public import Mathlib.Data.Nat.ModEq

/-! Cyclic upper bounds survive fixing old free bits, incoming carries,
and concatenation of arbitrarily many digit positions. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

def cyclicPairs (q : ℕ) (X Y : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun a ↦ (a.1 + a.2) % q = v

def CyclicBound (q : ℕ) (X Y : Finset ℕ) (b : ℝ) : Prop :=
  ∀ v < q, ((cyclicPairs q X Y v).card : ℝ) ≤ b

variable {q : ℕ} {X Y X' Y' : Finset ℕ} {b c : ℝ}

theorem mem_cyclicPairs {a : ℕ × ℕ} {v : ℕ} :
    a ∈ cyclicPairs q X Y v ↔ (a.1 ∈ X ∧ a.2 ∈ Y) ∧ (a.1 + a.2) % q = v := by
  rw [cyclicPairs, mem_filter, mem_product]

theorem CyclicBound.weaken (h : CyclicBound q X Y b) (hle : b ≤ c) : CyclicBound q X Y c :=
  fun v hv ↦ (h v hv).trans hle

theorem CyclicBound.subsets (h : CyclicBound q X Y b) (hx : X' ⊆ X) (hy : Y' ⊆ Y) :
    CyclicBound q X' Y' b := by
  intro v hv
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h v hv)
  exact filter_subset_filter _ (product_subset_product hx hy)

theorem CyclicBound.swap (h : CyclicBound q X Y b) : CyclicBound q Y X b := by
  intro v hv
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.swap ?_ ?_)) (h v hv)
  · intro a ha
    obtain ⟨⟨ha₁, ha₂⟩, hs⟩ := mem_cyclicPairs.mp ha
    refine mem_cyclicPairs.mpr ⟨⟨ha₂, ha₁⟩, ?_⟩
    rw [Prod.fst_swap, Prod.snd_swap, Nat.add_comm a.2]
    exact hs
  · exact fun _ _ _ _ h' ↦ Prod.swap_injective h'

theorem cyclicBound_left (X : Finset ℕ) (hy : ∀ y ∈ Y, y < q) :
    CyclicBound q X Y (X.card : ℝ) := by
  intro v _
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst (fun _ he ↦ (mem_cyclicPairs.mp he).1.1) ?_
  rintro ⟨x,y⟩ he ⟨x',y'⟩ he' hxx
  change x = x' at hxx
  subst x'
  obtain ⟨⟨_, hy₁⟩, heq⟩ := mem_cyclicPairs.mp he
  obtain ⟨⟨_, hy₂⟩, heq'⟩ := mem_cyclicPairs.mp he'
  have hc : x + y ≡ x + y' [MOD q] := heq.trans heq'.symm
  exact Prod.ext rfl ((Nat.ModEq.add_left_cancel' x hc).eq_of_lt_of_lt (hy y hy₁) (hy y' hy₂))

theorem cyclicBound_right (Y : Finset ℕ) (hx : ∀ x ∈ X, x < q) :
    CyclicBound q X Y (Y.card : ℝ) :=
  (cyclicBound_left Y hx).swap

/-- Changing every old free bit adds the same shift to its zero-free projection.
For a nonempty fiber one witness identifies the shifted target. -/
theorem CyclicBound.translate (h : CyclicBound q X Y b) (d : ℕ)
    (hx : X' ⊆ X.image (· + d)) : CyclicBound q X' Y b := by
  intro v hv
  by_cases hn : (cyclicPairs q X' Y v).Nonempty
  · obtain ⟨⟨z,w⟩, hz⟩ := hn
    obtain ⟨⟨hz', _⟩, he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨a, _, ha⟩ := mem_image.mp (hx hz')
    change a + d = z at ha
    change (z+w) % q = v at he
    subst z
    let t := (a+w) % q
    have ht : t < q := Nat.mod_lt _ (Nat.zero_lt_of_lt hv)
    let shift := fun p : ℕ × ℕ ↦ (p.1 + d, p.2)
    have hs : cyclicPairs q X' Y v ⊆ (cyclicPairs q X Y t).image shift := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨⟨hx', hy⟩, he'⟩ := mem_cyclicPairs.mp hxy
      obtain ⟨u, hu, hu'⟩ := mem_image.mp (hx hx')
      change u + d = x at hu'
      change (x+y) % q = v at he'
      subst x
      have heq : u + y + d ≡ a + w + d [MOD q] := by
        rw [Nat.add_right_comm u, Nat.add_right_comm a]
        exact he'.trans he.symm
      exact mem_image.mpr ⟨(u,y), mem_cyclicPairs.mpr
        ⟨⟨hu, hy⟩, Nat.ModEq.add_right_cancel' d heq⟩, rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (h t ht)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    exact (Nat.cast_nonneg _).trans (h v hv)

theorem cyclicPairs_eq_block (A : Block) {v : ℕ} (hv : v < A.q) :
    (cyclicPairs A.q A.left A.right v).card = A.cyclic v false := by
  rw [A.cyclic_eq_card hv]
  simp [cyclicPairs]

theorem cyclicBound_with_carry (A : Block) (h : CyclicBound A.q A.left A.right b)
    {v : ℕ} (hv : v < A.q) (z : Bool) : (A.cyclic v z : ℝ) ≤ b := by
  rw [A.cyclic_adjusted, ← cyclicPairs_eq_block A (adjusted_lt hv z)]
  exact h _ (adjusted_lt hv z)

theorem joined_bound (A D : Block)
    (ha : CyclicBound A.q A.left A.right b)
    (hd : CyclicBound D.q D.left D.right c) :
    CyclicBound (A.join D).q (A.join D).left (A.join D).right (b*c) := by
  intro v hv
  have ht := Nat.mod_lt v A.pos
  have hu : v / A.q < D.q := (Nat.div_lt_iff_lt_mul A.pos).mpr
    (by rw [Nat.mul_comm]; exact hv)
  have hc : 0 ≤ c := (Nat.cast_nonneg _).trans (hd _ hu)
  rw [cyclicPairs_eq_block _ hv, ← Nat.mod_add_div v A.q, Block.cyclic_join A D ht,
    Nat.cast_sum]
  calc
    _ ≤ ∑ z : Bool, ((A.pairs (v%A.q) false z).card : ℝ) * c := by
      refine sum_le_sum fun z _ ↦ ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (cyclicBound_with_carry D hd hu z) (Nat.cast_nonneg _)
    _ = (A.cyclic (v%A.q) false : ℝ) * c := by rw [← sum_mul, Block.cyclic, Nat.cast_sum]
    _ ≤ b*c := mul_le_mul_of_nonneg_right (cyclicBound_with_carry A ha ht false) hc

/-- Place 0 is the least significant position. -/
def concatenate (A : ℕ → Block) : ℕ → Block
  | 0 => ⟨1, by decide, {0}, {0}, by simp, by simp⟩
  | n+1 => (concatenate A n).join (A n)

theorem concatenate_bound (A : ℕ → Block) (n : ℕ) {B : ℕ → ℝ}
    (h : ∀ i < n, CyclicBound (A i).q (A i).left (A i).right (B i)) :
    CyclicBound (concatenate A n).q (concatenate A n).left (concatenate A n).right
      (∏ i ∈ range n, B i) := by
  induction n with
  | zero =>
    simp only [concatenate, range_zero, prod_empty]
    exact (cyclicBound_left {0} (Y := {0}) (q := 1) (by simp)).weaken (by simp)
  | succ n ih =>
    rw [concatenate, prod_range_succ]
    exact joined_bound _ _ (ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

def sumPairs (X Y : Finset ℕ) (v : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ Y).filter fun a ↦ a.1 + a.2 = v

theorem CyclicBound.ordinary (h : CyclicBound q X Y b) (hq : 0 < q) (v : ℕ) :
    ((sumPairs X Y v).card : ℝ) ≤ b := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h _ (Nat.mod_lt v hq))
  intro a ha
  obtain ⟨hs, he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs, congrArg (· % q) he⟩

theorem concatenated_pairs (A : ℕ → Block) (n v : ℕ) {B : ℕ → ℝ}
    (h : ∀ i < n, CyclicBound (A i).q (A i).left (A i).right (B i)) :
    ((sumPairs (concatenate A n).left (concatenate A n).right v).card : ℝ) ≤
      ∏ i ∈ range n, B i :=
  (concatenate_bound A n h).ordinary (concatenate A n).pos v

end Erdos66.Remote
