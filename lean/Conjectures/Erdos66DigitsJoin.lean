module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsJoin.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsCarry

/-! Mixed radix pairs of actual integers. Fully free blocks, restricted
blocks and joined blocks use the same finite convolution. -/

@[expose] public section

open Finset
namespace Erdos66.Digit

/-- Concatenate a low digit of radix q with a high digit. -/
def pack (q : ℕ) (p : ℕ × ℕ) := p.1 + q * p.2

theorem pack_mod {q x : ℕ} (hx : x < q) (a : ℕ) : (x + q*a) % q = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem pack_div {q x : ℕ} (hx : x < q) (a : ℕ) : (x + q*a) / q = a := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem pack_inj {q x y a b : ℕ} (hx : x < q) (hy : y < q)
    (eq : x + q*a = y + q*b) : x = y ∧ a = b := by
  constructor
  · have hh := congrArg (fun i ↦ i % q) eq
    simpa only [pack_mod hx, pack_mod hy] using hh
  · have hh := congrArg (fun i ↦ i / q) eq
    simpa only [pack_div hx, pack_div hy] using hh

def packSet (q : ℕ) (X Y : Finset ℕ) := (X ×ˢ Y).image (pack q)

theorem mem_packSet {q x : ℕ} {X Y : Finset ℕ} (hx : ∀ a ∈ X, a < q) :
    x ∈ packSet q X Y ↔ x % q ∈ X ∧ x / q ∈ Y := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    change (a + q*b) % q ∈ X ∧ (a + q*b) / q ∈ Y
    rw [pack_mod (hx _ ha), pack_div (hx _ ha)]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact mem_image.mpr ⟨(x%q, x/q), mk_mem_product ha hb, Nat.mod_add_div x q⟩

theorem card_packSet {q : ℕ} {X Y : Finset ℕ} (hx : ∀ a ∈ X, a < q) :
    #(packSet q X Y) = #X * #Y := by
  rw [packSet, card_image_of_injOn, card_product]
  intro p hp p' hp' he
  have e := pack_inj (hx _ (mem_product.mp hp).1) (hx _ (mem_product.mp hp').1) he
  exact Prod.ext e.1 e.2

theorem lt_packSet {q m x : ℕ} {X Y : Finset ℕ}
    (hx : ∀ a ∈ X, a < q) (hy : ∀ b ∈ Y, b < m)
    (he : x ∈ packSet q X Y) : x < q*m := by
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp he
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  calc
    pack q (a,b) < q + q*b := Nat.add_lt_add_right (hx _ ha) _
    _ = q * (b+1) := by ring
    _ ≤ q*m := Nat.mul_le_mul_left q (hy _ hb)

/-- Split an ordinary sum at the boundary between digits.
The intermediate carry is selected by comparing the low sum with q. -/
theorem split_sum {q u t a b : ℕ} (hu : u < 2*q) (ht : t < q) (z : Bool) :
    (u + q*a = t + q*b ∧ decide (q ≤ u) = z) ↔
      u = t + q * z.toNat ∧ a + z.toNat = b := by
  cases z
  · simp
    constructor
    · rintro ⟨h₁, h₂⟩
      exact pack_inj h₂ ht h₁
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, ht⟩
  · simp
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ : (u-q) + q*(a+1) = t + q*b := by
        rw [Nat.mul_succ]
        omega
      have h₄ := pack_inj (show u-q < q by omega) ht h₃
      omega
    · rintro ⟨rfl, rfl⟩
      rw [Nat.mul_succ]
      omega

structure Block where
  q : ℕ
  pos : 0 < q
  left : Finset ℕ
  right : Finset ℕ
  left_lt : ∀ x ∈ left, x < q
  right_lt : ∀ x ∈ right, x < q

namespace Block

def join (A B : Block) : Block where
  q := A.q * B.q
  pos := Nat.mul_pos A.pos B.pos
  left := packSet A.q A.left B.left
  right := packSet A.q A.right B.right
  left_lt _ h := lt_packSet A.left_lt B.left_lt h
  right_lt _ h := lt_packSet A.right_lt B.right_lt h

theorem join_left (A B : Block) : #(A.join B).left = #A.left * #B.left :=
  card_packSet A.left_lt

theorem join_right (A B : Block) : #(A.join B).right = #A.right * #B.right :=
  card_packSet A.right_lt

/-- A carry-specific fiber of the ordinary ordered sum. -/
def pairs (A : Block) (t : ℕ) (h e : Bool) :=
  (A.left ×ˢ A.right).filter fun p ↦ p.1 + p.2 + h.toNat = t + A.q * e.toNat

theorem mem_pairs {A : Block} {t : ℕ} {h e : Bool} {p : ℕ × ℕ} :
    p ∈ A.pairs t h e ↔
    (p.1 ∈ A.left ∧ p.2 ∈ A.right) ∧ p.1 + p.2 + h.toNat = t + A.q * e.toNat := by
  rw [pairs, mem_filter, mem_product]

def mid (q : ℕ) (h : Bool) (p : ℕ × ℕ) :=
  decide (q ≤ p.1 % q + p.2 % q + h.toNat)

def lowPair (q : ℕ) (p : ℕ × ℕ) := (p.1 % q, p.2 % q)

def highPair (q : ℕ) (p : ℕ × ℕ) := (p.1 / q, p.2 / q)

def packPair (q : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (r.1.1 + q*r.2.1, r.1.2 + q*r.2.2)

theorem split_packPair {q : ℕ} {x y : ℕ × ℕ} (hx : x.1 < q) (hy : x.2 < q) :
    lowPair q (packPair q (x,y)) = x ∧ highPair q (packPair q (x,y)) = y := by
  simp only [packPair, lowPair, highPair, pack_mod hx, pack_mod hy, pack_div hx,
    pack_div hy, Prod.mk.eta, and_self]

theorem pack_splitPair (q : ℕ) (p : ℕ × ℕ) :
    packPair q (lowPair q p, highPair q p) = p := by
  simp only [packPair, lowPair, highPair, Nat.mod_add_div, Prod.mk.eta]

theorem mem_join_filter (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e z : Bool)
    (p : ℕ × ℕ) :
    p ∈ ((A.join B).pairs (t + A.q*s) h e).filter (fun r ↦ mid A.q h r = z) ↔
    (lowPair A.q p, highPair A.q p) ∈ A.pairs t h z ×ˢ B.pairs s z e := by
  have hx := Nat.mod_lt p.1 A.pos
  have hy := Nat.mod_lt p.2 A.pos
  have hh := bit_bound h
  have hu : p.1 % A.q + p.2 % A.q + h.toNat < 2*A.q := by omega
  have heq : p.1 + p.2 + h.toNat =
      (p.1 % A.q + p.2 % A.q + h.toNat) + A.q*(p.1/A.q + p.2/A.q) := by
    rw [Nat.mul_add]
    have hu₁ := Nat.mod_add_div p.1 A.q
    have hu₂ := Nat.mod_add_div p.2 A.q
    omega
  rw [mem_filter, mem_pairs]
  simp only [mem_pairs, join, mem_packSet A.left_lt, mem_packSet A.right_lt,
    mid, lowPair, highPair, mem_product]
  rw [heq, show t + A.q*s + A.q*B.q*e.toNat = t + A.q*(s + B.q*e.toNat) by ring]
  have H := split_sum (a := p.1 / A.q + p.2 / A.q) (b := s + B.q * e.toNat) hu ht z
  tauto

theorem card_join_filter (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e z : Bool) :
    #(((A.join B).pairs (t + A.q*s) h e).filter (fun r ↦ mid A.q h r = z)) =
      #(A.pairs t h z) * #(B.pairs s z e) := by
  rw [← card_product]
  refine card_bij' (fun p _ ↦ (lowPair A.q p, highPair A.q p))
    (fun r _ ↦ packPair A.q r) ?_ ?_ ?_ ?_
  · exact fun p hp ↦ (mem_join_filter A B ht s h e z p).mp hp
  · rintro ⟨x,y⟩ hp
    have hx := (mem_pairs.mp (mem_product.mp hp).1).1
    have H := split_packPair (y := y) (A.left_lt _ hx.1) (A.right_lt _ hx.2)
    rw [mem_join_filter A B ht, H.1, H.2]
    exact hp
  · exact fun p _ ↦ pack_splitPair A.q p
  · rintro ⟨x,y⟩ hp
    have hx := (mem_pairs.mp (mem_product.mp hp).1).1
    have H := split_packPair (y := y) (A.left_lt _ hx.1) (A.right_lt _ hx.2)
    exact Prod.ext H.1 H.2

/-- Split the full integer representation count, with both incoming and
final carries fixed. There is no assumption on either support. -/
theorem card_join (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    #((A.join B).pairs (t + A.q*s) h e) =
      ∑ z : Bool, #(A.pairs t h z) * #(B.pairs s z e) := by
  rw [Fintype.sum_bool, ← card_join_filter A B ht s h e true,
    ← card_join_filter A B ht s h e false]
  simpa only [Bool.not_eq_true] using
    (card_filter_add_card_filter_not (s := (A.join B).pairs (t + A.q*s) h e)
      (fun p ↦ mid A.q h p = true)).symm

end Block
end Erdos66.Digit
