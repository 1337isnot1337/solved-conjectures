module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsColumns.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTally
public import Conjectures.Erdos66Blocks

/-! Exact decomposition of an ordered integer convolution into whole
columns, with both orientations of a self convolution retained. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def masked (q : ℕ) (D L : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x % q ∈ D ∧ x / q ∈ L then f x else 0

theorem masked_Ico {q : ℕ} (hq : 0 < q) (D : Finset ℕ) (a b : ℕ) (f : ℕ → ℝ) :
    masked q D (Ico a b) f = cut (fun x ↦ if x % q ∈ D then f x else 0) (q*a) (q*b) := by
  funext x
  have H : x / q ∈ Ico a b ↔ q*a ≤ x ∧ x < q*b := by
    rw [mem_Ico, Nat.le_div_iff_mul_le hq, Nat.div_lt_iff_lt_mul hq,
      Nat.mul_comm a, Nat.mul_comm b]
  by_cases he : x % q ∈ D <;> simp [masked, cut, H, he]

theorem masked_full {q : ℕ} (hq : 0 < q) (a b : ℕ) (f : ℕ → ℝ) :
    masked q (range q) (Ico a b) f = cut f (q*a) (q*b) := by
  rw [masked_Ico hq]
  simp [Nat.mod_lt _ hq]

/-- Right column for a given input from the low positions. -/
def partner (s a : ℕ) (e : Bool) := s - a - e.toNat

theorem partner_eq {s a b : ℕ} {e : Bool} (hb : 0 < b) :
    a + b + e.toNat = s ↔ partner s a e = b := by
  unfold partner
  omega

theorem partner_inc (s a : ℕ) (he : 0 < partner s a true) :
    partner s a false = partner s a true + 1 := by
  simp [partner] at he ⊢
  omega

/-- No loss from targets at the edges of either stage: at most two
left columns have exactly one admissible right partner. -/
theorem one_partner_card (s B D : ℕ) (hB : 0 < B) (L : Finset ℕ) :
    #(L.filter fun a ↦ ¬ (partner s a false ∈ Ico B D ↔ partner s a true ∈ Ico B D)) ≤ 2 := by
  have hsub : (L.filter fun a ↦ ¬ (partner s a false ∈ Ico B D ↔
      partner s a true ∈ Ico B D)) ⊆ {s-B,s-D} := by
    intro a ha
    simp only [mem_filter, mem_Ico, partner, Bool.toNat_false, Bool.toNat_true] at ha
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans card_le_two

theorem self_unique {s a b : ℕ} {e e' : Bool}
    (ha : a + a + e.toNat = s) (hb : b + b + e'.toNat = s) : a = b ∧ e = e' := by
  cases e <;> cases e' <;> simp at ha hb ⊢ <;> omega

theorem columns_disjoint {s a b c d : ℕ} {e : Bool}
    (hab : a+b+e.toNat = s) (hcd : c+d+e.toNat = s)
    (hlt : a < b) (hlt' : c < d) (hne : a ≠ c) :
    a ≠ d ∧ b ≠ c ∧ b ≠ d := by omega

namespace Block

def full (q : ℕ) (hq : 0 < q) : Block where
  q := q
  pos := hq
  left := range q
  right := range q
  left_lt _ h := mem_range.mp h
  right_lt _ h := mem_range.mp h

theorem cyclic_full {q t : ℕ} (hq : 0 < q) (ht : t < q) (h : Bool) :
    (full q hq).cyclic t h = q := by
  rw [cyclic_left_free _ rfl ht]
  exact card_range _

def topPairs (A : Block) (n a b : ℕ) := (A.left ×ˢ A.right).filter
  (fun p ↦ (p.1+A.q*a) + (p.2+A.q*b) = n)

def pairValue (q a b : ℕ) (f g : ℕ → ℝ) (p : ℕ × ℕ) :=
  f (p.1 + q*a) * g (p.2 + q*b)

theorem conv_columns (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ a ∈ L, ∑ b ∈ R, ∑ p ∈ A.topPairs n a b, pairValue A.q a b f g p := by
  let S := (antidiagonal n).filter fun p ↦ p.1 % A.q ∈ A.left ∧ p.2 % A.q ∈ A.right
  let W := fun p : ℕ × ℕ ↦ f p.1 * g p.2
  have H : conv (masked A.q A.left L f) (masked A.q A.right R g) n =
      ∑ p ∈ S with Block.highPair A.q p ∈ L ×ˢ R, W p := by
    unfold conv S
    simp only [sum_filter, W, mem_product, highPair, masked]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> first | rfl | tauto | simp
  rw [H, ← sum_fiberwise_eq_sum_filter S (L ×ˢ R) (highPair A.q) W, sum_product]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  refine sum_bij' (fun p _ ↦ lowPair A.q p)
    (fun p _ ↦ packPair A.q (p,(a,b))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp, htop⟩ := mem_filter.mp hp
    obtain ⟨hdiag, hlow⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr hlow, ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj htop
    simpa only [lowPair, Nat.mod_add_div] using mem_antidiagonal.mp hdiag
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have h₁ := A.left_lt _ hx
    have h₂ := A.right_lt _ hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_antidiagonal.mpr he, ?_⟩, ?_⟩
    · simp only [packPair, pack_mod h₁, pack_mod h₂]
      exact ⟨hx, hy⟩
    · exact (split_packPair h₁ h₂).2
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact pack_splitPair _ _
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact (split_packPair (A.left_lt _ hx) (A.right_lt _ hy)).1
  · intro p hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_filter.mp hp).2
    simp only [pairValue, lowPair, Nat.mod_add_div, W]

def lowCarry (q : ℕ) (p : ℕ × ℕ) := decide (q ≤ p.1 + p.2)

theorem topPairs_filter (A : Block) {t : ℕ} (ht : t < A.q) (s a b : ℕ) (e : Bool) :
    ((A.topPairs (t+A.q*s) a b).filter fun p ↦ lowCarry A.q p = e) =
      if a+b+e.toNat = s then A.pairs t false e else ∅ := by
  ext p
  have H : (p.1 + A.q*a) + (p.2 + A.q*b) = p.1 + p.2 + A.q*(a+b) := by ring
  rw [mem_filter, topPairs, mem_filter, H]
  by_cases hs : p ∈ A.left ×ˢ A.right
  · obtain ⟨hx,hy⟩ := mem_product.mp hs
    have hxy := Nat.add_lt_add (A.left_lt _ hx) (A.right_lt _ hy)
    have he := split_sum (a := a+b) (b := s) (show p.1 + p.2 < 2*A.q by omega) ht e
    unfold lowCarry
    rw [and_assoc, he]
    split <;> simp [pairs, *]
  · split <;> simp [pairs, hs]

def component (A : Block) (t : ℕ) (e : Bool) (a b : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ A.pairs t false e, pairValue A.q a b f g p

theorem conv_carries (A : Block) (L R : Finset ℕ) (f g : ℕ → ℝ) {t : ℕ}
    (ht : t < A.q) (s : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) (t+A.q*s) =
      ∑ a ∈ L, ∑ b ∈ R, ∑ e : Bool,
        if a+b+e.toNat = s then A.component t e a b f g else 0 := by
  rw [conv_columns]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← sum_fiberwise _ (lowCarry A.q)]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [topPairs_filter A ht]
  split <;> simp [component]

def row (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) :=
  ∑ e : Bool, if partner s a e ∈ R then A.component t e a (partner s a e) f g else 0

theorem conv_rows (A : Block) (L R : Finset ℕ) (hR : ∀ b ∈ R, 0 < b)
    (f g : ℕ → ℝ) {t : ℕ} (ht : t < A.q) (s : ℕ) :
    conv (masked A.q A.left L f) (masked A.q A.right R g) (t+A.q*s) =
      ∑ a ∈ L, A.row R s t a f g := by
  rw [conv_carries A L R f g ht]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hb : partner s a e ∈ R
  · rw [sum_eq_single_of_mem _ hb]
    · simp [hb, (partner_eq (hR _ hb)).mpr rfl]
    · intro b hb' hbne
      simp [partner_eq (e := e) (hR _ hb'), Ne.symm hbne]
  · rw [sum_eq_zero, ite_eq_right hb]
    intro b hb'
    have hne : partner s a e ≠ b := fun H ↦ hb (H.symm ▸ hb')
    simp [partner_eq (e := e) (hR _ hb'), hne]

end Block
end Erdos66.Digit
