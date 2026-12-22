module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteAssembly.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteScale

/-! Transfer the four counts over enlarged digit boxes to the actual
dyadic intervals. A position is charged only once even if its radix
occurs several times. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

theorem sumPairs_card_mono {X Y X' Y' : Finset ℕ} (hx : X ⊆ X') (hy : Y ⊆ Y') (n : ℕ) :
    ((sumPairs X Y n).card : ℝ) ≤ (sumPairs X' Y' n).card :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hx hy)))

/-- An enlargement down to zero for a given pair of labels. Old and
new refer to the two entire interval supports. Old' and new' denote
the supports of the specified labels. R denotes W₀/W. -/
structure Aligned (old new old' new' : Finset ℕ) (U V R T b p K : ℝ) (d : ℕ) where
  n : ℕ
  pos : ℕ → Position
  u : ℕ → ℝ
  f : ℕ → ℝ
  k : ℕ → ℝ
  length : n ≤ 5*d
  free : ∀ i < n, 1 ≤ u i
  fresh : ∀ i < n, 0 ≤ f i
  weight : ∀ i < n, 0 ≤ k i
  old_total : (∏ i ∈ range n, u i) = U
  new_total : (∏ i ∈ range n, f i) = V * R
  loss : (∏ i ∈ range n, k i) ≤ K
  local_bounds : ∀ i < n, (pos i).Bounds b p (k i) (u i) (f i) T
  box : ∀ a c : Bool,
    let D := concatenate (fun i ↦ (pos i).block a c) n
    (if a then old' else old) ⊆ D.left ∧ (if c then new' else new) ⊆ D.right

variable {α β : Type*} {A : Finset α} {D : Finset β}
    {X : α → Finset ℕ} {Y : β → Finset ℕ} {U V R T b p K B P : ℝ} {d : ℕ}

theorem Aligned.counts {old new old' new' : Finset ℕ}
    (E : Aligned old new old' new' U V R T b p K d) (v : ℕ)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (hB : b^(5*d)*K ≤ B) (hP : (2*p)^(5*d)*K ≤ P) :
    ((sumPairs old new v).card : ℝ) ≤ B * √(U*V*R) ∧
    ((sumPairs old' new v).card : ℝ) ≤ B * √(V*R) ∧
    ((sumPairs old new' v).card : ℝ) ≤ P * (1 + √U/T) ∧
    ((sumPairs old' new' v).card : ℝ) ≤ P := by
  have hk : 0 ≤ ∏ i ∈ range E.n, E.k i :=
    prod_nonneg fun i hi ↦ E.weight i (mem_range.mp hi)
  have hp' : p ≤ 2*p := by linarith
  have hb' := (mul_le_mul (pow_le_pow_right₀ hb E.length) E.loss hk
    (pow_nonneg (zero_le_one.trans hb) _)).trans hB
  have hq := (mul_le_mul (pow_le_pow_right₀ (hp.trans hp') E.length) E.loss hk
    (pow_nonneg (zero_le_one.trans (hp.trans hp')) _)).trans hP
  have h := position_table E.pos E.n v (V := V) (W₀ := R) (W := 1)
    E.weight E.free E.fresh (zero_le_one.trans hp) ht E.old_total
    (by rw [div_one]; exact E.new_total) E.local_bounds
  simp only [div_one] at h
  have H (a c : Bool) := sumPairs_card_mono (E.box a c).1 (E.box a c).2 v
  have ht0 := zero_le_one.trans ht
  exact ⟨((H false false).trans h.1).trans
      (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    ((H true false).trans h.2.1).trans (mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)),
    ((H false true).trans h.2.2.1).trans (mul_le_mul_of_nonneg_right hq (by positivity)),
    ((H true true).trans h.2.2.2).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hp) hp' _) hk).trans hq)⟩

/-- Only nonempty pairs of label families need enlargement witnesses. -/
def Positioned (A : Finset α) (D : Finset β) (X : α → Finset ℕ) (Y : β → Finset ℕ)
    (U V R T b p K : ℝ) (d : ℕ) : Prop :=
  ∀ a ∈ A, ∀ c ∈ D, Nonempty
    (Aligned (A.biUnion X) (D.biUnion Y) (X a) (Y c) U V R T b p K d)

theorem Positioned.rectangle (H : Positioned A D X Y U V R T b p K d) (v : ℕ)
    (hx : Set.PairwiseDisjoint (A : Set α) X) (hy : Set.PairwiseDisjoint (D : Set β) Y)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T)
    (hB : b^(5*d)*K ≤ B) (hP : (2*p)^(5*d)*K ≤ P) (hB0 : 0 ≤ B) (hP0 : 0 ≤ P) :
    Rectangle A D (multiplicity X Y v) U V R T B P := by
  have ht0 := zero_le_one.trans ht
  rcases A.eq_empty_or_nonempty with hA | ⟨a,ha⟩
  · subst A
    constructor
    · rw [sum_empty]
      positivity
    · simp
    · intro c _
      rw [sum_empty]
      positivity
    · simp
  rcases D.eq_empty_or_nonempty with hD | ⟨c,hc⟩
  · subst D
    constructor
    · simp only [sum_empty, sum_const_zero]
      positivity
    · intro x _
      rw [sum_empty]
      positivity
    · simp
    · simp
  have h (x : α) (hx' : x ∈ A) (y : β) (hy' : y ∈ D) :=
    (H x hx' y hy').some.counts v hb hp ht hB hP
  exact rectangle_of_counts v hx hy (h a ha c hc).1
    (fun x hx' ↦ (h x hx' c hc).2.1) (fun y hy' ↦ (h a ha y hy').2.2.1)
    (fun x hx' y hy' ↦ (h x hx' y hy').2.2.2)

end Erdos66.Remote
