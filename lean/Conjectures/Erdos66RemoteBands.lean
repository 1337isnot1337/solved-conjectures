module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteBands.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteGraph
public import Conjectures.Erdos66RemoteProjection

/-! Turn the four counts in a dyadic rectangle into weighted estimates.
The diagonal of a graph is absent because the stages are distinct. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J : Type*}

/-- A variable belongs to one dyadic interval because its top is recorded in full. -/
structure Bands (all : Finset α) (K : Finset I) (A : I → Finset α) : Prop where
  cover : all = K.biUnion A
  disjoint : Set.PairwiseDisjoint (K : Set I) A

theorem Bands.sub {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) {i : I} (hi : i ∈ K) : A i ⊆ all := by
  rw [h.cover]
  exact fun _ ha ↦ mem_biUnion.mpr ⟨i, hi, ha⟩

theorem Bands.locate {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) {a : α} (ha : a ∈ all) : ∃ i ∈ K, a ∈ A i := by
  rw [h.cover] at ha
  exact mem_biUnion.mp ha

theorem Bands.sum_eq {all : Finset α} {K : Finset I} {A : I → Finset α}
    (h : Bands all K A) (f : α → ℝ) :
    (∑ a ∈ all, f a) = ∑ i ∈ K, ∑ a ∈ A i, f a := by
  rw [h.cover, sum_biUnion h.disjoint]

/-- Multiplicity table on one pair of dyadic intervals. R = W₀/W. -/
structure Rectangle (A : Finset α) (D : Finset β) (m : α → β → ℕ)
    (U V R T B P : ℝ) : Prop where
  total : (∑ a ∈ A, ∑ b ∈ D, (m a b : ℝ)) ≤ B * √(U*V*R)
  row : ∀ a ∈ A, (∑ b ∈ D, (m a b : ℝ)) ≤ B * √(V*R)
  col : ∀ b ∈ D, (∑ a ∈ A, (m a b : ℝ)) ≤ P * (1 + √U/T)
  entry : ∀ a ∈ A, ∀ b ∈ D, (m a b : ℝ) ≤ P

namespace Rectangle

variable {A : Finset α} {D : Finset β} {m : α → β → ℕ}
    {U Z R T B P s : ℝ} {p : α → ℝ} {q : β → ℝ}

theorem weighted_total (h : Rectangle A D m U Z R T B P)
    (hu : 0 < U) (hz : 0 < Z) (hs : 0 ≤ s)
    (hp : ∀ a ∈ A, p a ∈ Set.Icc 0 (s / √U))
    (hq : ∀ b ∈ D, q b ∈ Set.Icc 0 (s / √Z)) :
    (∑ a ∈ A, ∑ b ∈ D, p a * q b * m a b) ≤ B*s^2*√R := by
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ D, s/√U * (s/√Z) * m a b := by
      refine sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hp a ha).2 (hq b hb).2
        (hq b hb).1 (by positivity)) (Nat.cast_nonneg _)
    _ = s/√U * (s/√Z) * (∑ a ∈ A, ∑ b ∈ D, (m a b : ℝ)) := by simp only [mul_sum]
    _ ≤ s/√U * (s/√Z) * (B * √(U*Z*R)) := mul_le_mul_of_nonneg_left h.total (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg hu.le hz.le), Real.sqrt_mul hu.le]
      have hu' := Real.sqrt_pos.mpr hu
      have hz' := Real.sqrt_pos.mpr hz
      field_simp

theorem weighted_row (h : Rectangle A D m U Z R T B P)
    (hz : 0 < Z) (hs : 0 ≤ s) (hq : ∀ b ∈ D, q b ≤ s / √Z) {a : α} (ha : a ∈ A) :
    (∑ b ∈ D, q b * m a b) ≤ B*s*√R := by
  calc
    _ ≤ ∑ b ∈ D, s/√Z * m a b := sum_le_sum fun b hb ↦
      mul_le_mul_of_nonneg_right (hq b hb) (Nat.cast_nonneg _)
    _ = s/√Z * (∑ b ∈ D, (m a b : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ s/√Z * (B * √(Z*R)) := mul_le_mul_of_nonneg_left (h.row a ha) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hz.le]
      have hz' := Real.sqrt_pos.mpr hz
      field_simp

theorem weighted_col (h : Rectangle A D m U Z R T B P)
    (hu : 0 < U) (hs : 0 ≤ s) (hp : ∀ a ∈ A, p a ≤ s / √U) {b : β} (hb : b ∈ D) :
    (∑ a ∈ A, p a * m a b) ≤ P*s*(1/√U + 1/T) := by
  calc
    _ ≤ ∑ a ∈ A, s/√U * m a b := sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_right (hp a ha) (Nat.cast_nonneg _)
    _ = s/√U * (∑ a ∈ A, (m a b : ℝ)) := (mul_sum _ _ _).symm
    _ ≤ s/√U * (P * (1 + √U/T)) := mul_le_mul_of_nonneg_left (h.col b hb) (by positivity)
    _ = _ := by
      have hu' := Real.sqrt_pos.mpr hu
      simp only [div_eq_mul_inv]
      calc
        _ = P*s*(1*(√U)⁻¹ + (√U*(√U)⁻¹)*T⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hu'.ne']

end Rectangle

/-- A table can be built directly from the pair counts between label fibers. -/
def multiplicity (X : α → Finset ℕ) (Y : β → Finset ℕ) (n : ℕ) (a : α) (b : β) : ℕ :=
  (sumPairs (X a) (Y b) n).card

theorem sumPairs_card_biUnion_right (X : Finset ℕ) {D : Finset β} {Y : β → Finset ℕ}
    (hd : Set.PairwiseDisjoint (D : Set β) Y) (n : ℕ) :
    (∑ b ∈ D, (sumPairs X (Y b) n).card) = (sumPairs X (D.biUnion Y) n).card := by
  have h : Set.PairwiseDisjoint (D : Set β) (fun b ↦ sumPairs X (Y b) n) := by
    intro b hb c hc hne
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact disjoint_left.mp (hd hb hc hne) (mem_product.mp (mem_filter.mp hz).1).2
      (mem_product.mp (mem_filter.mp hz').1).2
  rw [← card_biUnion h]
  congr 1
  ext a
  simp only [mem_biUnion, sumPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨b, hb, ⟨hx, hy⟩, he⟩
    exact ⟨⟨hx, b, hb, hy⟩, he⟩
  · rintro ⟨⟨hx, b, hb, hy⟩, he⟩
    exact ⟨b, hb, ⟨hx, hy⟩, he⟩

theorem sumPairs_card_biUnion_left (Y : Finset ℕ) {A : Finset α} {X : α → Finset ℕ}
    (hd : Set.PairwiseDisjoint (A : Set α) X) (n : ℕ) :
    (∑ a ∈ A, (sumPairs (X a) Y n).card) = (sumPairs (A.biUnion X) Y n).card := by
  have h : Set.PairwiseDisjoint (A : Set α) (fun a ↦ sumPairs (X a) Y n) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun z hz hz' ↦ ?_
    exact disjoint_left.mp (hd ha hb hne) (mem_product.mp (mem_filter.mp hz).1).1
      (mem_product.mp (mem_filter.mp hz').1).1
  rw [← card_biUnion h]
  congr 1
  ext a
  simp only [mem_biUnion, sumPairs, mem_filter, mem_product]
  constructor
  · rintro ⟨b, hb, ⟨hx, hy⟩, he⟩
    exact ⟨⟨⟨b, hb, hx⟩, hy⟩, he⟩
  · rintro ⟨⟨⟨b, hb, hx⟩, hy⟩, he⟩
    exact ⟨b, hb, ⟨hx, hy⟩, he⟩

theorem rectangle_of_counts {A : Finset α} {D : Finset β}
    {X : α → Finset ℕ} {Y : β → Finset ℕ} (n : ℕ)
    (hx : Set.PairwiseDisjoint (A : Set α) X)
    (hy : Set.PairwiseDisjoint (D : Set β) Y)
    {U Z R T B P : ℝ}
    (ht : ((sumPairs (A.biUnion X) (D.biUnion Y) n).card : ℝ) ≤ B * √(U*Z*R))
    (hr : ∀ a ∈ A, ((sumPairs (X a) (D.biUnion Y) n).card : ℝ) ≤ B * √(Z*R))
    (hc : ∀ b ∈ D, ((sumPairs (A.biUnion X) (Y b) n).card : ℝ) ≤ P * (1 + √U/T))
    (he : ∀ a ∈ A, ∀ b ∈ D, ((sumPairs (X a) (Y b) n).card : ℝ) ≤ P) :
    Rectangle A D (multiplicity X Y n) U Z R T B P := by
  constructor
  · simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_right _ hy,
      sumPairs_card_biUnion_left _ hx]
    exact ht
  · intro a ha
    simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_right _ hy]
    exact hr a ha
  · intro b hb
    simp only [multiplicity, ← Nat.cast_sum, sumPairs_card_biUnion_left _ hx]
    exact hc b hb
  · exact he

end Erdos66.Remote
