module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsMaps.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsColumnTest

/-! Real variable identities, not just isomorphism classes of graphs.
The column projection permits a different top cut on the earlier side. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
variable {α β V : Type*}

structure ColumnMaps (α β V : Type*) where
  left : ℕ → α → V
  right : ℕ → β → V
  col : V → ℕ
  left_inj : ∀ a, Function.Injective (left a)
  right_inj : ∀ b, Function.Injective (right b)
  left_col : ∀ a u, col (left a u) = a
  right_col : ∀ b v, col (right b v) = b

def indices (L R : Finset ℕ) (s : ℕ) (e : Bool) :=
  (L ×ˢ R).filter fun i ↦ i.1 < i.2 ∧ i.1 + i.2 + e.toNat = s

theorem mem_indices {L R : Finset ℕ} {s : ℕ} {e : Bool} {i : ℕ × ℕ} :
    i ∈ indices L R s e ↔ (i.1 ∈ L ∧ i.2 ∈ R) ∧ i.1 < i.2 ∧ i.1+i.2+e.toNat = s := by
  rw [indices, mem_filter, mem_product]

theorem indices_card (L R : Finset ℕ) (s : ℕ) (e : Bool) : #(indices L R s e) ≤ #L := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hi ↦ (mem_indices.mp hi).1.1
  · intro i hi j hj he
    have h₁ := (mem_indices.mp hi).2.2
    have h₂ := (mem_indices.mp hj).2.2
    exact Prod.ext he (by omega)

namespace ColumnMaps

theorem entry_mem (A : Labeled α β) {t : ℕ} (ht : t < A.q) :
    A.entry t ∈ A.graphs := mem_image_of_mem _ (mem_range.mpr ht)

variable [Fintype α] [Fintype β] (B : ColumnMaps α β V)

/-- Only the sorted column pairs are used, even in self tests. -/
def box (i : ℕ × ℕ) : BipartiteLabels α β V where
  left := if i.1 < i.2 then univ else ∅
  right := univ
  l := B.left i.1
  r := B.right i.2
  l_inj := (B.left_inj _).injOn
  r_inj := (B.right_inj _).injOn
  sep u hu v _ := by
    have h : i.1 < i.2 := by
      by_contra hn
      simp [hn] at hu
    intro he
    have he' := congrArg B.col he
    rw [B.left_col, B.right_col] at he'
    exact h.ne he'

theorem box_left {i : ℕ × ℕ} (hi : i.1 < i.2) : (B.box i).left = univ := by
  simp [box, hi]

theorem box_right (i : ℕ × ℕ) : (B.box i).right = univ := rfl

theorem box_col {i : ℕ × ℕ} {v : V} (hv : v ∈ (B.box i).vertices) :
    B.col v = i.1 ∨ B.col v = i.2 := by
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact Or.inl (B.left_col i.1 u)
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact Or.inr (B.right_col i.2 u)

theorem disjoint (L R : Finset ℕ) (s : ℕ) (e : Bool) :
    ∀ i ∈ indices L R s e, ∀ j ∈ indices L R s e, i ≠ j →
      Disjoint (B.box i).vertices (B.box j).vertices := by
  intro i hi j hj hne
  obtain ⟨_,h₁,h₂⟩ := mem_indices.mp hi
  obtain ⟨_,h₃,h₄⟩ := mem_indices.mp hj
  have hx : i.1 ≠ j.1 := fun hh ↦ hne (Prod.ext hh (by omega))
  obtain ⟨h₅,h₆,h₇⟩ := columns_disjoint h₂ h₄ h₁ h₃ hx
  rw [disjoint_left]
  intro v hv hw
  have ha := B.box_col hv
  have hb := B.box_col hw
  omega

theorem subset (L R : Finset ℕ) {U : Finset V}
    (hl : ∀ a ∈ L, ∀ u, B.left a u ∈ U) (hr : ∀ b ∈ R, ∀ v, B.right b v ∈ U)
    (s : ℕ) (e : Bool) : ∀ i ∈ indices L R s e, (B.box i).vertices ⊆ U := by
  intro i hi v hv
  obtain ⟨⟨ha,hb⟩, _⟩ := mem_indices.mp hi
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hl i.1 ha u
  · obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    exact hr i.2 hb u

def fromGraph (L R : Finset ℕ) (s : ℕ) (e : Bool) (G : Graph α β) :
    ColumnTest (ℕ × ℕ) V :=
  BipartiteLabels.columnTest (indices L R s e) B.box (fun _ ↦ G false e)

def test (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) :=
  B.fromGraph L R (n/A.q) e (A.entry (n%A.q))

theorem test_card (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) :
    #(B.test A L R e n).indices ≤ #L := indices_card _ _ _ _

/-- For any finite target set, the joint image is controlled by possible
top sums times possible low graphs. It need not equal the number of integers. -/
theorem test_image (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (N : Finset ℕ)
    {K : ℕ} (hK : ∀ n ∈ N, n / A.q < K) :
    #(N.image (B.test A L R e)) ≤ K * #A.graphs := by
  have H : #(N.image (B.test A L R e)) ≤ #(range K ×ˢ A.graphs) := by
    refine card_le_card_of_surjOn (fun p ↦ B.fromGraph L R p.1 e p.2) ?_
    intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
    exact ⟨(n / A.q, A.entry (n % A.q)),
      mk_mem_product (mem_range.mpr (hK _ hn))
        (entry_mem A (Nat.mod_lt _ A.pos)), rfl⟩
  rwa [card_product, card_range] at H

theorem test_mean (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) (p : V → ℝ) :
    (B.test A L R e n).productMean p (B.test A L R e n).weight =
      ∑ i ∈ indices L R (n/A.q) e, ∑ u, ∑ v,
        p (B.left i.1 u) * p (B.right i.2 v) * A.entry (n%A.q) false e u v := by
  rw [test, fromGraph, BipartiteLabels.columnTest_mean]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [BipartiteLabels.tableMean, B.box_left (mem_indices.mp hi).2.1, B.box_right]
  rfl

theorem test_raw (A : Labeled α β) (L R : Finset ℕ) (e : Bool) (n : ℕ) (C : Finset V) :
    (B.test A L R e n).raw C =
      ∑ i ∈ indices L R (n/A.q) e, ∑ u, ∑ v,
        if B.left i.1 u ∈ C ∧ B.right i.2 v ∈ C then
          (A.entry (n%A.q) false e u v : ℝ) else 0 := by
  rw [test, fromGraph, BipartiteLabels.columnTest_raw]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [B.box_left (mem_indices.mp hi).2.1, B.box_right]
  rfl

/-- Point weights use exactly the variables appearing in this test. -/
def Encodes (A : Labeled α β) (L R : Finset ℕ) (p : V → ℝ)
    (f g : ℕ → ℝ) : Prop :=
  (∀ a ∈ L, ∀ x ∈ A.left, p (B.left a (A.l x)) = f (x+A.q*a)) ∧
    (∀ b ∈ R, ∀ y ∈ A.right, p (B.right b (A.r y)) = g (y+A.q*b))

omit [Fintype α] [Fintype β] in
theorem encodes_rounding {A : Labeled α β} {L R : Finset ℕ} {p : V → ℝ}
    {f g : ℕ → ℝ} (H : B.Encodes A L R p f g) {a b x y : ℕ}
    (ha : a ∈ L) (hb : b ∈ R) (hx : x ∈ A.left) (hy : y ∈ A.right) :
    p (B.left a (A.l x)) * p (B.right b (A.r y)) = f (x+A.q*a) * g (y+A.q*b) := by
  rw [H.1 a ha x hx, H.2 b hb y hy]

variable {B}
theorem Encodes.component {A : Labeled α β} {L R : Finset ℕ} {p : V → ℝ}
    {f g : ℕ → ℝ} (H : B.Encodes A L R p f g) {a b : ℕ}
    (ha : a ∈ L) (hb : b ∈ R) (t : ℕ) (e : Bool) :
    (∑ u, ∑ v, p (B.left a u) * p (B.right b v) * A.entry t false e u v) =
      A.component t e a b f g := by
  rw [A.weighted_entries t false e (fun u v ↦ p (B.left a u) * p (B.right b v))]
  refine sum_congr rfl fun r hr ↦ ?_
  have hp := (Block.mem_pairs.mp hr).1
  exact B.encodes_rounding H ha hb hp.1 hp.2

def selected (C : Finset V) (v : V) : ℝ := if v ∈ C then 1 else 0

theorem raw_selected (B : ColumnMaps α β V) (A : Labeled α β) (L R : Finset ℕ)
    (C : Finset V) (n : ℕ) (e : Bool) :
    (B.test A L R e n).raw C = (B.test A L R e n).productMean
      (selected C) (B.test A L R e n).weight := by
  rw [test_raw, test_mean]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hu : B.left i.1 u ∈ C <;> by_cases hv : B.right i.2 v ∈ C <;> simp [selected, hu, hv]

end ColumnMaps
end Erdos66.Digit
