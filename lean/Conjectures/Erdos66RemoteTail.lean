module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteTail.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteTiny

/-! A single upper-tail bound for the actual ordered convolution in §7.
The old side is unrestricted on [0,Z) for the estimate of its tiny part. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

def ReadLeft (A : BipartiteLabels α β V) (X : α → Finset ℕ) (C : Finset V)
    (M : Set ℕ) (Z t : ℕ) : Prop :=
  ∀ x ∈ M, Z ≤ x → x < t → ∃ a ∈ A.left, x ∈ X a ∧ A.l a ∈ C

theorem large_conv_le {A : BipartiteLabels α β V} {X : α → Finset ℕ} {Y : β → Finset ℕ}
    {M : Set ℕ} {C : Finset V} {Z t u v : ℕ}
    (hl : ReadLeft A X C M Z t) (hr : ReadRight A Y C M u v) (n : ℕ) :
    conv (cut (memWeight M) Z t) (cut (memWeight M) u v) n ≤
      graphWeight (A.edges (multiplicity X Y n)) C (A.weight (multiplicity X Y n)) := by
  rw [conv_cut_eq_card, A.graphWeight_eq]
  let S := fun a b ↦ if A.l a ∈ C ∧ A.r b ∈ C then sumPairs (X a) (Y b) n else ∅
  have hh : cutPairs M Z t u v n ⊆ A.left.biUnion (fun a ↦ A.right.biUnion (S a)) := by
    intro z hz
    obtain ⟨he, ⟨hx, hz, ht⟩, hy, hu, hv⟩ := mem_filter.mp hz
    obtain ⟨a, ha, hax, hac⟩ := hl _ hx hz ht
    obtain ⟨b, hb, hby, hbc⟩ := hr _ hy hu hv
    refine mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, ?_⟩⟩
    simp only [S, hac, hbc, and_self, ↓reduceIte]
    exact mem_sumPairs.mpr ⟨⟨hax, hby⟩, mem_antidiagonal.mp he⟩
  have hcard : (cutPairs M Z t u v n).card ≤ ∑ a ∈ A.left, ∑ b ∈ A.right, (S a b).card :=
    (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
  refine (Nat.cast_le.mpr hcard).trans_eq ?_
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  unfold S multiplicity
  split_ifs <;> simp

theorem far_vanish (M : Set ℕ) {t u v n : ℕ} (ht : t ≤ v) (hn : 2*v ≤ n) :
    conv (cut (memWeight M) 0 t) (cut (memWeight M) u v) n = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  have he := mem_antidiagonal.mp hz
  unfold cut
  split_ifs <;> first | omega | simp

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
  (D : DyadicBlocks A p s I J) {X : α → Finset ℕ} {Y : β → Finset ℕ}
  {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
  {U : Finset V} {Z t u v : ℕ} {T B P P₀ R R₀ q : ℝ}

theorem tiny_mass_le (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hq : 0 ≤ q) (hp : ∀ b ∈ A.right, p (A.r b) ≤ q)
    (hz : (Z : ℝ) * q ≤ exp (-R₀)) (n : ℕ) :
    (∑ x ∈ tinyVertices A Y Z n, p x) ≤ exp (-R₀) := by
  refine le_trans (sum_by_card hq (Nat.cast_le.mpr (tinyVertices_card A hY Z n)) ?_) hz
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  exact hp b (mem_filter.mp hb).1

/-- Uniform in the integer target n. The large dyadic rectangles appear
in one graph, with a separate estimate only for the tiny initial interval. -/
theorem stage_tail
    (law : SelectionLaw samples w C U p) (hU : A.vertices ⊆ U)
    (hz : Z ≤ t) (ht : t ≤ v)
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v)
    (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hP : 0 ≤ P) (hP₀ : 0 ≤ P₀)
    (hrect : ∀ n < 2*v, D.tables (multiplicity X Y n) T B P)
    (hc : ∀ n < 2*v, ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ P₀)
    (hm : (∑ i ∈ D.older, ∑ j ∈ D.later, B*s^2*√(D.gap i j)) ≤ exp (-R))
    (hrow : ∀ i ∈ D.older, (∑ j ∈ D.later, B*s*√(D.gap i j)) ≤ exp (-R))
    (hcol : (∑ i ∈ D.older, P*s*(1/√(D.u i) + 1/T)) ≤ exp (-R))
    (hq : 0 ≤ q) (hp : ∀ b ∈ A.right, p (A.r b) ≤ q)
    (hsmall : (Z : ℝ)*q ≤ exp (-R₀)) (k r : ℕ) :
    eventMass samples w (fun ω ↦ ∃ n : ℕ,
      (k : ℝ)*P₀ + (↑(2 * (r+1)^2 : ℕ) : ℝ)*P <
        conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      (↑(2*v : ℕ) : ℝ) * (exp (-(k : ℝ)*R₀) + 3*exp (-(↑(r+1 : ℕ) : ℝ)*R)) := by
  let E := fun n ω ↦ k ≤ (tinyVertices A Y Z n ∩ C ω).card
  let F := fun n ω ↦ (↑(2 * (r+1)^2 : ℕ) : ℝ)*P <
    graphWeight (A.edges (multiplicity X Y n)) (C ω) (A.weight (multiplicity X Y n))
  calc
    _ ≤ eventMass samples w (fun ω ↦ ∃ n ∈ range (2*v), E n ω ∨ F n ω) := by
      apply eventMass_mono law.nonneg
      rintro ω hω ⟨n, hn⟩
      have hnv : n < 2*v := by
        by_contra! hv
        rw [far_vanish _ ht hv] at hn
        exact not_lt_of_ge (by positivity) hn
      refine ⟨n, mem_range.mpr hnv, ?_⟩
      by_contra! he
      have h₁ := tiny_conv_le (hr ω hω) hP₀ (hc n hnv)
      have h₂ := large_conv_le (hl ω hω) (hr ω hω) n
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lt_of_not_ge he.1).le) hP₀)
      have h₄ := h₂.trans (le_of_not_gt he.2)
      rw [cut_split (memWeight (M ω)) (Nat.zero_le Z) hz, conv_add_left] at hn
      exact not_lt_of_ge (add_le_add h₃ h₄) hn
    _ ≤ _ := eventMass_union_bound law.nonneg (range (2*v)) (fun n ω ↦ E n ω ∨ F n ω)
    _ ≤ _ := by
      conv_rhs => rw [← card_range (2*v), ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun n hn ↦ (eventMass_or law.nonneg (E n) (F n)).trans ?_
      refine add_le_add ?_ (D.tail_le law hU (hrect n (mem_range.mp hn)) hP hm hrow hcol r)
      exact law.many_selected_exp ((tinyVertices_sub A Y Z n).trans hU)
        (tiny_mass_le hY hq hp hsmall n) k

end DyadicBlocks
end Erdos66.Remote
