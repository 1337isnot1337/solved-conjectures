import MetricLinesSharp

/-! Statement audit with pairwise distance comparisons and a subtype of all subsets. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

namespace Audit

/-- Every distance is at most twice every positive distance. -/
def Aspect (X : Type*) [MetricSpace X] :=
  ∀ a b c d : X, c ≠ d → dist a b ≤ 2 * dist c d

/-- A set defined by two distinct endpoints and all three betweenness tests. -/
def IsLine {X : Type*} [MetricSpace X] (S : Set X) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x, x ∈ S ↔ x = a ∨ x = b ∨
    dist a x + dist x b = dist a b ∨ dist x a + dist a b = dist x b ∨
    dist a b + dist b x = dist a x

def count (X : Type*) [Fintype X] [MetricSpace X] :=
  Fintype.card {S : Set X // IsLine S}

variable {X : Type*} [Fintype X] [MetricSpace X]

theorem aspect_iff (hn : 2 ≤ Fintype.card X) :
    Aspect X ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ u v : X, u ≠ v → δ ≤ dist u v ∧ dist u v ≤ 2 * δ := by
  constructor
  · intro h
    have nt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    let P := (univ ×ˢ univ).filter fun p : X × X => p.1 ≠ p.2
    have hp : P.Nonempty := ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_univ _, mem_univ _⟩, hxy⟩⟩
    obtain ⟨p, pm, lo⟩ := exists_min_image P (fun q => dist q.1 q.2) hp
    have ne : p.1 ≠ p.2 := (mem_filter.mp pm).2
    exact ⟨dist p.1 p.2, dist_pos.mpr ne, fun u v huv =>
      ⟨lo (u, v) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, huv⟩),
        h u v p.1 p.2 ne⟩⟩
  · rintro ⟨δ, _, h⟩ a b c d cd
    by_cases ab : a = b
    · rw [ab, dist_self]
      exact mul_nonneg (by norm_num) dist_nonneg
    · exact (h a b ab).2.trans (mul_le_mul_of_nonneg_left (h c d cd).1 (by norm_num))

omit [Fintype X] in
theorem test (a b x : X) :
    (x = a ∨ x = b ∨ dist a x + dist x b = dist a b ∨
      dist x a + dist a b = dist x b ∨ dist a b + dist b x = dist a x) ↔ x ∈ line a b := by
  simp only [dist_comm x b, dist_comm x a, add_comm (dist a x) (dist a b)]
  constructor
  · rintro (rfl|rfl|p|p|p)
    · exact left_mem ..
    · exact right_mem ..
    · exact .inl p.symm
    · exact .inr (.inr p.symm)
    · exact .inr (.inl p.symm)
  · rintro (p|p|p)
    · exact .inr (.inr (.inl p.symm))
    · exact .inr (.inr (.inr (.inr p.symm)))
    · exact .inr (.inr (.inr (.inl p.symm)))

theorem count_eq (X : Type*) [Fintype X] [MetricSpace X] : count X = #(lines X) := by
  unfold count
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext S
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, b, ne, h⟩
    have e : S = line a b := Set.ext fun x => (h x).trans (test a b x)
    exact e.symm ▸ line_mem ne
  · intro h
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp h
    exact ⟨a, b, (mem_filter.mp hp).2, fun x => (test a b x).symm⟩

/-- Direct restatement without the scale, the generator image or Attained. -/
theorem checked {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ,
      (∃ (Y : Type) (_ : Fintype Y) (_ : MetricSpace Y),
        Fintype.card Y = n ∧ Aspect Y ∧ count Y = m) ∧
      (∀ (Y : Type) [Fintype Y] [MetricSpace Y],
        Fintype.card Y = n → Aspect Y → m ≤ count Y) ∧
      n^4 ≤ 448^4 * m^3 ∧ m^3 ≤ 18^3 * n^4 := by
  obtain ⟨m, ⟨Y, fy, my, cy, h, ey⟩, least, l, u⟩ := sharp_order hn
  refine ⟨m, ⟨Y, fy, my, cy, (aspect_iff (hn.trans cy.ge)).mpr h,
    (count_eq Y).trans ey⟩, ?_, l, u⟩
  intro Z fz mz cz hz
  exact least (count Z) ⟨Z, fz, mz, cz, (aspect_iff (hn.trans cz.ge)).mp hz, (count_eq Z).symm⟩

end Audit
end MetricLines
