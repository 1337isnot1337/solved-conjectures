import StarVariable
import StarSingle
import StarRigidLink

/-!
# Equality in the rounded support bound at every remainder

Represent an uncovered (i+1)-set by a block of its own. This lets the
two residue ranges share one incidence argument, even when r=i+1+t.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {V : Finset A}
  {B E : Finset (Finset A)} {i t r : ℕ}

private theorem width_cases (n : ℕ) :
    i + shortWidth n (t+1) (r-i) = i+1 ∨ r ≤ i + shortWidth n (t+1) (r-i) := by
  unfold shortWidth
  split <;> omega

theorem ShortLinks.blocks_of_rounded (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (eq : E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i)) :
    ∃ B, RoundedBlocks V B i t r ∧ E = B.biUnion (powersetCard r) := by
  obtain ⟨B, inside, shapes, cover, shadow⟩ := variable_blocks_all
    (i := i+1) u sub gap fit (width_cases (V.card-i)) (cap.rigid_link_all u gap fit V sub eq)
  refine ⟨B, ⟨inside, shapes, cover, ?_⟩, shadow⟩
  intro P pv hp
  have count := cap.rounded_local_eq u gap V sub eq P pv hp
  rw [shadow] at count
  exact (residue_count_iff inside shapes cover gap fit P pv hp).mp count

/-- The r-shadow of the displayed blocks has bounded link support. -/
theorem RoundedBlocks.short (d : RoundedBlocks V B i t r) :
    ShortLinks (B.biUnion (powersetCard r)) (i+1) t := by
  intro P hp
  by_cases pv : P ⊆ V
  · obtain ⟨X, ⟨hx, px⟩, only⟩ := d.cover P pv hp
    have small : X.card ≤ i+1+t := by
      have modlt : (V.card-i) % (t+1) < t+1 := Nat.mod_lt _ (Nat.succ_pos t)
      rcases d.shapes X hx with size | size
      · exact size.le
      unfold shortWidth at size
      split at size <;> omega
    refine (card_le_card (t := X \ P) ?_).trans (by rw [card_sdiff_of_subset px, hp]; omega)
    intro v hv
    obtain ⟨inLink, out⟩ := mem_sdiff.mp hv
    obtain ⟨F, hF, vf⟩ := mem_biUnion.mp inLink
    obtain ⟨hf, pf⟩ := mem_filter.mp hF
    obtain ⟨Y, hy, fy⟩ := mem_biUnion.mp hf
    have fy := (mem_powersetCard.mp fy).1
    rw [← only Y ⟨hy, pf.trans fy⟩]
    exact mem_sdiff.mpr ⟨fy vf, out⟩
  have empty : (B.biUnion (powersetCard r)).filter (P ⊆ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro F hf
    obtain ⟨hf, pf⟩ := mem_filter.mp hf
    obtain ⟨X, hx, fx⟩ := mem_biUnion.mp hf
    exact pv (pf.trans ((mem_powersetCard.mp fx).1.trans (d.inside X hx)))
  simp [empty]

theorem RoundedBlocks.attain (d : RoundedBlocks V B i t r) (gap : i+3 ≤ r)
    (fit : r ≤ i+1+t) :
    let E := B.biUnion (powersetCard r)
    Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, e ⊆ V) ∧
      E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i) := by
  intro E
  have u : Uniform E r := by
    intro e he
    obtain ⟨_, _, mem⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp mem).2
  have sub (e) (he : e ∈ E) : e ⊆ V := by
    obtain ⟨X, hx, mem⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp mem).1.trans (d.inside X hx)
  refine ⟨u, d.short, sub, ?_⟩
  rw [← sum_linkDegree_on u i V sub]
  have all (P) (h : P ∈ powersetCard i V) :
      linkDegree E P = rounded (V.card-i) (t+1) (r-i) := by
    obtain ⟨pv, hp⟩ := mem_powersetCard.mp h
    exact (residue_count_iff d.inside d.shapes d.cover gap fit P pv hp).mpr (d.count P pv hp)
  rw [sum_congr rfl all, sum_const, card_powersetCard, smul_eq_mul]

/-- A complete description of all equality families, including the
case of an empty shadow and the packing endpoint r=i+1+t. -/
theorem rounded_iff (gap : i+3 ≤ r) (fit : r ≤ i+1+t) :
    (Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, e ⊆ V) ∧
      E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i)) ↔
    ∃ B, RoundedBlocks V B i t r ∧ E = B.biUnion (powersetCard r) := by
  constructor
  · rintro ⟨u, cap, sub, eq⟩
    exact cap.blocks_of_rounded u gap fit V sub eq
  rintro ⟨B, d, rfl⟩
  exact d.attain gap fit

end Stars
