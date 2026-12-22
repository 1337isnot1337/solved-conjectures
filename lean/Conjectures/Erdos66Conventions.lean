module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Conventions.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Counting

/-! Exact comparison with the strictly increasing convention and a
check that every positive limit requires an infinite set. -/

@[expose] public section
open Filter Finset
open scoped Classical Topology
namespace Erdos66

theorem split_ordered (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card +
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card := by
  let S := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let U := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)
  let T := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
  let V := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
  have hv : V.card = T.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [V,T,add_comm,and_left_comm]
  have hu : U ∪ V = S := by
    ext p
    simp only [U,V,S,mem_union,mem_filter]
    grind
  have hd : Disjoint U V := disjoint_left.mpr fun _ h h' ↦
    (mem_filter.mp h').2.2.2.not_ge (mem_filter.mp h).2.2.2
  change S.card = U.card + T.card
  rw [← hu,card_union_of_disjoint hd,hv]

theorem strict_of_ordered {A : Set ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)).card : ℝ) / Real.log n)
      atTop (𝓝 (c / 2)) := by
  have h' := h.sub (unordered_of_ordered h)
  rw [show c-c/2=c/2 by ring] at h'
  apply h'.congr'
  filter_upwards with n
  rw [split_ordered,Nat.cast_add,add_div]
  ring

theorem infinite_of_ordered {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    A.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (b+b)).and (h.eventually (lt_mem_nhds hc))).exists
  have he : ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun p hp ↦ ?_)
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    exact hn.not_ge ((mem_antidiagonal.mp hp).symm.trans_le (Nat.add_le_add (hb h₁) (hb h₂)))
  simp [he] at hn'

end Erdos66
