import Conjectures.CliqueFreePackingBoardFailure

/-!
# Simultaneous control by the local lemma

A board needs independence from the joint event that distant boards
succeed. This follows from disjoint sets of flags. The probability
condition uses a bound on the number of nearby boards only.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

private theorem bad_iff {Ω B : Type} [Fintype Ω] {test : B → Ω → Prop} {i : B} {σ : Ω} :
    σ ∈ bad test i ↔ ¬test i σ :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq I]

theorem joint_tests {q : I → ℝ} {test : B → (I → Bool) → Prop}
    (hw : ∀ σ, 0 ≤ law q σ) (flags : B → Finset I) (near : B → Finset B) (degree : ℕ)
    (count : ∀ t, (near t).card ≤ degree)
    (separate : ∀ t s, s ∉ near t → Disjoint (flags t) (flags s))
    (reads : ∀ t σ σ', (∀ i ∈ flags t, σ i = σ' i) → test t σ → test t σ')
    (rare : ∀ t, 4*((degree:ℝ)+1)*prob (law q) (bad test t) ≤ 1) :
    ∃ σ, ∀ t, test t σ := by
  refine Sampling.symmetric (ok:=test) hw (law_sum q) near degree count ?_ rare
  intro t T _ hd
  have left (σ σ' : I → Bool) (agree : ∀ i ∈ flags t, σ i = σ' i) (h : σ ∈ bad test t) :
      σ' ∈ bad test t :=
    bad_iff.mpr fun h' => (bad_iff.mp h) (reads t σ' σ (fun i hi => (agree i hi).symm) h')
  have right (σ σ' : I → Bool) (agree : ∀ i ∉ flags t, σ i = σ' i) (h : σ ∈ avoid test T) :
      σ' ∈ avoid test T := by
    refine mem_avoid.mpr fun s hs => reads s σ σ' ?_ (mem_avoid.mp h s hs)
    intro i hi
    have disj := separate t s (fun hn => disjoint_left.mp hd hs hn)
    exact agree i (fun he => disjoint_left.mp disj he hi)
  have eq : prob (law q) (bad test t ∩ avoid test T) =
      prob (law q) (bad test t) * prob (law q) (avoid test T) :=
    law_independent q (flags t) _ _ left right
  convert eq using 1
  congr 1
  ext σ
  simp only [mem_inter]

variable {A V : Type} [Fintype A] [Fintype V] {k : ℕ}
    [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {G : SimpleGraph V} {D : B → Board k V}
    {x q b : Cell B k V → ℝ} {J : Cell B k V → Finset A}
    {d : Adjustment (Cell B k V) A}
    {θ τ p Λ μ U L P H C K r u α E m n β : ℝ}

/-- The scalar estimates can be checked uniformly in the current
order of a board. No estimate depends on the total number of boards. -/
theorem simultaneous_tests (h : ∀ t, BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (row_mass : ∀ t, ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ)
    (s : ∀ t, TestBounds (D t).rows.card k K θ τ p Λ μ U L P H r u α E m n β)
    (flags : B → Finset ((A ⊕ Cell B k V) ⊕ Cell B k V))
    (near : B → Finset B) (degree : ℕ)
    (count : ∀ t, (near t).card ≤ degree)
    (separate : ∀ t t', t' ∉ near t → Disjoint (flags t) (flags t'))
    (reads : ∀ t σ σ', (∀ i ∈ flags t, σ i = σ' i) →
      boardGood G D t x q d J b K θ τ p Λ r u E σ →
      boardGood G D t x q d J b K θ τ p Λ r u E σ')
    (rare : ∀ t, 4*((degree:ℝ)+1)*
      boardError (D t).rows.card θ τ p Λ μ U L P H r u α E m n β ≤ 1) :
    ∃ σ, ∀ t, boardGood G D t x q d J b K θ τ p Λ r u E σ := by
  cases isEmpty_or_nonempty B with
  | inl h₀ => exact ⟨fun _ => false,fun t => (h₀.false t).elim⟩
  | inr h₀ =>
    obtain ⟨t₀⟩ := h₀
    refine joint_tests (h t₀).nonneg flags near degree count separate reads ?_
    intro t
    exact le_trans (mul_le_mul_of_nonneg_left ((h t).failure (row_mass t) (s t))
      (by positivity)) (rare t)

end
end CliqueFreePacking.Drift
