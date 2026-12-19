module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteUniform.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Uniform

/-! Uniform finite experiments. The observation functions may depend
on every index of a finite family of tests. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {Ω I K J : Type*}

def uniform (Ω : Type*) [Fintype Ω] (_ : Ω) := (1 : ℝ) / Fintype.card Ω

section
variable [Fintype Ω]

theorem uniform_nonneg (x : Ω) : 0 ≤ uniform Ω x := by
  unfold uniform
  positivity

theorem uniform_sum [Nonempty Ω] : ∑ x, uniform Ω x = 1 := uniform_total Ω

theorem uniform_exists [Nonempty Ω] {E : Ω → Prop}
    (h : eventMass univ (uniform Ω) E < 1) : ∃ ω, ¬ E ω := by
  by_contra! he
  have he' : univ.filter E = (univ : Finset Ω) := filter_true_of_mem fun x _ ↦ he x
  rw [eventMass, he', uniform_sum] at h
  exact lt_irrefl _ h

theorem uniform_avoid [Nonempty Ω] (S : Finset J) (E : J → Ω → Prop)
    {q : ℝ} (he : ∀ j ∈ S, eventMass univ (uniform Ω) (E j) ≤ q)
    (hq : (S.card : ℝ) * q < 1) : ∃ ω, ∀ j ∈ S, ¬ E j ω := by
  have h := eventMass_union_bound (s := univ) (w := uniform Ω)
    (fun x _ ↦ uniform_nonneg x) S E
  have h' : eventMass univ (uniform Ω) (fun ω ↦ ∃ j ∈ S, E j ω) < 1 := by
    apply lt_of_le_of_lt (h.trans (sum_le_sum he))
    rwa [sum_const, nsmul_eq_mul]
  obtain ⟨ω,hω⟩ := uniform_exists h'
  exact ⟨ω,fun j hj hj' ↦ hω ⟨j,hj,hj'⟩⟩

theorem uniform_markov {E : Ω → Prop} {f : Ω → ℝ} {x q : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hx : 0 < x) (he : ∀ ω, E ω → x ≤ f ω)
    (hm : ∑ ω, uniform Ω ω * f ω ≤ q*x) :
    eventMass univ (uniform Ω) E ≤ q := by
  rw [← mul_le_mul_iff_left₀ hx, eventMass, sum_filter, sum_mul]
  refine le_trans (sum_le_sum ?_) hm
  intro ω _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (he ω h) (uniform_nonneg ω)
  · rw [zero_mul]
    exact mul_nonneg (uniform_nonneg ω) (hf ω)

end

variable [Fintype I] [Fintype K] [Nonempty K]

theorem uniform_choices {S : Finset J} (F : J → I → K → ℝ) (z : J → ℝ)
    {B t q : ℝ} (hb : 0 < B) (ht : 0 ≤ t)
    (hf : ∀ j ∈ S, ∀ i k, F j i k ∈ Set.Icc (0 : ℝ) B)
    (hm : ∀ j ∈ S, exp t * (∑ i, (∑ k, F j i k) / Fintype.card K) ≤ z j)
    (hz : ∀ j ∈ S, exp ((1-t)*(z j/B)) ≤ q) (hq : (S.card : ℝ) * q < 1) :
    ∃ x : I → K, ∀ j ∈ S, (∑ i, F j i (x i)) < z j := by
  obtain ⟨x,hx⟩ := uniform_avoid S (fun j (x : I → K) ↦ z j ≤ ∑ i, F j i (x i))
    (fun j hj ↦ (uniform_upper_tail hb (hf j hj) ht (hm j hj)).trans (hz j hj)) hq
  exact ⟨x,fun j hj ↦ lt_of_not_ge (hx j hj)⟩

end Erdos66.Remote
