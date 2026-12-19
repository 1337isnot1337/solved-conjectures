module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteStage.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteExponents

/-! A quantitative version of (21). The failure probability is bounded
after taking the union over every target in the stage. -/

@[expose] public section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

variable {α β V I J Ω : Type*}

namespace DyadicBlocks

variable {A : BipartiteLabels α β V} {p : V → ℝ} {s : ℝ}
    (D : DyadicBlocks A p s I J) {X : α → Finset ℕ} {Y : β → Finset ℕ}
    {M : Ω → Set ℕ} {C : Ω → Finset V} {samples : Finset Ω} {w : Ω → ℝ}
    {U : Finset V} {Z t u v : ℕ} {T B P h : ℝ}

/-- A single estimate with all dyadic bands, both kinds of losses, the tiny
initial interval, and the integer targets accounted for. Here h^100 = log u. -/
theorem stage_exponential
    (law : SelectionLaw samples w C U p) (hU : A.vertices ⊆ U)
    (hz : Z ≤ t) (ht : t ≤ v)
    (hl : ∀ ω ∈ samples, ReadLeft A X (C ω) (M ω) Z t)
    (hr : ∀ ω ∈ samples, ReadRight A Y (C ω) (M ω) u v)
    (hY : Set.PairwiseDisjoint (A.right : Set β) Y)
    (hh : 10 ≤ h)
    (hn₁ : (D.older.card : ℝ) ≤ exp (h^10)) (hn₂ : (D.later.card : ℝ) ≤ exp (h^10))
    (hs : s ≤ exp (h^10)) (hB : B ∈ Set.Icc 0 (exp (h^10))) (hP : P ∈ Set.Icc 0 (h^5))
    (hu : ∀ i ∈ D.older, exp (h^78) ≤ D.u i)
    (hgap : ∀ i ∈ D.older, ∀ j ∈ D.later, √(D.gap i j) ≤ exp (-(h^90)))
    (hT : exp (h^96) ≤ T)
    (hrect : ∀ n < 2*v, D.tables (multiplicity X Y n) T B P)
    (hc : ∀ n < 2*v, ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ h^5)
    (hp : ∀ b ∈ A.right, p (A.r b) ≤ exp (-(h^90)))
    (hZ : (Z : ℝ) ≤ exp (h^80)) (hv : (↑(2*v : ℕ) : ℝ) ≤ exp (2*h^100)) :
    eventMass samples w (fun ω ↦ ∃ n : ℕ, 10*h^85 <
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      exp (-(2*h^100)) := by
  have h0 : 0 ≤ h := by linarith
  obtain ⟨hm, ho, hi⟩ := scalar_gaps hh ⟨(exp_pos (h^10)).le, le_rfl⟩ hB hP
    ⟨D.s_nonneg, hs⟩
  obtain ⟨h₁, h₂, h₃⟩ := D.scalar_tests (exp_pos _).le hB.1 hP.1
    (exp_pos _).le (exp_pos _).le hn₁ hn₂ hgap
    (fun i hi ↦ inverse_losses hh (hu i hi) hT) hm ho hi
  have hsmall := small_exponent hh hZ ⟨(exp_pos (-(h^90))).le, le_rfl⟩
  have hb := D.stage_tail law hU hz ht hl hr hY hP.1 (pow_nonneg h0 5)
    hrect hc h₁ h₂ h₃ (exp_pos _).le hp hsmall (threshold h 20) ⌊h^40⌋₊
  apply le_trans _ (hb.trans (probability_le hh hv))
  apply eventMass_mono law.nonneg
  rintro ω _ ⟨n, hn⟩
  exact ⟨n, lt_of_le_of_lt (cost_le hh le_rfl hP.2) hn⟩

end DyadicBlocks

/-- This is the third inequality of StageGood, simultaneously for every n. -/
theorem far_stage_good {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ ω ∈ s, 0 ≤ w ω)
    {M : Ω → Set ℕ} {t u v : ℕ} {ε h : ℝ}
    (hu : 0 < (u : ℝ)) (hl : h^100 = log (u : ℝ)) (he : 10*h^85 ≤ ε*h^100)
    (hb : eventMass s w (fun ω ↦ ∃ n : ℕ, 10*h^85 <
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n) ≤
      exp (-(2*h^100))) :
    eventMass s w (fun ω ↦ ¬∀ n : ℕ,
      conv (cut (memWeight (M ω)) 0 t) (cut (memWeight (M ω)) u v) n ≤ ε * log (u : ℝ))
      ≤ 1 / (u : ℝ)^2 := by
  have hprob : exp (-(2*h^100)) = 1 / (u : ℝ)^2 := by
    rw [hl, exp_neg, ← one_div, two_mul, exp_add, exp_log hu, sq]
  refine le_trans ?_ (hb.trans_eq hprob)
  apply eventMass_mono hw
  intro ω _ h
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact ⟨n, lt_of_le_of_lt (he.trans_eq (by rw [hl])) (lt_of_not_ge hn)⟩

end Erdos66.Remote
