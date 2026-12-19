module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsColumnTest.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsConvolution
public import Conjectures.Erdos66RemoteGraph
public import Conjectures.Erdos66Columns

/-! Deterministic inputs to the near-scale probability estimate. -/

@[expose] public section

open Real Finset
open scoped Classical
noncomputable section

namespace Erdos66.BipartiteLabels

variable {α β V I : Type*}

def tableMean (A : BipartiteLabels α β V) (p : V → ℝ) (m : α → β → ℕ) :=
  ∑ a ∈ A.left, ∑ b ∈ A.right, p (A.l a) * p (A.r b) * m a b

theorem heavyMean (A : BipartiteLabels α β V) (p : V → ℝ) (m : α → β → ℕ) :
    (∑ e ∈ A.edges m, (∏ v ∈ e, p v) * (if A.weight m e ≤ 1 then 0 else A.weight m e)) =
      A.tableMean p (fun a b ↦ Digit.repeated (m a b)) := by
  rw [A.sum_edges m]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [A.weight_pair m ha hb, prod_pair (A.sep _ ha _ hb)]
  by_cases h : m a b ≤ 1
  · have h' : (m a b : ℝ) ≤ 1 := by exact_mod_cast h
    simp [Digit.repeated, h, h']
  · have h' : ¬(m a b : ℝ) ≤ 1 := by exact_mod_cast h
    have hpos : 0 < m a b := by omega
    simp [Digit.repeated, h, h', hpos]

def columnTest (J : Finset I) (A : I → BipartiteLabels α β V) (m : I → α → β → ℕ) :
    ColumnTest I V where
  indices := J
  edges i := (A i).edges (m i)
  weight i := (A i).weight (m i)

theorem columnTest_mean (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (p : V → ℝ) :
    (columnTest J A m).productMean p (columnTest J A m).weight =
      ∑ i ∈ J, (A i).tableMean p (m i) :=
  sum_congr rfl fun i _ ↦ (A i).weightedMean (m i) p

theorem columnTest_heavy (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (p : V → ℝ) :
    (columnTest J A m).productMean p (columnTest J A m).heavy =
      ∑ i ∈ J, (A i).tableMean p (fun a b ↦ Digit.repeated (m i a b)) :=
  sum_congr rfl fun i _ ↦ (A i).heavyMean p (m i)

theorem columnTest_raw (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) (C : Finset V) :
    (columnTest J A m).raw C =
      ∑ i ∈ J, ∑ a ∈ (A i).left, ∑ b ∈ (A i).right,
        if (A i).l a ∈ C ∧ (A i).r b ∈ C then (m i a b : ℝ) else 0 :=
  sum_congr rfl fun i _ ↦ (A i).graphWeight_eq (m i) C

theorem second_bound {J : Finset I} {f g : I → ℝ} {M R D : ℝ}
    (hf : ∀ i ∈ J, 0 ≤ f i) (hfg : ∀ i ∈ J, f i ≤ g i)
    (hm : (∑ i ∈ J, g i) ≤ M) (hsmall : ∀ i ∈ J, g i ≤ exp (-R))
    (hd : 3 * M * exp (-R) ≤ exp (-D)) :
    (∑ i ∈ J, f i * (f i + 2 * exp (-R))) ≤ exp (-D) := by
  calc
    _ ≤ ∑ i ∈ J, g i * (3 * exp (-R)) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hs := (hfg i hi).trans (hsmall i hi)
      have hp := hf i hi
      exact mul_le_mul (hfg i hi) (by linarith) (by positivity) (hp.trans (hfg i hi))
    _ ≤ M * (3 * exp (-R)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by linarith

/-- This passes from directed multiplicities to the hypotheses on the
actual undirected graph. The second moment budget is derived here. -/
theorem columnTest_valid (J : Finset I) (A : I → BipartiteLabels α β V)
    (m : I → α → β → ℕ) {p : V → ℝ} {U : Finset V} {B M H R D : ℝ}
    (hp : ∀ v ∈ U, 0 ≤ p v)
    (hsub : ∀ i ∈ J, (A i).vertices ⊆ U)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i).vertices (A j).vertices)
    (hb : ∀ i ∈ J, ∀ a ∈ (A i).left, ∀ b ∈ (A i).right, (m i a b : ℝ) ≤ B)
    (hm : (∑ i ∈ J, (A i).tableMean p (m i)) ≤ M)
    (hh : (∑ i ∈ J, (A i).tableMean p (fun a b ↦ Digit.repeated (m i a b))) ≤ H)
    (hsmall : ∀ i ∈ J, (A i).tableMean p (m i) ≤ exp (-R))
    (hl : ∀ i ∈ J, ∀ a ∈ (A i).left, (∑ b ∈ (A i).right,
      p ((A i).r b) * m i a b) ≤ exp (-R))
    (hr : ∀ i ∈ J, ∀ b ∈ (A i).right, (∑ a ∈ (A i).left,
      p ((A i).l a) * m i a b) ≤ exp (-R))
    (hd : 3 * M * exp (-R) ≤ exp (-D)) :
    (columnTest J A m).Valid U p (fun i ↦ (A i).vertices) B M H R D := by
  have h0 (i) (hi : i ∈ J) (v) (hv : v ∈ (A i).vertices) : 0 ≤ p v := hp v (hsub i hi hv)
  have hc (i) (hi : i ∈ J) : graphMean ((A i).edges (m i)) p ≤ (A i).tableMean p (m i) :=
    (A i).graphMean_le (m i) p (h0 i hi)
  refine ⟨hsub, hdis, fun i _ ↦ (A i).twoGraph (m i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi e he
    have H' := (A i).weight_bounds (m i) (hb i hi) e he
    exact ⟨zero_le_one.trans H'.1, H'.2⟩
  · rw [columnTest_mean]
    exact hm
  · rw [columnTest_heavy]
    exact hh
  · exact fun i hi ↦ (hc i hi).trans (hsmall i hi)
  · exact fun i hi v _ ↦ (A i).neighborMass_le (m i) p (h0 i hi) (exp_pos _).le
      (hl i hi) (hr i hi) v
  · refine second_bound ?_ hc hm hsmall hd
    intro i hi
    exact sum_nonneg fun e he ↦ prod_nonneg fun v hv ↦
      h0 i hi v (((A i).twoGraph (m i)).contained e he hv)

end Erdos66.BipartiteLabels
