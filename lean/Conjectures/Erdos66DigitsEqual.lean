module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsEqual.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsApply

/-! Equal-column self pairs. The loop bound uses no probability. The
remaining graph is simple after discarding the order of its edges. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem sum_le_one_term {I : Type*} {A : Finset I} {f : I → ℝ} {M : ℝ}
    (hA : #A ≤ 1) (hM : 0 ≤ M) (h : ∀ i ∈ A, f i ≤ M) : (∑ i ∈ A, f i) ≤ M := by
  refine le_trans (sum_le_sum h) ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hM (by exact_mod_cast hA)

namespace NearData
variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

def diagEdges (N : NearData V q) (n : ℕ) (j : Bool × ℕ) :=
  Diagonal.edges (N.map.left j.2) ((N.A.table N.B).entry (n%q) false j.1)

def many (N : NearData V q) (t n : ℕ) (C : Finset V) :=
  ∃ j ∈ selfIndices (Ico N.a N.b) (n/q),
    2*(t+1)^2 ≤ #(presentEdges (N.diagEdges n j) C)

theorem Self.mass_bound (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) {j : Bool × ℕ} (hj : j ∈ selfIndices (Ico N.a N.b) (n/q)) :
    N.diagMass p n j ≤ exp (-T.R) := by
  have ha := (mem_selfIndices.mp hj).1
  have hk := ht.columns
  have hb := hd.bounded hs hc (by omega)
  have he : (N.A.table N.B).mean = N.A.scale^2 := by rw [← h.1, N.A.scale_sq]
  have hpos := zero_lt_one.trans_le hd.data.left
  have hm : 0 < (N.A.table N.B).mean := he.symm ▸ (sq_pos_of_pos hpos)
  have h₀ := (hd.data.profile.supported n j.1).2
  let Z := c*(64*L)/κ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  refine le_trans (mass_le hm hZ h₀ ?_) ht.small
  intro x y _
  have hxy := mul_le_mul (hb.left _ ha x) (hb.left _ ha y)
    (hb.nonneg _ (hb.mem_left _ ha y)) (hb.left_nonneg)
  refine (mul_le_mul_of_nonneg_left hxy hm.le).trans_eq ?_
  rw [he]
  change N.A.scale^2 * (√Z/N.A.scale * (√Z/N.A.scale)) = Z
  field_simp
  rw [sq_sqrt hZ]

theorem Self.graph_bounds (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) {j : Bool × ℕ} (hj : j ∈ selfIndices (Ico N.a N.b) (n/q)) :
    TwoGraph (N.diagEdges n j) S ∧ graphMean (N.diagEdges n j) p ≤ exp (-T.R) ∧
      ∀ v ∈ S, neighborMass (N.diagEdges n j) p v ≤ exp (-T.R) := by
  have ha := (mem_selfIndices.mp hj).1
  have hk := ht.columns
  have hb := hd.bounded hs hc (by omega)
  have hi := N.map.left_inj j.2
  have hm := hb.mem_left _ ha
  have h₀ := fun u ↦ hb.nonneg _ (hm u)
  refine ⟨Diagonal.twoGraph _ _ hi hm,
    (Diagonal.graphMean_le _ _ hi h₀).trans (h.mass_bound hd hs hc hL ht n hj), ?_⟩
  intro v _
  refine Diagonal.neighbor_le _ _ hi h₀ (exp_pos _).le ?_ v
  intro a
  have hq : n%q < (N.A.table N.B).q := Nat.mod_lt _ N.A.pos
  have hu := hd.data.degree.left_sum hq false j.1 a
  have hv := hd.data.degree.right_sum hq false j.1 a
  rw [← congrArg Tile.scale h.1] at hu
  have hu' := row_expectation hb.left_nonneg (hb.left _ ha) hu
  have hv' := row_expectation hb.left_nonneg (hb.left _ ha) hv
  have hpos := zero_lt_one.trans_le hd.data.left
  have H : √(c*(64*L)/κ) / N.A.scale * (P*N.A.scale) = P*√(c*(64*L)/κ) := by field_simp
  refine (add_le_add hu' hv').trans ?_
  rw [H, ← two_mul]
  exact ht.degree

theorem Self.many_tail (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) (n : ℕ) :
    eventMass S.powerset (bernoulliWeight S p) (N.many T.t n) ≤
      3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R) := by
  have law := bernoulli_law S p hs.prob
  refine (eventMass_union_bound law.nonneg (selfIndices (Ico N.a N.b) (n/q))
    (fun j C ↦ 2*(T.t+1)^2 ≤ #(presentEdges (N.diagEdges n j) C))).trans ?_
  refine sum_le_one_term (selfIndices_card _ _) (by positivity) ?_
  intro j hj
  obtain ⟨hg,hm,hn⟩ := h.graph_bounds hd hs hc hL ht n hj
  exact law.many_edges_exp hg hm hn T.t

theorem Self.loop_bound (h : N.Self P) (n : ℕ) (e : Bool) :
    ((N.A.table N.B).rowTally Eq (n%q) false e : ℝ) ≤ P := by
  have H := h.2.2.2.2.2 _ (Nat.mod_lt n N.A.pos) false
  exact (Nat.cast_le.mpr ((N.A.table N.B).rowTally_tally Eq (n%q) false e)).trans H

theorem Self.diagonal_error (h : N.Self P)
    (hd : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    (n : ℕ) (C : Finset V) (hn : ¬ N.many T.t n C) :
    |N.diagonal (ColumnMaps.selected C) n - N.diagonal p n| ≤ T.omission P := by
  have hG := ht.weight_pos
  have hP := zero_le_one.trans hd.data.bound
  have h₁ : N.diagonal p n ≤ exp (-T.R) :=
    sum_le_one_term (selfIndices_card _ _) (exp_pos _).le (fun _ ↦ h.mass_bound hd hs hc hL ht n)
  have h₂ : N.diagonal (ColumnMaps.selected C) n ≤
      P + 2*((2*(T.t+1)^2 : ℕ):ℝ)*T.G := by
    refine sum_le_one_term (selfIndices_card _ _) (by positivity) ?_
    intro j hj
    have hcard : #(presentEdges (N.diagEdges n j) C) < 2*(T.t+1)^2 :=
      lt_of_not_ge fun hh ↦ hn ⟨j,hj,hh⟩
    refine le_trans (Diagonal.selected_le _ _ (N.map.left_inj _) C hG.le ?_)
      (add_le_add (h.loop_bound n j.1) ?_)
    · intro u v
      exact (Nat.cast_le.mpr (hd.data.profile.edge _ (Nat.mod_lt n N.A.pos) _ _ u v)).trans ht.weight
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard.le)
        (by norm_num)) hG.le
  have h₃ : 0 ≤ N.diagonal p n := by
    unfold diagonal diagMass mass
    simp only [Function.comp_apply]
    refine sum_nonneg fun j hj ↦ ?_
    have hp := fun u ↦ (hs.prob _ (hs.mem_left _ (mem_selfIndices.mp hj).1 u)).1
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (hp u) (hp v)) (Nat.cast_nonneg _)
  have h₄ : 0 ≤ N.diagonal (ColumnMaps.selected C) n := by
    unfold diagonal diagMass mass
    simp only [Function.comp_apply]
    have hsel (v : V) : 0 ≤ ColumnMaps.selected C v := by
      unfold ColumnMaps.selected
      split <;> norm_num
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (hsel _) (hsel _)) (Nat.cast_nonneg _)
  rw [abs_le, Trial.omission]
  constructor <;> linarith

end NearData
end Erdos66.Digit
