module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsFiniteTail.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsEqual

/-! A simultaneous bound for all integer targets at a fixed pair of
stages. Only the equal-column graph spends a union over all integers. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

def carryEvent (N : NearData V q) (p : V → ℝ) (T : Trial) (C : Finset V) :=
  ∃ e ∈ (univ : Finset Bool), ∃ n ∈ N.targets,
    T.allowance < |(N.tests e n).raw C - (N.tests e n).productMean p (N.tests e n).weight|

def selfEvent (N : NearData V q) (P : ℝ) (T : Trial) (C : Finset V) :=
  N.Self P ∧ ∃ n ∈ N.targets, N.many T.t n C

theorem Sized.carryEvent_le (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p) (N.carryEvent p T) ≤
      2 * (exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
        T.a T.u T.x T.y (T.t+1) T.t) := by
  unfold carryEvent
  refine le_trans (eventMass_union_bound (bernoulli_law S p hs.prob).nonneg _ _) ?_
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (h.carry_tail hs hc ht true) (h.carry_tail hs hc ht false)

theorem Sized.selfEvent_le (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p) (N.selfEvent P T) ≤
      exp (64*L) * (3 * exp (-((T.t+1 : ℕ) : ℝ) * T.R)) := by
  by_cases he : N.Self P
  · have law := bernoulli_law S p hs.prob
    refine le_trans (eventMass_mono law.nonneg (fun _ _ hC ↦ hC.2)) ?_
    refine le_trans (eventMass_union_bound law.nonneg N.targets (N.many T.t)) ?_
    have hw : (#N.targets : ℝ) ≤ exp (64*L) := by rw [targets, card_range]; exact h.width
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun n _ ↦ he.many_tail h hs hc hL ht n
  · have hzero : eventMass S.powerset (bernoulliWeight S p) (N.selfEvent P T) = 0 := by
      simp [eventMass, selfEvent, he]
    rw [hzero]
    positivity

theorem ordered_error {C : Finset V} (hC : ¬ N.carryEvent p T C)
    {n : ℕ} (hn : n ∈ N.targets) :
    |N.ordered (ColumnMaps.selected C) n - N.ordered p n| ≤ 2 * T.allowance := by
  have hh (e : Bool) :
      |(N.tests e n).productMean (ColumnMaps.selected C) (N.tests e n).weight -
        (N.tests e n).productMean p (N.tests e n).weight| ≤ T.allowance := by
    have H := le_of_not_gt (fun h ↦ hC ⟨e,mem_univ _,n,hn,h⟩)
    unfold tests at H ⊢
    rw [ColumnMaps.raw_selected] at H
    exact H
  rw [ordered, ordered, ← sum_sub_distrib, Fintype.sum_bool, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh true) (hh false))

theorem Sized.estimate_deviation (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    {C : Finset V} (ho : ¬ N.carryEvent p T C) (he : ¬ N.selfEvent P T C)
    {n : ℕ} (hn : n ∈ N.targets) :
    |N.estimate (ColumnMaps.selected C) n - N.estimate p n| ≤
      4*T.allowance + T.omission P := by
  have ho' := ordered_error ho hn
  rcases h.shape with hself | hcross
  · have hdiag := hself.diagonal_error h hs hc hL ht n C (fun hm ↦ he ⟨hself,n,hn,hm⟩)
    rw [hself.estimate, hself.estimate, abs_le]
    rw [abs_le] at hdiag ho'
    constructor <;> linarith
  · rw [estimate_cross hcross, estimate_cross hcross]
    exact ho'.trans (by linarith [ht.allowance_nonneg,
      ht.omission_nonneg (zero_le_one.trans h.data.bound)])

theorem Sized.no_exception (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ)
    {C : Finset V} (ho : ¬ N.carryEvent p T C) (he : ¬ N.selfEvent P T C)
    (n : ℕ) : N.error c C n ≤ T.loss ε P (c*(64*L)) z κ := by
  have hrel := ht.rel_nonneg h.tol_nonneg
  unfold Trial.loss
  by_cases hn : n ∈ N.targets
  · rw [N.error_eq]
    have hn' : n ≤ N.width + q := (mem_range.mp hn).le.trans (Nat.le_add_right _ _)
    have H := (estimate_error hs h hc ht.tol ht.columns ht.variation ht.round n).trans
      (mul_le_mul_of_nonneg_left (h.log_cost hc hn') hrel)
    exact (abs_sub_le _ (N.estimate p n) _).trans
      ((add_le_add (h.estimate_deviation hs hc hL ht ho he hn) H).trans_eq (by ring))
  · rw [N.error_of_not_mem hn]
    exact add_nonneg (add_nonneg (mul_nonneg hrel (by positivity))
      (mul_nonneg (by norm_num) ht.allowance_nonneg))
      (ht.omission_nonneg (zero_le_one.trans h.data.bound))

theorem Sized.simultaneous (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hL : 0 ≤ L) (ht : T.Valid ε P (c*(64*L)) z κ) :
    eventMass S.powerset (bernoulliWeight S p)
      (fun C ↦ ∃ n : ℕ, T.loss ε P (c*(64*L)) z κ < N.error c C n) ≤ T.risk L W := by
  have law := bernoulli_law S p hs.prob
  refine le_trans (eventMass_mono law.nonneg ?_) ((eventMass_or law.nonneg
    (N.carryEvent p T) (N.selfEvent P T)).trans
      (add_le_add (h.carryEvent_le hs hc ht) (h.selfEvent_le hs hc hL ht)))
  rintro C _ ⟨n,hn⟩
  by_contra! H
  exact hn.not_ge (h.no_exception hs hc hL ht H.1 H.2 n)

end Erdos66.Digit.NearData
