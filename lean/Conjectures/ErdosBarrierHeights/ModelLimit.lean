module

public import Conjectures.ErdosBarrierHeights.GapModel
public import Conjectures.ErdosBarrierHeights.LimitLaw
public import Conjectures.ErdosBarrierHeights.WeakTools
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Independence.Basic

/-!
# The extreme of the Poisson model and its independence from the crossing count

For independent Poisson variables `y_h`, `1 ≤ h ≤ D`, of mean `λ = L + O(log L)`, the winning
height and location, scaled by `a` and centered at `b`, converge to a standard Gumbel variable and
an independent mean-one exponential. With probability tending to one the winner leads by more than
any margin `c = o(a)`. The crossing count `#{h : y_h > h}` is asymptotically independent of both.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

/-- The product of independent Poisson laws with a common mean, as a probability measure. -/
noncomputable def poissonRow (I : Finset ℕ) (r : ℝ≥0) : ProbabilityMeasure (↥I → ℕ) :=
  ⟨Measure.pi fun _ => poissonMeasure r, inferInstance⟩

open Classical in
/-- The value and the location of the winner with margin `c`, or `(0, 0)` if there is none. -/
noncomputable def winner (I : Finset ℕ) (c : ℕ) (y : ↥I → ℕ) : ℕ × ℕ :=
  if h : ∃ q : ℕ × ℕ, y ∈ box I c q.1 q.2 then h.choose else (0, 0)

/-- Some height leads by more than `c`. -/
def decided (I : Finset ℕ) (c : ℕ) : Set (↥I → ℕ) := {y | ∃ q : ℕ × ℕ, y ∈ box I c q.1 q.2}

theorem winner_eq {I : Finset ℕ} {c : ℕ} {y : ↥I → ℕ} {q : ℕ × ℕ} (h : y ∈ box I c q.1 q.2) :
    winner I c y = q := by
  have hex : ∃ q : ℕ × ℕ, y ∈ box I c q.1 q.2 := ⟨q, h⟩
  unfold winner
  rw [dite_eq_left hex]
  by_contra hne
  exact Set.disjoint_left.1 (box_disjoint I c hne) hex.choose_spec h

theorem winner_mem {I : Finset ℕ} {c : ℕ} {y : ↥I → ℕ} (h : y ∈ decided I c) :
    y ∈ box I c (winner I c y).1 (winner I c y).2 := by
  obtain ⟨q, hq⟩ := h
  rw [winner_eq hq]; exact hq

/-- The limit law of the scaled height and location. -/
noncomputable def heightLaw : ProbabilityMeasure (ℝ × ℝ) := ⟨gumbelLaw.prod expLaw, inferInstance⟩

/-- The scaled value and location of the winner. -/
noncomputable def winnerStat (I : Finset ℕ) (c : ℕ) (L : ℝ) (y : ↥I → ℕ) : ℝ × ℝ :=
  scaled (barrierScale L) (barrierCenter L) (winner I c y)

section

variable {L : ℕ → ℝ} {r : ℕ → ℝ≥0} {D c : ℕ → ℕ}

theorem winner_open_bound (hL : Tendsto L atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in atTop, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    (hD : Tendsto (fun i => (D i : ℝ) / barrierScale (L i)) atTop atTop)
    (hc : Tendsto (fun i => (c i : ℝ) / barrierScale (L i)) atTop (𝓝 0))
    {G : Set (ℝ × ℝ)} (hG : IsOpen G) :
    (heightLaw : Measure (ℝ × ℝ)) G ≤ liminf (fun i =>
      (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _)
        (decided (Finset.Icc 1 (D i)) (c i) ∩
          winnerStat (Finset.Icc 1 (D i)) (c i) (L i) ⁻¹' G)) atTop := by
  have hat := barrierScale_tendsto hL
  have hbt : ∀ x : ℝ, Tendsto (fun i => barrierCenter (L i) + barrierScale (L i) * x) atTop atTop := by
    intro x
    refine tendsto_atTop_mono' _ ?_ hL
    filter_upwards [(barrierRoot_tendsto hL).eventually_ge_atTop (|x|), barrierScale_le_sqrt hL,
      hL.eventually_gt_atTop 0] with i h1 h2 h0
    have hs0 : 0 < √(L i) := Real.sqrt_pos.2 h0
    have ha := barrierScale_pos h0
    have h3 : barrierScale (L i) * |x| ≤ √(L i) * barrierRoot (L i) := by gcongr
    have h4 : -(barrierScale (L i) * |x|) ≤ barrierScale (L i) * x := by
      nlinarith [neg_abs_le x]
    unfold barrierCenter
    linarith
  have key := lattice_fatou (l := atTop)
    (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _)) hat hbt
    (fun i q => box (Finset.Icc 1 (D i)) (c i) q.1 q.2) (fun _ _ => .of_discrete)
    (fun i q q' hq => box_disjoint _ _ hq)
    (f := fun p => ENNReal.ofReal (Real.exp (-(p.1 + p.2)) * Real.exp (-Real.exp (-p.1)))) ?_ hG
  · rw [show (heightLaw : Measure (ℝ × ℝ)) G = _ from gumbel_exp_density G hG.measurableSet]
    refine key.trans (liminf_le_liminf (.of_forall fun i => measure_mono ?_))
    intro y hy
    simp only [mem_iUnion, mem_preimage] at hy
    obtain ⟨q, hq, hyq⟩ := hy
    refine ⟨⟨q, hyq⟩, ?_⟩
    simp only [mem_preimage, winnerStat, winner_eq hyq]
    exact hq
  · intro p hp
    obtain ⟨t1, t2⟩ := scaled_cell_tendsto hat hbt hp
    have hmem : ∀ᶠ i in atTop,
        (cell (barrierScale (L i)) (barrierCenter (L i)) p).2 ∈ Finset.Icc 1 (D i) := by
      filter_upwards [hat.eventually_gt_atTop 0, hD.eventually_ge_atTop (p.2 + 1),
        t2.eventually_lt_const (show p.2 < p.2 + 1 by linarith)] with i h0 h1 h2
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.one_le_ceil_iff.2 (by positivity)
      · have := h2.trans_le h1
        rw [div_lt_div_iff_of_pos_right h0] at this
        exact_mod_cast this.le
    obtain ⟨g, hg, hge⟩ := box_local hL hC (I := fun i => Finset.Icc 1 (D i))
      (fun i j hj => (Finset.mem_Icc.1 hj).1) hc t1 t2 hmem
    have hg' := ENNReal.tendsto_ofReal hg
    rw [← hg'.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hge] with i hi
    refine (ENNReal.ofReal_le_ofReal hi).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_measureReal (measure_ne_top _ _)]
    rfl

/-- The scaled winner converges to `(G, E)`. -/
theorem winner_law_tendsto (hL : Tendsto L atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in atTop, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    (hD : Tendsto (fun i => (D i : ℝ) / barrierScale (L i)) atTop atTop)
    (hc : Tendsto (fun i => (c i : ℝ) / barrierScale (L i)) atTop (𝓝 0)) :
    Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i)).map
      (winnerStat (Finset.Icc 1 (D i)) (c i) (L i))) atTop (𝓝 heightLaw) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  refine (winner_open_bound hL hC hD hc hG).trans (liminf_le_liminf (.of_forall fun i => ?_))
  change _ ≤ ((poissonRow (Finset.Icc 1 (D i)) (r i) :
      Measure (↥(Finset.Icc 1 (D i)) → ℕ)).map _) G
  rw [Measure.map_apply .of_discrete hG.measurableSet]
  exact measure_mono inter_subset_right

/-- With probability tending to one there is a winner with margin `c`. -/
theorem undecided_tendsto (hL : Tendsto L atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in atTop, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    (hD : Tendsto (fun i => (D i : ℝ) / barrierScale (L i)) atTop atTop)
    (hc : Tendsto (fun i => (c i : ℝ) / barrierScale (L i)) atTop (𝓝 0)) :
    Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _)
      (decided (Finset.Icc 1 (D i)) (c i))ᶜ) atTop (𝓝 0) := by
  have h1 : 1 ≤ liminf (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _)
      (decided (Finset.Icc 1 (D i)) (c i))) atTop := by
    have h := winner_open_bound hL hC hD hc isOpen_univ
    simpa using h
  have h2 : Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _)
      (decided (Finset.Icc 1 (D i)) (c i))) atTop (𝓝 1) :=
    tendsto_of_le_liminf_of_limsup_le h1
      ((limsup_le_limsup (.of_forall fun i => prob_le_one)).trans (by simp))
  have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h2 (by simp)
  rw [tsub_self] at h3
  exact h3.congr fun i => (prob_compl_eq_one_sub .of_discrete).symm

/-- The winner is found below any cutoff which grows faster than the scale. -/
theorem late_winner_tendsto (hL : Tendsto L atTop atTop)
    (hC : ∃ C : ℝ, ∀ᶠ i in atTop, |(r i : ℝ) - L i| ≤ C * Real.log (L i))
    (hD : Tendsto (fun i => (D i : ℝ) / barrierScale (L i)) atTop atTop)
    (hc : Tendsto (fun i => (c i : ℝ) / barrierScale (L i)) atTop (𝓝 0)) {m : ℕ → ℕ}
    (hm : Tendsto (fun i => (m i : ℝ) / barrierScale (L i)) atTop atTop) :
    Tendsto (fun i => (poissonRow (Finset.Icc 1 (D i)) (r i) : Measure _)
      {y | m i < (winner (Finset.Icc 1 (D i)) (c i) y).2}) atTop (𝓝 0) := by
  refine escape_tendsto (fun i => poissonRow (Finset.Icc 1 (D i)) (r i)) (fun _ => .of_discrete)
    (winner_law_tendsto hL hC hD hc) (F := fun M : ℕ => {p : ℝ × ℝ | (M : ℝ) ≤ p.2})
    (fun M => isClosed_le continuous_const continuous_snd) ?_ ?_ fun M => ?_
  · intro a b hab p hp
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact this.trans hp
  · ext p
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨M, hM⟩ := exists_nat_gt p.2
    exact ⟨M, not_le.2 hM⟩
  · filter_upwards [hm.eventually_ge_atTop (M : ℝ), hL.eventually_gt_atTop 0] with i h1 h0 y hy
    have hy' : (m i : ℝ) ≤ ((winner (Finset.Icc 1 (D i)) (c i) y).2 : ℝ) := by
      exact_mod_cast (le_of_lt hy)
    exact h1.trans (div_le_div_of_nonneg_right hy' (barrierScale_pos h0).le)

end

end ErdosBarrierHeights
