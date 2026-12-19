import Conjectures.NonpowerWordContinuity

/-! Replace tests of the full ranked cycle vector by tests of the induced
partition on one fixed finite sample, uniformly over all permutations. -/

namespace FerayNonpower

open Equiv Equiv.Perm Filter Topology
open scoped Classical
noncomputable section

variable {N n : ℕ} {F : (ℕ → ℝ) → ℝ}

def rankTest (F : (ℕ → ℝ) → ℝ) (W : Perm (Fin N)) : ℝ := F (blockRanks W.SameCycle)

def sampleRankTest (m : ℕ) (F : (ℕ → ℝ) → ℝ) (W : Perm (Fin N)) : ℝ :=
  sampleTest (J := Fin m) (fun r => F (blockRanks r)) W

theorem rank_uniform_approx (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ N : ℕ, 0 < N → ∀ W : Perm (Fin N),
      |sampleRankTest m F W - rankTest F W| ≤ ε := by
  obtain ⟨A,hA,h⟩ := rank_approx_point.{0,0,0} hF (half_pos hε)
  have hl : Tendsto (fun m : ℕ => A / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hl.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨m,hm,?_⟩
  intro N hN W
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  let _ : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
  let Q := Quotient (SameCycle.setoid W)
  let q : Fin N → Q := Quotient.mk (SameCycle.setoid W)
  let _ := Fintype.ofFinite Q
  have he : byLabel q = W.SameCycle := by
    funext i j
    exact propext ⟨Quotient.exact,fun e => Quotient.sound (s := SameCycle.setoid W) e⟩
  have hp (p : Fin m → Fin N) : byLabel (q ∘ p) = sampleRelation W p := by
    funext i j
    exact congrFun (congrFun he (p i)) (p j)
  have est := mean_mono (fun p : Fin m → Fin N => h q p)
  simp only [hp, he, mean_add, mean_const, mean_smul] at est
  have H := (mean_abs _).trans est
  rw [mean_sub, mean_const] at H
  unfold sampleRankTest sampleTest rankTest
  refine H.trans ?_
  have b := squareError_le (Fin m) q
  rw [Fintype.card_fin] at b
  have u := mul_le_mul_of_nonneg_left b hA
  rw [← mul_div_assoc, mul_one] at u
  exact (add_le_add le_rfl (u.trans hsmall.le)).trans_eq (add_halves ε)

variable [NeZero n]

theorem sample_rank_drift {w : Fin n → Bool} (hw : NonPower w) (b : Bool) (m : ℕ)
    (hF : Continuous F) :
    Tendsto (fun N => drift w b (sampleRankTest (N := N) m F)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := rank_bound hF
  exact sample_drift (J := Fin m) (H := fun r => F (blockRanks r)) hw b hM
    fun _ => hb _ (blockRanks_bounds _)

omit [NeZero n] in
theorem iterated_diff [NeZero N] {f g : Perm (Fin N) → ℝ} {η : ℝ}
    (h : ∀ W, |f W - g W| ≤ η) (r : ℕ) (W : Perm (Fin N)) :
    |(oneCut^[r] f) W - (oneCut^[r] g) W| ≤ η := by
  induction r generalizing W with
  | zero => exact h W
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold oneCut pairMean
    exact mean_diff fun _ => mean_diff fun _ => ih _

theorem drift_diff [NeZero N] (w : Fin n → Bool) (b : Bool) {f g : Perm (Fin N) → ℝ}
    {η : ℝ} (h : ∀ W, |f W - g W| ≤ η) : |drift w b f - drift w b g| ≤ η + η := by
  rw [drift_iterate, drift_iterate]
  refine mean_diff ?_
  intro a
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (iterated_diff h _ _) (h _))

theorem ranked_drift {w : Fin n → Bool} (hw : NonPower w) (b : Bool) (hF : Continuous F) :
    Tendsto (fun N => drift w b (rankTest (N := N) F)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,_,hm⟩ := rank_uniform_approx hF (show 0 < ε / 4 by positivity)
  have h := (Metric.tendsto_nhds.mp (sample_rank_drift hw b m hF)) _ (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ), h] with N hN hs
  have : NeZero N := ⟨hN.ne'⟩
  have hd := drift_diff w b (hm N hN)
  rw [abs_sub_comm] at hd
  rw [Real.dist_eq,sub_zero] at hs ⊢
  have ha := (abs_sub_abs_le_abs_sub _ _).trans hd
  linarith

/-- The ranked normalized cycle sizes, tested against any product-continuous
function, are asymptotically stationary under the full stack of independent
cuts. The number of cuts is the multiplicity of the selected letter. -/
theorem ranked_stationarity {w : Fin n → Bool} (hw : NonPower w) (b : Bool)
    (hF : Continuous F) :
    Tendsto (fun N : ℕ => uniformMean (fun g : Bool → Perm (Fin N) =>
      (oneCut^[occurrences w b n] (rankTest F)) (prefixPerm w g n) -
        rankTest F (prefixPerm w g n))) atTop (𝓝 0) := by
  refine (ranked_drift hw b hF).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact drift_iterate w b (rankTest F)

end
end FerayNonpower
