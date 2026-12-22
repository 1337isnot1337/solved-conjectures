import Conjectures.TutteGrowth.Seq.Low

/-!
# The growth rate on the axis `x = 0`

In graphs without bridges the comparison with `T(x, 0)` holds with the two variables exchanged.  So the
rate at `x = 0` is the limit of the rates for `x ↓ 0`.
-/

namespace TutteGrowth

open Filter Topology RandomClusterRegular

universe u

variable {w c x y r t : ℝ} {d k : ℕ}

theorem lowLog_tendsto_zero (hk : 2 ≤ k) : Tendsto (lowLog k) (𝓝[>] 0) (𝓝 (lowLog k 0)) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have h₁ : ContinuousAt (fun x : ℝ => ((k : ℝ) + 1) / 2 * Real.log k -
      (k - 1) / 2 * Real.log ((k ^ 2 - x) / k)) 0 := by
    refine continuousAt_const.sub (continuousAt_const.mul (ContinuousAt.log (by fun_prop) ?_))
    rw [sub_zero]
    positivity
  have h₂ : lowLog k 0 = ((k : ℝ) + 1) / 2 * Real.log k -
      (k - 1) / 2 * Real.log ((k ^ 2 - 0) / k) := by rw [lowLog, ite_eq_left hk0]
  rw [h₂]
  refine (h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hk0] with x hx
  rw [lowLog, ite_eq_left hx.2]

/-! ### The root for `x ↓ 0` -/

/-- The parameter `c` for given `x` and `w`. -/
def cx (w x : ℝ) : ℝ := (x - 1) * w - 1

theorem cx_zero : cx w 0 = -1 - w := by rw [cx]; ring

theorem lt_cx (hw : 0 < w) (hx : 0 < x) : -1 - w < cx w x := by
  rw [cx]; nlinarith [mul_pos hx hw]

theorem fA_cx_zero : fA w (cx w 0) t = (1 + w) * (1 - t) := by rw [cx_zero, fA]; ring

theorem fB_cx_zero : fB w (cx w 0) t = 1 - t := by rw [cx_zero, fB]; ring

/-- The fixed point at `x = 0`. -/
noncomputable def root₀ (w : ℝ) (k : ℕ) : ℝ := (1 / (1 + w)) ^ k

theorem root₀_mem (hw : 0 < w) (hk : 1 ≤ k) : 0 < root₀ w k ∧ root₀ w k < 1 := by
  have h : 1 / (1 + w) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact ⟨by rw [root₀]; positivity, pow_lt_one₀ (by positivity) h (by omega)⟩

theorem root_tendsto (hw : 0 < w) (hk : 1 ≤ k) {R : ℝ → ℝ}
    (hR : ∀ x, 0 < x → IsRoot w (cx w x) k (R x)) : Tendsto R (𝓝[>] 0) (𝓝 (root₀ w k)) := by
  obtain ⟨h₀, h₁⟩ := root₀_mem hw hk
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hpos] with x hx
    refine ha.trans_le ?_
    have h := hR x hx
    have hc := lt_cx hw hx
    have h₂ : ff w (cx w x) 0 = 1 / (1 + w) := by simp [ff, fA, fB]
    rw [root₀, ← h₂, ← h.eq]
    exact pow_le_pow_left₀ (ff_pos hw hc le_rfl zero_le_one).le
      (ff_mono hw hc (fA_pos hw hc le_rfl zero_le_one) (fA_pos hw hc h.pos.le h.le_one) h.pos.le) k
  · obtain ⟨t, ht₀, ht₁⟩ := exists_between (lt_min ha h₁)
    have ht1 : t < 1 := ht₁.trans_le (min_le_right _ _)
    have ht0 : 0 < t := h₀.trans ht₀
    have hcont : Tendsto (fun x => ff w (cx w x) t ^ k) (𝓝[>] 0) (𝓝 (root₀ w k)) := by
      have h₂ : ContinuousAt (fun x => ff w (cx w x) t ^ k) 0 := by
        refine ContinuousAt.pow (ContinuousAt.div ?_ ?_ ?_) k
        · unfold fB cx; fun_prop
        · unfold fA cx; fun_prop
        · rw [fA_cx_zero]; exact (mul_pos (by linarith) (by linarith)).ne'
      have h₃ : ff w (cx w 0) t ^ k = root₀ w k := by
        have : 1 - t ≠ 0 := by linarith
        have : 1 + w ≠ 0 := by linarith
        rw [ff, fA_cx_zero, fB_cx_zero, root₀]
        congr 1
        field_simp
      have := h₂.tendsto
      rw [h₃] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hpos, hcont.eventually (gt_mem_nhds ht₀)] with x hx h₂
    have hc := lt_cx hw hx
    have h := hR x hx
    refine lt_of_le_of_lt ?_ (ht₁.trans_le (min_le_left _ _))
    have hcf : ContinuousOn (fun s => s - ff w (cx w x) s ^ k) (Set.Icc 0 t) := by
      refine continuousOn_id.sub (ContinuousOn.pow (ContinuousOn.div ?_ ?_ fun s hs =>
        (fA_pos hw hc hs.1 (hs.2.trans ht1.le)).ne') k)
      · unfold fB; fun_prop
      · unfold fA; fun_prop
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht0.le hcf
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by
        have := pow_nonneg (ff_pos hw hc le_rfl zero_le_one).le k
        linarith, by linarith⟩)
    exact (h.least s hs.1 (hs.2.trans ht1.le) (by dsimp only at he; linarith)).trans hs.2

theorem rate_zero_pos (hw : 0 < w) (hk : 1 ≤ k) (h₀ : 0 < t) (h₁ : t < 1) :
    0 < rate (k + 1) w (-1 - w) t := by
  have h1r : 0 < 1 - t := by linarith
  have h1w : 0 < 1 + w := by linarith
  rw [← cx_zero (w := w)]
  have eJ : fJ w (cx w 0) t = (1 + w) * (1 - t) ^ 2 := by
    rw [fJ, fA_cx_zero, fB_cx_zero, cx_zero]; ring
  have pJ : 0 < fJ w (cx w 0) t := by rw [eJ]; positivity
  refine div_pos ?_ (mul_pos hw (Real.rpow_pos_of_pos pJ _))
  rw [fA_cx_zero, fB_cx_zero, cx_zero, mul_pow]
  have h₂ : 1 + w < (1 + w) ^ (k + 1) := lt_self_pow₀ (by linarith) (by omega)
  have h₃ := pow_pos h1r (k + 1)
  nlinarith

/-- The rate at `x = 0`, `y = 1 + w`. -/
theorem rate_tendsto_zero (hw : 0 < w) (hk : 2 ≤ k) {R : ℝ → ℝ}
    (hR : ∀ x, 0 < x → IsRoot w (cx w x) k (R x)) :
    Tendsto (fun x => Real.log (rate (k + 1) w (cx w x) (R x))) (𝓝[>] 0)
      (𝓝 (Real.log (rate (k + 1) w (cx w 0) (root₀ w k)))) := by
  obtain ⟨h₀, h₁⟩ := root₀_mem hw (by omega : 1 ≤ k)
  have hroot := root_tendsto hw (by omega) hR
  have hx : Tendsto (cx w) (𝓝[>] 0) (𝓝 (cx w 0)) := by
    have : Continuous (cx w) := by unfold cx; fun_prop
    exact this.continuousAt.mono_left nhdsWithin_le_nhds
  have hA : Tendsto (fun x => fA w (cx w x) (R x)) (𝓝[>] 0) (𝓝 (fA w (cx w 0) (root₀ w k))) :=
    tendsto_const_nhds.add (hx.mul hroot)
  have hB : Tendsto (fun x => fB w (cx w x) (R x)) (𝓝[>] 0) (𝓝 (fB w (cx w 0) (root₀ w k))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.add hx).mul hroot)
  have hJ : Tendsto (fun x => fJ w (cx w x) (R x)) (𝓝[>] 0) (𝓝 (fJ w (cx w 0) (root₀ w k))) :=
    hA.add ((hx.mul hroot).mul hB)
  have h1r : 0 < 1 - root₀ w k := by linarith
  have h1w : 0 < 1 + w := by linarith
  have eJ : fJ w (cx w 0) (root₀ w k) = (1 + w) * (1 - root₀ w k) ^ 2 := by
    rw [fJ, fA_cx_zero, fB_cx_zero, cx_zero]; ring
  have pJ : 0 < fJ w (cx w 0) (root₀ w k) := by rw [eJ]; positivity
  have hlim : Tendsto (fun x => rate (k + 1) w (cx w x) (R x)) (𝓝[>] 0)
      (𝓝 (rate (k + 1) w (cx w 0) (root₀ w k))) := by
    refine Tendsto.div ((hA.pow _).add (hx.mul (hB.pow _))) (tendsto_const_nhds.mul
      (hJ.rpow_const (.inl pJ.ne'))) (mul_pos hw (Real.rpow_pos_of_pos pJ _)).ne'
  refine hlim.log (ne_of_gt ?_)
  rw [cx_zero]
  exact rate_zero_pos hw (by omega) h₀ h₁

namespace RegularSeq

variable (S : RegularSeq.{u} d)

/-- No graph of the sequence has a bridge. -/
def Bridgeless : Prop := ∀ n, ∀ e ∈ (S.G n).edgeSet, ¬ (S.G n).IsBridge e

/-- The step from small `x` to `x = 0`. -/
theorem tendsto_lg_axis (hS : S.Bridgeless) (hy : 0 < y) {M : ℝ → ℝ} {L : ℝ}
    (hM : ∀ᶠ x in 𝓝[>] 0, Tendsto (S.lg x y) atTop (𝓝 (M x))) (hL : Tendsto M (𝓝[>] 0) (𝓝 L)) :
    Tendsto (S.lg 0 y) atTop (𝓝 L) := by
  classical
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hK : Tendsto (fun x : ℝ => (d : ℝ) / 2 * Real.log ((y + x) / (y * (1 - x)))) (𝓝[>] 0)
      (𝓝 0) := by
    have h₁ : ContinuousAt (fun x : ℝ => (d : ℝ) / 2 * Real.log ((y + x) / (y * (1 - x)))) 0 := by
      refine continuousAt_const.mul
        (ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) ?_)
      · simpa using hy.ne'
      · simp [hy.ne']
    have h₂ : (d : ℝ) / 2 * Real.log ((y + 0) / (y * (1 - 0))) = 0 := by simp [hy.ne']
    have := h₁.tendsto
    rw [h₂] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hT := fun n => tp_tuttePoly_dual (S.G n) (hS n)
  refine tendsto_of_approx (fun ε hε => ?_) fun ε hε => ?_
  · obtain ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := (((hM.and hpos).and (hK.eventually
      (gt_mem_nhds (half_pos hε)))).and (hL.eventually (lt_mem_nhds
        (show L - ε / 2 < L by linarith)))).exists
    refine ⟨_, _, h₁.sub_const ((d : ℝ) / 2 * Real.log ((y + x) / (y * (1 - x)))),
      by linarith, ?_⟩
    have h1x : 0 < 1 - x := by linarith [h₂.2]
    have hK1 : 1 ≤ (y + x) / (y * (1 - x)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h₂.1, mul_pos hy h₂.1]
    have hx0 := h₂.1
    filter_upwards [S.eventually_N] with n hn
    have h₅ := Real.log_le_log ((hT n).pos hy h₂.1.le) ((hT n).le_zero hy h₂.1.le h₂.2)
    rw [Real.log_mul (by positivity) ((hT n).pos hy le_rfl).ne', Real.log_pow] at h₅
    have h₆ : (((S.G n).edgeFinset.card - grk (S.V n) (S.G n).edgeFinset : ℕ) : ℝ) ≤
        d / 2 * S.N n := (Nat.cast_le.2 (Nat.sub_le _ _)).trans_eq (S.card_edges n)
    have h₇ := mul_le_mul_of_nonneg_right h₆ (Real.log_nonneg hK1)
    rw [lg, lg, sub_le_iff_le_add, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    linarith
  · obtain ⟨x, ⟨h₁, h₂⟩, h₄⟩ := ((hM.and hpos).and (hL.eventually (gt_mem_nhds
        (show L < L + ε by linarith)))).exists
    exact ⟨_, _, h₁, h₄.le, .of_forall fun n => div_le_div_of_nonneg_right
      (Real.log_le_log ((hT n).pos hy le_rfl) ((hT n).mono hy.le le_rfl le_rfl h₂.1.le))
      (S.N_nonneg n)⟩

/-- **The rate for `x = 0` and `0 < y ≤ 1`.** -/
theorem tendsto_lg_axis_low (hS : S.Bridgeless) (hd : 3 ≤ d) (hy : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (S.lg 0 y) atTop (𝓝 (lowLog (d - 1) 0)) :=
  S.tendsto_lg_axis hS hy (eventually_nhdsWithin_of_forall fun _ hx =>
    S.tendsto_lg_low hx hd hy.le hy1) (lowLog_tendsto_zero (by omega))

/-- **The rate for `x = 0` and `y > 1`.** -/
theorem tendsto_lg_axis_high (hS : S.Bridgeless) (hd : 3 ≤ d) (hw : 0 < w) :
    Tendsto (S.lg 0 (1 + w)) atTop (𝓝 (Real.log (rate d w (-1 - w) (root₀ w (d - 1))))) := by
  have hR : ∀ x : ℝ, ∃ r, 0 < x → IsRoot w (cx w x) (d - 1) r := fun x => by
    by_cases hx : 0 < x
    · obtain ⟨r, hr⟩ := exists_isRoot hw (lt_cx hw hx) (by omega : 1 ≤ d - 1)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose R hR using hR
  have h := rate_tendsto_zero hw (by omega : 2 ≤ d - 1) hR
  rw [Nat.sub_add_cancel (by omega), cx_zero] at h
  refine S.tendsto_lg_axis hS (by linarith) ?_ h
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  exact S.tendsto_lg_high hw hx.1 (by nlinarith [hx.2]) hd (hR x hx.1)

end RegularSeq

end TutteGrowth
