import Conjectures.ErdosContinuumLemniscateArea.Annulus

/-!
# The area where the real part is positive

Let `f` be holomorphic near the closed disc of radius `R` with `f 0 = 0`. If the argument of `f`
increases by at most `2 π 2 ^ k` along the arcs of the circle, then the set where `Re f > 0` has
area at least `R ^ 2 / (1600 (k + 1))`. The increase is bounded by the number of zeros of `Re f`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The part of a disc where the real part is positive. -/
def posDisk (f : ℂ → ℂ) (R : ℝ) : Set ℂ := {w | ‖w‖ < R ∧ 0 < (f w).re}

/-- The argument increases by at most `M` along every arc of the circle. -/
def ArcBound (f : ℂ → ℂ) (R M : ℝ) : Prop :=
  ∀ α β, α ≤ β → β ≤ α + 2 * Real.pi → rise f R α β ≤ M

variable {f : ℂ → ℂ} {R₀ R : ℝ}

lemma volume_posDisk_ne_top (f : ℂ → ℂ) (R : ℝ) : volume (posDisk f R) ≠ ⊤ :=
  ((measure_mono fun _ hw => mem_ball_zero_iff.2 hw.1).trans_lt
    (measure_ball_lt_top (x := (0 : ℂ)) (r := R))).ne

/-- The full turn at a circle around a zero. -/
lemma Clean.full_turn (h : Clean f R₀ R) (h0 : f 0 = 0) :
    2 * Real.pi ≤ rise f R 0 (2 * Real.pi) := by
  obtain ⟨p, ζ, g, hF⟩ := h.factor
  rw [hF.rise_full h]
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have := hF.eq 0
      rw [h0, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at this
      exact absurd this.symm (hF.ne 0 (by rw [norm_zero]; exact h.pos.le))
    · exact hp
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [Real.pi_pos]

/-- **The area of the positive set.** -/
theorem area_positive (k : ℕ) : ∀ {f : ℂ → ℂ} {R₀ R : ℝ}, Clean f R₀ R → f 0 = 0 →
    ArcBound f R (2 * Real.pi * 2 ^ k) → R ^ 2 / (1600 * (k + 1)) ≤ volume.real (posDisk f R) := by
  have hπ := Real.pi_pos
  induction k with
  | zero =>
    intro f R₀ R h h0 hM
    obtain ⟨p, ζ, g, hF⟩ := h.factor
    have hp := hM 0 (2 * Real.pi) (by positivity) (by linarith)
    rw [hF.rise_full h] at hp
    have h1 := hF.area_annulus h le_rfl h.pos (by positivity) hp hM fun t h1 h2 h3 => by
      have h4 := h3.full_turn h0
      have h5 := h3.pos_variation (by positivity) (by linarith) h4
      refine le_trans ?_ h5
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine le_trans (le_of_eq (by simp)) (h1.trans ?_)
    exact measureReal_mono (fun w hw => ⟨hw.2.1, hw.2.2⟩) (volume_posDisk_ne_top f R)
  | succ k ih =>
    intro f R₀ R h h0 hM
    obtain ⟨p, ζ, g, hF⟩ := h.factor
    have hp := hM 0 (2 * Real.pi) (by positivity) (by linarith)
    rw [hF.rise_full h] at hp
    set S : Set ℝ := {t | t < R ∧ Clean f R₀ t ∧ ArcBound f t (2 * Real.pi * 2 ^ k)} with hS
    set s := sSup S with hs
    have hbdd : BddAbove S := ⟨R, fun t ht => ht.1.le⟩
    have hs0 : 0 ≤ s := Real.sSup_nonneg fun t ht => ht.2.1.pos.le
    have hsR : s ≤ R := Real.sSup_le (fun t ht => ht.1.le) h.pos.le
    have hA0 : 0 ≤ volume.real (posDisk f s) := measureReal_nonneg
    have hin : s ^ 2 / (1600 * (k + 1)) ≤ volume.real (posDisk f s) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : s ≤ √(volume.real (posDisk f s) * (1600 * (k + 1))) := by
        refine Real.sSup_le (fun t ht => ?_) (Real.sqrt_nonneg _)
        refine Real.le_sqrt_of_sq_le ?_
        have h2 := ih ht.2.1 h0 ht.2.2
        rw [div_le_iff₀ (by positivity)] at h2
        refine h2.trans ?_
        gcongr ?_ * _
        exact measureReal_mono (fun w hw => ⟨hw.1.trans_le (le_csSup hbdd ht), hw.2⟩)
          (volume_posDisk_ne_top f s)
      calc s ^ 2 ≤ √(volume.real (posDisk f s) * (1600 * (k + 1))) ^ 2 := by gcongr
        _ = _ := Real.sq_sqrt (by positivity)
    have hout : (R - s) ^ 2 / 1600 ≤ volume.real (posAnn f s R) := by
      rcases hsR.eq_or_lt with h1 | h1
      · rw [h1, sub_self]; simp
      refine hF.area_annulus h hs0 h1 (by positivity) hp hM fun t h2 h3 h4 => ?_
      have h5 : ¬ ArcBound f t (2 * Real.pi * 2 ^ k) := fun h6 =>
        absurd (le_csSup hbdd (show t ∈ S from ⟨h3, h4, h6⟩)) (not_le.2 h2)
      simp only [ArcBound, not_forall, not_le] at h5
      obtain ⟨α, β, h6, h7, h8⟩ := h5
      have h9 : 2 * Real.pi ≤ 2 * Real.pi * 2 ^ k :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
      refine le_trans ?_ (h4.pos_variation h6 h7 (h9.trans h8.le))
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      nlinarith
    have hdisj : Disjoint (posDisk f s) (posAnn f s R) :=
      disjoint_left.2 fun w h1 h2 => lt_asymm h1.1 h2.1
    have hsum : volume.real (posDisk f s) + volume.real (posAnn f s R) ≤
        volume.real (posDisk f R) := by
      rw [← measureReal_union hdisj (isOpen_posAnn h.hol h.lt.le).measurableSet
        (volume_posDisk_ne_top f s) (volume_posAnn_ne_top f s R)]
      exact measureReal_mono (union_subset (fun w hw => ⟨hw.1.trans_le hsR, hw.2⟩)
        fun w hw => ⟨hw.2.1, hw.2.2⟩) (volume_posDisk_ne_top f R)
    refine le_trans ?_ ((add_le_add hin hout).trans hsum)
    push_cast
    have hk : (0 : ℝ) < k + 1 := by positivity
    rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk.le (sq_nonneg ((R - s) * (k + 1) - s)), sq_nonneg ((R - s) * (k + 1) - s)]

/-- **Sign changes.** An arc along which the argument increases by more than `N π` contains `N` zeros
of the real part. -/
theorem Clean.exists_zeros (h : Clean f R₀ R) {α β : ℝ} (hαβ : α ≤ β) {N : ℕ}
    (hN : N * Real.pi < rise f R α β) : ∃ s : Finset ℝ, s.card = N ∧
      ∀ θ ∈ s, α < θ ∧ θ < β ∧ (f (circleMap 0 R θ)).re = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨A, hA, hfA⟩ := h.exists_arg
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun θ => (hA θ).continuousAt
  have h1 : rise f R α β = A β - A α :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hA θ)
      ((Complex.continuous_re.comp h.continuous_lw).intervalIntegrable _ _)
  set m : ℤ := ⌊(A α - Real.pi / 2) / Real.pi⌋ with hm
  have hm1 : (m : ℝ) * Real.pi ≤ A α - Real.pi / 2 := by
    rw [← le_div_iff₀ hπ]; exact Int.floor_le _
  have hm2 : A α - Real.pi / 2 < (m + 1) * Real.pi := by
    rw [← div_lt_iff₀ hπ]; exact Int.lt_floor_add_one _
  -- the values `π / 2 + (m + 1 + j) π`
  have hex : ∀ j : ℕ, j < N → ∃ θ, α < θ ∧ θ < β ∧
      A θ = Real.pi / 2 + (m + 1 + j) * Real.pi := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j * Real.pi := by positivity
    have h2 : ((j : ℝ) + 1) * Real.pi ≤ N * Real.pi := by gcongr
    obtain ⟨θ, hθ, h3⟩ := intermediate_value_Ioo hαβ hAc.continuousOn
      (show Real.pi / 2 + (m + 1 + j) * Real.pi ∈ Ioo (A α) (A β) from
        ⟨by linarith, by linarith⟩)
    exact ⟨θ, hθ.1, hθ.2, h3⟩
  choose! θ hθ1 hθ2 hθ3 using hex
  refine ⟨(Finset.range N).image θ, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have h2 := hθ3 i (Finset.mem_range.1 hi)
    rw [hij, hθ3 j (Finset.mem_range.1 hj)] at h2
    have h3 := mul_right_cancel₀ hπ.ne' (add_left_cancel h2)
    exact_mod_cast (add_left_cancel h3).symm
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj := Finset.mem_range.1 hj
    refine ⟨hθ1 j hj, hθ2 j hj, ?_⟩
    rw [hfA, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hθ3 j hj,
      show Real.pi / 2 + (m + 1 + j) * Real.pi = Real.pi / 2 + ((m + 1 + j : ℤ) : ℝ) * Real.pi by
        push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]

/-- The increase of the argument is bounded by the number of zeros of the real part. -/
theorem Clean.arcBound (h : Clean f R₀ R) {q : ℕ}
    (hq : ∀ s : Finset ℂ, (∀ w ∈ s, ‖w‖ = R ∧ (f w).re = 0) → s.card ≤ q) :
    ArcBound f R ((q + 1) * Real.pi) := by
  intro α β hαβ hβ
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨s, hs, hs'⟩ := h.exists_zeros hαβ (N := q + 1) (by push_cast; exact hcon)
  have hinj : InjOn (circleMap 0 R) s := by
    intro x hx y hy hxy
    have hx' := hs' x hx
    have hy' := hs' y hy
    exact eq_of_circleMap_eq h.pos.ne' (abs_lt.2 ⟨by linarith, by linarith⟩) hxy
  have h1 := hq (s.image (circleMap 0 R)) fun w hw => by
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨norm_circle h.pos θ, (hs' θ hθ).2.2⟩
  rw [Finset.card_image_of_injOn hinj, hs] at h1
  omega

end

end ErdosContinuumLemniscateArea
