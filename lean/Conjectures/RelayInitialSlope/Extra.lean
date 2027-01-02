import Conjectures.RelayInitialSlope.Concave
import Conjectures.RelayInitialSlope.Examples
import Conjectures.RelayInitialSlope.TwoAuxMax

/-!
# Supplements

The cost inequality (10) with a positive part, attainment of the entropy bound `fmax`, an exponent
above the two-auxiliary bound which does not depend on the channel, the case of zero direct capacity,
and an inactive row which creates unit slope.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

section ten
variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
variable {W : 𝒳 → 𝒴 → ℝ} {V : 𝒳 → 𝒵 → ℝ} {P₀ P₁ : 𝒳 → ℝ}

/-- **Inequality (10)** with its positive part. The alternative has density `2 ^ S` and weight
`2 ^ (-t)`, and the last two terms on the left are the error. -/
theorem reportCost_mix_ge_pos (hV : IsChannel V) (J : 𝒵 → Bool) (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁)
    (hW : IsChannel W) {t : ℝ} (ht : 0 < t) {S : 𝒴 → ℝ}
    (hS : ∀ y, out P₁ W y ≠ 0 → out P₁ W y = out P₀ W y * 2 ^ S y) :
    2 ^ (-t) * (∑ y, hit P₁ W V J y * max (t - S y) 0) + 2 ^ (-t) * Real.logb 2 (1 - 2 ^ (-t)) -
      (∑ x, P₀ x * acc V J x) / Real.log 2 ≤ reportCost (mix (2 ^ (-t)) P₀ P₁) W V J := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := 2 ^ (-t) with hα
  have h0 : 0 < α := by positivity
  have h1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine le_trans ?_ (reportCost_ge hV J (mix_isLaw h0.le h1.le hP₀ hP₁) hW)
  have c1 : 0 < 1 - α := by linarith
  have cl : Real.logb 2 (1 - α) ≤ 0 := Real.logb_nonpos (by norm_num) c1.le (by linarith)
  have key : ∀ y, α * (hit P₁ W V J y * max (t - S y) 0) +
      α * hit P₁ W V J y * Real.logb 2 (1 - α) - hit P₀ W V J y / Real.log 2 ≤
      hit (mix α P₀ P₁) W V J y * Real.logb 2 (out (mix α P₀ P₁) W y / hit (mix α P₀ P₁) W V J y) := by
    intro y
    have a1 := hit_nonneg hV J hP₁ hW y
    have a2 := hit_nonneg hV J hP₀ hW y
    have a3 := hit_le_out hV J hP₁ hW y
    have a4 := hit_le_out hV J hP₀ hW y
    have a5 := hit_le_out hV J (mix_isLaw h0.le h1.le hP₀ hP₁) hW y
    have t1 := cost_term (L := α * hit P₁ W V J y) (S := hit (mix α P₀ P₁) W V J y)
      (U := α * out P₁ W y) (M := out (mix α P₀ P₁) W y) (by positivity)
      (by rw [hit_mix]; nlinarith) (by nlinarith) a5
    have t2 := div_le_div_of_nonneg_right t1 l2.le
    rw [mul_div_assoc (hit (mix α P₀ P₁) W V J y)] at t2
    refine le_trans ?_ t2
    have e : (α * hit P₁ W V J y * Real.log (out (mix α P₀ P₁) W y / (α * out P₁ W y)) -
        (hit (mix α P₀ P₁) W V J y - α * hit P₁ W V J y)) / Real.log 2 =
        α * hit P₁ W V J y * Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) -
        (1 - α) * hit P₀ W V J y / Real.log 2 := by
      rw [hit_mix]; unfold Real.logb; ring
    rw [e]
    have a6 : (1 - α) * hit P₀ W V J y / Real.log 2 ≤ hit P₀ W V J y / Real.log 2 :=
      div_le_div_of_nonneg_right (by nlinarith) l2.le
    refine sub_le_sub ?_ a6
    by_cases hz : hit P₁ W V J y = 0
    · simp [hz]
    have b1 : 0 < hit P₁ W V J y := a1.lt_of_ne (Ne.symm hz)
    have b2 : 0 < out P₁ W y := b1.trans_le a3
    have b3 : 0 < α * out P₁ W y := by positivity
    have b4 : 0 ≤ out P₀ W y := a2.trans a4
    have h5 : 0 ≤ α * hit P₁ W V J y := by positivity
    have g1 : Real.logb 2 (1 - α) ≤ Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) :=
      cl.trans (Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ b3, out_mix]; nlinarith))
    have g2 : t - S y + Real.logb 2 (1 - α) ≤
        Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) := by
      have h3 : α * out P₁ W y * 2 ^ (t - S y) = out P₀ W y := by
        rw [hS y b2.ne', hα]
        have : (2 : ℝ) ^ (-t) * 2 ^ S y * 2 ^ (t - S y) = 1 := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          ring_nf; exact Real.rpow_zero 2
        linear_combination out P₀ W y * this
      rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos (by rw [out_mix]; nlinarith) b3),
        Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) c1,
        le_div_iff₀ b3, out_mix]
      nlinarith
    have g3 : max (t - S y) 0 + Real.logb 2 (1 - α) ≤
        Real.logb 2 (out (mix α P₀ P₁) W y / (α * out P₁ W y)) := by
      rcases le_total (t - S y) 0 with h | h
      · rw [max_eq_right h, zero_add]; exact g1
      · rw [max_eq_left h]; exact g2
    have := mul_le_mul_of_nonneg_left g3 h5
    linarith
  refine le_trans ?_ (sum_le_sum fun y _ => key y)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← sum_div, sum_hit hV J hW,
    sum_hit hV J hW]
  have h5 : ∑ x, P₁ x * acc V J x ≤ 1 := by
    rw [← hP₁.sum_one]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (hP₁.nonneg x) (acc_le_one hV J x)
  have h6 := mul_le_mul_of_nonneg_left h5 h0.le
  nlinarith [mul_nonneg (sub_nonneg.2 h6) (neg_nonneg.2 cl)]

end ten

/-- The bound `fmax` is attained, so it is the largest entropy of a letter which is nonzero with
probability at most `t`. -/
theorem exists_H_eq_fmax {k : ℕ} [NeZero k] {t : ℝ} (ht : 0 ≤ t) : ∃ p : Fin k → ℝ, IsLaw p ∧
    ∑ a, p a * (if a ≠ 0 then 1 else 0) ≤ t ∧ H p id = fmax k t := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  swap
  · have : Subsingleton (Fin k) := by
      have : k = 1 := le_antisymm hk (Nat.pos_of_ne_zero (NeZero.ne k))
      subst this; infer_instance
    have hl : IsLaw fun a : Fin k => if a = 0 then (1 : ℝ) else 0 :=
      ⟨fun a => by split_ifs <;> norm_num, by simp⟩
    refine ⟨_, hl, ?_, ?_⟩
    · refine le_trans (le_of_eq (sum_eq_zero fun a _ => ?_)) ht
      by_cases h : a = 0 <;> simp [h]
    · rw [H_const hl fun _ _ => Subsingleton.elim _ _]; simp [fmax, hk]
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  set s := min t (1 - 1 / (k : ℝ)) with hs
  have s0 : 0 ≤ s := le_min ht h0
  have s1 : s ≤ 1 := (min_le_right _ _).trans (sub_le_self _ (by positivity))
  let c : Fin k → ℝ := fun a => if a = 0 then 1 - s else s / (k - 1)
  have hk2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have split : ∀ u v : ℝ, ∑ a : Fin k, (if a = 0 then u else v) = u + (k - 1) * v := fun u v => by
    have : ∀ a : Fin k, (if a = 0 then u else v) = (if a = 0 then u - v else 0) + v := fun a => by
      split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have cl : IsLaw c := ⟨fun a => by
    simp only [c]; split_ifs
    exacts [by linarith, div_nonneg s0 (by linarith)], by rw [split]; field_simp; ring⟩
  refine ⟨c, cl, ?_, ?_⟩
  · have : ∀ a, c a * (if a ≠ 0 then 1 else 0) = if a = 0 then 0 else s / (k - 1) := fun a => by
      by_cases h : a = 0 <;> simp [c, h]
    simp only [this]
    rw [split, zero_add, mul_div_cancel₀ _ hk2]
    exact min_le_left _ _
  · have e1 : push c id = c := by
      funext a; unfold push; simp only [id]; rw [sum_eq_single a (fun b _ h => by simp [h]) (by simp)]; simp
    rw [H_eq_sum_push, e1]
    have : ∀ a, c a * Real.logb 2 (c a) = if a = 0 then (1 - s) * Real.logb 2 (1 - s) else
        s / (k - 1) * Real.logb 2 (s / (k - 1)) := fun a => by
      by_cases h : a = 0 <;> simp [c, h]
    simp only [this]
    rw [split, ← mul_assoc, mul_div_cancel₀ _ hk2]
    unfold fmax
    rw [ite_eq_right (by omega), ← hs]
    unfold Real.qaryEntropy Real.binEntropy Real.logb
    push_cast
    rw [Real.log_inv, Real.log_inv]
    rcases s0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' hk2]; ring

/-- **The exponent above the two-auxiliary bound depends only on the two output alphabet sizes and the
gap.** It is chosen before the input alphabets, the channel and the randomized code. -/
theorem exists_uniform_success_le_two_rpow (kY kZ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (X A Y Z : Type) [Fintype X] [Fintype A] [Fintype Y] [Fintype Z] [Nonempty Y]
      [Nonempty Z], Fintype.card Y = kY → Fintype.card Z = kZ → ∀ K : X → A → Y × Z → ℝ,
      IsRelayChannel K → ∀ (n M : ℕ) (S : Type) (_ : Fintype S) (σ : S → ℝ)
        (c : S → RelayCode X A Y Z n M 1), IsLaw σ → 0 < M → twoAux K + δ ≤ Real.logb 2 M / n →
        ∑ s, σ s * (c s).success K ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) := by
  obtain ⟨ε, h0, h1⟩ := exists_loss_lt kY kZ hδ
  refine ⟨ε, h0, ?_⟩
  intro X A Y Z _ _ _ _ _ _ hY hZ K hK n M S _ σ c hσ hM hr
  have one : ∀ s, (c s).success K ≤ (2 : ℝ) ^ (-((n : ℝ) * ε)) := fun s => by
    by_contra h
    push Not at h
    have hs : 0 < (c s).success K := (Real.rpow_pos_of_pos (by norm_num) _).trans h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h2 := (c s).success_le_one hK hM
      simp only [CharP.cast_eq_zero, zero_mul, neg_zero, Real.rpow_zero] at h
      exact absurd h2 (not_le.2 h)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := (c s).rate_le_twoAux hK hs hn hM rfl
    have h3 : -Real.logb 2 ((c s).success K) / n ≤ ε := by
      rw [div_le_iff₀' hn', neg_le]
      exact (Real.le_logb_iff_rpow_le (by norm_num) hs).2 h.le
    have h4 := loss_mono kY kZ h3
    rw [hY, hZ] at h2
    unfold loss at h4 h1
    linarith
  calc _ ≤ ∑ s, σ s * (2 : ℝ) ^ (-((n : ℝ) * ε)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (one s) (hσ.nonneg s)
    _ = _ := by rw [← sum_mul, hσ.sum_one, one_mul]

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {Ps : X → ℝ}

/-- **Zero direct capacity.** If the direct channel has capacity zero, a degraded relay gives no gain
at any pipe rate. -/
theorem capacity_eq_zero (hW : IsChannel W) (hV : IsChannel V) (hd : Degraded W V)
    (hPs : CapacityAchieving W Ps) (h0 : mutInfo Ps W = 0) {R : ℝ} (hR : 0 ≤ R) :
    capacity W V R = 0 := by
  have := nonempty_of_isLaw hPs.1
  obtain ⟨T, hT⟩ := hd
  have hq := out_isLaw hPs.1 hW
  have hrow : ∀ x, W x = out Ps W := fun x => by
    have hp : ∀ y, 0 < W x y → 0 < out Ps W y := fun y h => out_pos_of_row hW hPs h.ne'
    refine eq_of_dv_eq_zero (hW x) hq hp (le_antisymm ?_ (dv_nonneg (hW x) hq hp))
    have := gapAt_nonneg hW hPs x
    unfold gapAt at this; linarith
  have hVrow : ∀ x, V x = out Ps V := fun x => funext fun z => by
    rw [out_degraded hT, hT.2, hrow x]
  have hc : Compares W V Ps (fun _ => ()) 1 := fun k P r hP _ _ _ => by
    have e1 : out P V = out Ps V := funext fun z => by
      unfold out
      have e : ∀ x, V x z = out Ps V z := fun x => congrFun (hVrow x) z
      simp only [e, ← sum_mul, hP.sum_one, hPs.1.sum_one]
    have g0 : 0 ≤ ∑ x, P x * gapAt W Ps x :=
      sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) (gapAt_nonneg hW hPs x)
    have d0 := dv_nonneg (out_isLaw hP hW) hq fun y h => out_pos_of_out hW hPs h
    rw [e1]; linarith
  have h1 := threshold_le_of_compares hW hV hT hPs hc le_rfl (cY := fun _ => ()) (cZ := fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) R
  refine le_antisymm ((capacity_le_threshold hW hV hR).trans (by simpa [h0] using h1)) ?_
  exact (achievable_zero hW hV hR).le_capacity hW hV

/-- Two noiseless rows and a third row which is a fair coin. -/
noncomputable def coinRow : Option Bool → Bool → ℝ
  | none => fun _ => 1 / 2
  | some x => fun y => if x = y then 1 else 0

/-- The uniform law on the two noiseless rows. -/
noncomputable def halfSome : Option Bool → ℝ
  | none => 0
  | some _ => 1 / 2

/-- **The row which witnesses the variation may be inactive.** Two noiseless copies of a bit have no
gain. After adding a third input row which is a fair coin at each terminal, the direct capacity is
still one bit, this row is not used at capacity, and the initial slope is one. -/
theorem coinRow_unit_slope : CapacityAchieving coinRow halfSome ∧ mutInfo halfSome coinRow = 1 ∧
    0 < gapAt coinRow halfSome none ∧
    HasDerivWithinAt (capacity coinRow coinRow) 1 (Set.Ici 0) 0 := by
  have hW : IsChannel coinRow := fun x => by
    rcases x with _ | x
    · exact ⟨fun _ => by norm_num [coinRow], by norm_num [coinRow]⟩
    · exact ⟨fun y => by simp only [coinRow]; split_ifs <;> norm_num, by simp [coinRow]⟩
  have hP : IsLaw halfSome := ⟨fun x => by rcases x with _ | x <;> norm_num [halfSome], by
    norm_num [Fintype.sum_option, halfSome]⟩
  have q : ∀ y, out halfSome coinRow y = 1 / 2 := fun y => by
    cases y <;> norm_num [out, Fintype.sum_option, halfSome, coinRow]
  have d1 : ∀ x, dv (coinRow (some x)) (out halfSome coinRow) = 1 := fun x => by
    unfold dv
    simp only [q]
    cases x <;> simp [coinRow]
  have d0 : dv (coinRow none) (out halfSome coinRow) = 0 := by
    unfold dv
    simp only [q]
    norm_num [coinRow]
  have e : mutInfo halfSome coinRow = 1 := by
    rw [mutInfo_eq_sum hP hW, Fintype.sum_option]
    simp only [d1, d0]
    norm_num [halfSome]
  have hc : CapacityAchieving coinRow halfSome := ⟨hP, fun P hP' => by
    have h1 := mutInfo_golden hP' hW (q := out halfSome coinRow) fun x y _ _ => by
      rw [q]; norm_num
    have h2 := dv_nonneg (out_isLaw hP' hW) (out_isLaw hP hW) fun y _ => by rw [q]; norm_num
    have h3 := hP'.sum_one
    have h4 := hP'.nonneg none
    rw [Fintype.sum_option] at h1 h3
    simp only [d1, d0, mul_one, mul_zero] at h1
    rw [e]; linarith⟩
  refine ⟨hc, e, by unfold gapAt; rw [e, d0]; norm_num, ?_⟩
  refine identical_unit_slope hW hc (x₀ := some true) (x := none) (y := true) (y' := false) ?_ ?_ ?_ ?_
  · unfold gapAt; rw [e, d1]; norm_num
  · norm_num [coinRow]
  · norm_num [coinRow]
  · rw [q, q]; norm_num [coinRow]

end RelayInitialSlope
