import Conjectures.RelayInitialSlope.Main
import Conjectures.RelayInitialSlope.Stronger

/-!
# Examples for the unit-slope criterion
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {Ps : X → ℝ}

/-- An input law for which all rows have the same divergence from the output achieves capacity. -/
lemma capacityAchieving_of_dv_eq (hW : IsChannel W) (hP : IsLaw Ps)
    (hq : ∀ x y, W x y ≠ 0 → out Ps W y ≠ 0) {c : ℝ} (h : ∀ x, dv (W x) (out Ps W) = c) :
    CapacityAchieving W Ps ∧ mutInfo Ps W = c := by
  have e : mutInfo Ps W = c := by
    rw [mutInfo_eq_sum hP hW]; simp only [h, ← sum_mul, hP.sum_one, one_mul]
  refine ⟨⟨hP, fun P hP' => ?_⟩, e⟩
  have h1 := mutInfo_golden hP' hW (q := out Ps W) fun x y _ hy => hq x y hy
  simp only [h, ← sum_mul, hP'.sum_one, one_mul] at h1
  have h2 := dv_nonneg (out_isLaw hP' hW) (out_isLaw hP hW) fun y hy => by
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
    exact ((out_isLaw hP hW).nonneg y).lt_of_ne (hq x y (right_ne_zero_of_mul hx)).symm
  rw [e]; linarith

/-- The point mass at `x₀`. -/
noncomputable def pt (x₀ x : X) : ℝ := if x = x₀ then 1 else 0

lemma pt_isLaw (x₀ : X) : IsLaw (pt x₀) :=
  ⟨fun x => by unfold pt; split_ifs <;> norm_num, by simp [pt]⟩

lemma out_pt (x₀ : X) (W : X → Y → ℝ) : out (pt x₀) W = W x₀ := by
  funext y; simp [out, pt]

lemma degraded_self (W : X → Y → ℝ) : DegradedBy W W fun y z => if y = z then 1 else 0 :=
  ⟨fun y => ⟨fun z => by dsimp only; split_ifs <;> norm_num, by simp⟩, fun x z => by simp⟩

/-- **Two identical channels.** If some row charged by the optimal input has an output ratio which
varies on the support of some row, the initial slope is one. -/
theorem identical_unit_slope (hW : IsChannel W) (hPs : CapacityAchieving W Ps) {x₀ : X}
    (hx₀ : gapAt W Ps x₀ = 0) {x : X} {y y' : Y} (hy : W x y ≠ 0) (hy' : W x y' ≠ 0)
    (hne : W x₀ y / out Ps W y ≠ W x₀ y' / out Ps W y') :
    HasDerivWithinAt (capacity W W) 1 (Set.Ici 0) 0 := by
  have hT := degraded_self W
  refine (unit_slope_iff hW hW ⟨_, hT⟩ hPs).2 ?_
  refine test_of_edges hW hW hT hPs (pt_isLaw x₀) (fun x hx => ?_) (fun y z _ hz => ?_)
    (((hW x).nonneg y).lt_of_ne hy.symm) (((hW x).nonneg y').lt_of_ne hy'.symm) ?_
  · have : x = x₀ := by by_contra h; exact hx (ite_eq_right h)
    rw [this, hx₀]
  · have : y = z := by by_contra h; rw [ite_eq_right h] at hz; exact lt_irrefl _ hz
    rw [this]
  · rw [out_pt]; exact hne

/-- **Two identical positive channels of positive capacity have unit initial slope.** -/
theorem identical_positive_unit_slope (hW : IsChannel W) (h0 : ∀ x y, 0 < W x y)
    (hPs : CapacityAchieving W Ps) (hC : 0 < mutInfo Ps W) :
    HasDerivWithinAt (capacity W W) 1 (Set.Ici 0) 0 := by
  obtain ⟨x₀, -, hx₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := Ps)
    (by rw [hPs.1.sum_one]; exact one_ne_zero)
  have hg := gapAt_eq_zero hW hPs hx₀
  by_contra hno
  have hc : ∀ y y', W x₀ y / out Ps W y = W x₀ y' / out Ps W y' := fun y y' => by
    by_contra hne
    exact hno (identical_unit_slope hW hPs hg (h0 x₀ y).ne' (h0 x₀ y').ne' hne)
  have hq := out_isLaw hPs.1 hW
  have qp : ∀ y, 0 < out Ps W y := fun y => out_pos_of_row hW hPs (h0 x₀ y).ne'
  obtain ⟨y₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := W x₀)
    (by rw [(hW x₀).sum_one]; exact one_ne_zero)
  have h1 : ∀ y, W x₀ y = W x₀ y₀ / out Ps W y₀ * out Ps W y := fun y => by
    rw [← hc y y₀, div_mul_cancel₀ _ (qp y).ne']
  have h2 : W x₀ y₀ / out Ps W y₀ = 1 := by
    have := (hW x₀).sum_one
    rw [sum_congr rfl fun y _ => h1 y, ← mul_sum, hq.sum_one, mul_one] at this
    exact this
  have h3 : W x₀ = out Ps W := funext fun y => by rw [h1 y, h2, one_mul]
  unfold gapAt at hg
  rw [h3, dv_self] at hg
  linarith

/-! ### Binary symmetric channels -/

section bsc
variable {p p₁ p₂ : ℝ}

lemma bsc_pos (h0 : 0 < p) (h1 : p < 1) (x y : Bool) : 0 < bsc p x y := by
  unfold bsc; split_ifs <;> linarith

lemma h2_lt_one (h1 : p < 1 / 2) : h2 p < 1 := by
  unfold h2
  rw [div_lt_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_lt_log_two.2 (by rw [← one_div]; exact h1.ne)

/-- **The unit-slope region for binary symmetric channels.** For crossovers strictly between zero and
one half, the first relay bit buys a full bit exactly when the relay signal is at least as clean as the
direct one. -/
theorem bsc_unit_slope_iff (h1 : 0 < p₁) (h1' : p₁ < 1 / 2) (h2 : 0 < p₂) (h2' : p₂ < 1 / 2) :
    HasDerivWithinAt (capacity (bsc p₁) (bsc p₂)) 1 (Set.Ici 0) 0 ↔ p₂ ≤ p₁ := by
  have c1 := bsc_isChannel h1.le (by linarith : p₁ ≤ 1)
  have c2 := bsc_isChannel h2.le (by linarith : p₂ ≤ 1)
  have a1 := bsc_capacityAchieving h1.le (by linarith : p₁ ≤ 1)
  have a2 := bsc_capacityAchieving h2.le (by linarith : p₂ ≤ 1)
  have m1 := mutInfo_bsc h1.le (by linarith : p₁ ≤ 1)
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have d1 : 0 < 1 - 2 * p₁ := by linarith
    have h3 := slope_le_of_capacity_le c1 c2 a1 (s := ((1 - 2 * p₂) / (1 - 2 * p₁)) ^ 2)
      (fun R hR => by rw [m1]; exact bsc_capacity_le h1 hlt h2' hR) h
    have r0 : 0 ≤ (1 - 2 * p₂) / (1 - 2 * p₁) := div_nonneg (by linarith) d1.le
    have r1 : (1 - 2 * p₂) / (1 - 2 * p₁) < 1 := by rw [div_lt_one d1]; linarith
    nlinarith
  · intro hle
    rcases hle.eq_or_lt with he | hlt
    · rw [he]
      refine identical_positive_unit_slope c1 (bsc_pos h1 (by linarith)) a1 ?_
      rw [m1]; linarith [h2_lt_one h1']
    -- the relay is strictly better: compare the two divergences for a biased input
    · let P : Bool → ℝ := fun x => if x then 3 / 4 else 1 / 4
      have hP : IsLaw P := ⟨fun x => by cases x <;> norm_num [P], by norm_num [P]⟩
      have hT := bsc_degraded hlt.le h1'
      have hle' := dv_out_le c2 c1 hT a2 hP
      refine unit_slope_of_lt c1 c2 a1 hP (fun x _ => by cases x <;> norm_num [P])
        (fun z _ => by rw [out_unif_bsc, unif_bool]; norm_num)
        (fun x _ => gapAt_eq_zero c1 a1 (by rw [unif_bool]; norm_num)) (lt_of_le_of_ne hle' fun h => ?_)
      have he := (dv_eq_iff_edges c2 c1 hT a2 hP).1 h.symm
      have d2 : 0 < 1 - 2 * p₂ := by linarith
      have tpos : ∀ y z, 0 < bsc ((p₁ - p₂) / (1 - 2 * p₂)) y z :=
        bsc_pos (div_pos (by linarith) d2) (by rw [div_lt_one d2]; linarith)
      have q : ∀ y, 0 < out (unif Bool) (bsc p₂) y := fun y => by
        rw [out_unif_bsc, unif_bool]; norm_num
      have e1 := (he true true (q _) (tpos _ _)).trans (he false true (q _) (tpos _ _)).symm
      rw [out_unif_bsc, unif_bool, unif_bool] at e1
      have e2 := out_bias P p₂
      have e3 : out P (bsc p₂) true = out P (bsc p₂) false := by linarith
      rw [e3, sub_self] at e2
      norm_num [P] at e2
      linarith

/-- **The exponential converse for a noisier relay.** Every communication rate above the line of slope
`ρ²` through the direct capacity forces exponentially small success probability. -/
theorem bsc_decay (h1 : 0 < p₁) (h12 : p₁ < p₂) (h2' : p₂ < 1 / 2) {R r : ℝ}
    (hr : 1 - h2 p₁ + ((1 - 2 * p₂) / (1 - 2 * p₁)) ^ 2 * R < r) :
    ∃ E : ℝ, 0 < E ∧ ∀ (n M ℓ : ℕ) (S : Type) (_ : Fintype S) (σ : S → ℝ)
      (c : S → RelayCode Bool Unit Bool Bool n M ℓ), IsLaw σ → 0 < n → (2 : ℝ) ^ (n * r) ≤ M →
      (ℓ : ℝ) ≤ 2 ^ (n * R) →
      ∑ s, σ s * (c s).success (prim (bsc p₁) (bsc p₂)) ≤ 2 ^ (-(n * E)) :=
  decay_of_exponent_pos (bsc_isChannel h1.le (by linarith)) (bsc_isChannel (by linarith) (by linarith))
    (bsc_exponent_pos h1 h12 h2' hr)

end bsc

/-! ### Erasure channels and noiseless channels -/

/-- The binary erasure channel with erasure probability `e`. -/
noncomputable def bec (e : ℝ) (x : Bool) : Option Bool → ℝ
  | none => e
  | some y => if y = x then 1 - e else 0

/-- **Two copies of a binary erasure channel have unit initial slope.** -/
theorem bec_unit_slope {e : ℝ} (h0 : 0 < e) (h1 : e < 1) :
    HasDerivWithinAt (capacity (bec e) (bec e)) 1 (Set.Ici 0) 0 := by
  have hc : IsChannel (bec e) := fun x => ⟨fun y => by
    rcases y with _ | y
    · exact h0.le
    · simp only [bec]; split_ifs <;> linarith, by
    rw [Fintype.sum_option]; cases x <;> simp [bec]⟩
  have q0 : out (unif Bool) (bec e) none = e := by simp [out, unif, bec]
  have q1 : ∀ b, out (unif Bool) (bec e) (some b) = (1 - e) / 2 := fun b => by
    cases b <;> simp [out, unif, bec] <;> ring
  have h1' : 0 < 1 - e := by linarith
  have hd : ∀ x, dv (bec e x) (out (unif Bool) (bec e)) = 1 - e := fun x => by
    have e1 : (1 - e) / ((1 - e) / 2) = 2 := by field_simp
    unfold dv
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [q0, q1]
    cases x <;> simp [bec, div_self h0.ne', e1]
  obtain ⟨hP, -⟩ := capacityAchieving_of_dv_eq hc isLaw_unif_bool (fun x y _ => by
    rcases y with _ | y
    · rw [q0]; exact h0.ne'
    · rw [q1]; linarith) hd
  refine identical_unit_slope hc hP (x₀ := false) (x := false) (y := some false) (y' := none)
    (gapAt_eq_zero hc hP (by rw [unif_bool]; norm_num)) ?_ ?_ ?_
  · simp [bec]; linarith
  · simpa [bec] using h0.ne'
  · rw [q0, q1]
    simp only [bec, ite_true]
    rw [div_self h0.ne', show (1 - e) / ((1 - e) / 2) = 2 by field_simp]; norm_num

/-- **Two noiseless copies.** The relay gives no gain at any pipe rate. -/
theorem noiseless_capacity [Nonempty X] {R : ℝ} (hR : 0 ≤ R)
    (hPs : CapacityAchieving (fun x y : X => if x = y then (1 : ℝ) else 0) Ps) :
    capacity (fun x y : X => if x = y then (1 : ℝ) else 0) (fun x y : X => if x = y then (1 : ℝ) else 0) R =
      mutInfo Ps fun x y : X => if x = y then (1 : ℝ) else 0 := by
  set W : X → X → ℝ := fun x y => if x = y then 1 else 0 with hWd
  have hW : IsChannel W := fun x => ⟨fun y => by simp only [hWd]; split_ifs <;> norm_num, by simp [hWd]⟩
  have hT := degraded_self W
  have hrow : ∀ x y, W x y ≠ 0 → y = x := fun x y h => by
    by_contra hne; exact h (ite_eq_right fun h => hne h.symm)
  have hout : ∀ P : X → ℝ, out P W = P := fun P => funext fun y => by simp [out, hWd]
  have hc : Compares W W Ps (fun x => x) 1 := fun k P r hP hr hk hrp => by
    have e1 : ∀ v : X → ℝ, IsLaw v → (∀ x, v x ≠ 0 → x = k) → v = pt k := fun v hv h => by
      funext x
      unfold pt
      split_ifs with hx
      · rw [hx, ← hv.sum_one, sum_eq_single k (fun x _ hx => by by_contra h'; exact hx (h x h'))
          (by simp)]
      · by_contra h'; exact hx (h x h')
    have e2 := e1 P hP hk
    rw [hout] at hrp
    have e3 := e1 r hr fun z hz => hk z (hrp z hz)
    have g0 : 0 ≤ ∑ x, P x * gapAt W Ps x :=
      sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) (gapAt_nonneg hW hPs x)
    rw [hout P, ← e2, e3] at *
    rw [dv_self]
    linarith
  have h1 := threshold_le_of_compares hW hW hT hPs hc le_rfl (cY := fun y => y) (cZ := fun z => z)
    hrow hrow R
  refine le_antisymm ((capacity_le_threshold hW hW hR).trans (by simpa using h1)) ?_
  rw [← capacity_zero hW hW hPs]
  exact csSup_le ⟨0, achievable_zero hW hW le_rfl⟩ fun r hr => (hr.mono hR le_rfl).le_capacity hW hW

/-! ### A destination with two observations -/

/-- The destination sees two conditionally independent observations. -/
def two (W₁ W₂ : Bool → Bool → ℝ) (x : Bool) (y : Bool × Bool) : ℝ := W₁ x y.1 * W₂ x y.2

lemma two_isChannel {W₁ W₂ : Bool → Bool → ℝ} (h1 : IsChannel W₁) (h2 : IsChannel W₂) :
    IsChannel (two W₁ W₂) := fun x => ⟨fun y => mul_nonneg ((h1 x).nonneg _) ((h2 x).nonneg _), by
  rw [Fintype.sum_prod_type]
  simp only [two, ← mul_sum, (h2 x).sum_one, mul_one, (h1 x).sum_one]⟩

lemma two_degraded {W₁ W₂ : Bool → Bool → ℝ} (h2 : IsChannel W₂) :
    DegradedBy (two W₁ W₂) W₁ fun y z => if y.1 = z then 1 else 0 :=
  ⟨fun y => ⟨fun z => by dsimp only; split_ifs <;> norm_num, by simp⟩, fun x z => by
    rw [Fintype.sum_prod_type]
    simp only [two, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, ← mul_sum, (h2 x).sum_one, mul_one]⟩

lemma two_capacityAchieving {p p' : ℝ} (h0 : 0 < p) (h1 : p < 1) (h0' : 0 < p') (h1' : p' < 1) :
    CapacityAchieving (two (bsc p) (bsc p')) (unif Bool) := by
  have hc := two_isChannel (bsc_isChannel h0.le h1.le) (bsc_isChannel h0'.le h1'.le)
  refine (capacityAchieving_of_dv_eq hc isLaw_unif_bool (fun x y _ => ne_of_gt ?_)
    (c := dv (two (bsc p) (bsc p') true) (out (unif Bool) (two (bsc p) (bsc p')))) fun x => ?_).1
  · refine sum_pos (fun x _ => mul_pos (by rw [unif_bool]; norm_num)
      (mul_pos (bsc_pos h0 h1 _ _) (bsc_pos h0' h1' _ _))) ⟨true, mem_univ _⟩
  · cases x
    · unfold dv
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, out, unif_bool, two, bsc]
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
      rw [add_comm (1 / 2 * (p * p')), add_comm (1 / 2 * (p * (1 - p'))),
        add_comm (1 / 2 * ((1 - p) * p')), add_comm (1 / 2 * ((1 - p) * (1 - p')))]
      ring
    · rfl

/-- **A disconnected simulation does not suffice.** The destination sees two independent observations
of crossovers `1/5` and `1/4`, the relay one of crossover `1/5`. The initial slope is not one. -/
theorem two_not_unit_slope :
    ¬ HasDerivWithinAt (capacity (two (bsc (1 / 5)) (bsc (1 / 4))) (bsc (1 / 5))) 1 (Set.Ici 0) 0 := by
  have b1 := bsc_isChannel (p := 1 / 5) (by norm_num) (by norm_num)
  have b2 := bsc_isChannel (p := 1 / 4) (by norm_num) (by norm_num)
  have hW := two_isChannel b1 b2
  have hT := two_degraded (W₁ := bsc (1 / 5)) b2
  have hP := two_capacityAchieving (p := 1 / 5) (p' := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [unit_slope_iff hW b1 ⟨_, hT⟩ hP, unitSlopeTest_iff_edges hW b1 hT hP]
  rintro ⟨P, hP', -, he, x, z, z', -, -, h⟩
  have q : ∀ y, 0 < out (unif Bool) (two (bsc (1 / 5)) (bsc (1 / 4))) y := fun y => by
    rcases y with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [out, unif, two, bsc]
  have e1 := (he (true, true) true (q _) (by simp)).trans (he (true, false) true (q _) (by simp)).symm
  have s := hP'.sum_one
  rw [Fintype.sum_bool] at s
  norm_num [out, unif, two, bsc] at e1
  have e2 : P true = 1 / 2 := by linarith
  have e3 : P false = 1 / 2 := by linarith
  have e4 : P = unif Bool := by funext b; cases b <;> simp [e2, e3, unif]
  rw [e4, out_unif_bsc] at h
  simp [unif] at h

/-- If the second observation is a fair coin, the initial slope is one. -/
theorem two_coin_unit_slope :
    HasDerivWithinAt (capacity (two (bsc (1 / 5)) (bsc (1 / 2))) (bsc (1 / 5))) 1 (Set.Ici 0) 0 := by
  have b1 := bsc_isChannel (p := 1 / 5) (by norm_num) (by norm_num)
  have b2 := bsc_isChannel (p := 1 / 2) (by norm_num) (by norm_num)
  have hW := two_isChannel b1 b2
  have hT := two_degraded (W₁ := bsc (1 / 5)) b2
  have hP := two_capacityAchieving (p := 1 / 5) (p' := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine (unit_slope_iff hW b1 ⟨_, hT⟩ hP).2 (test_of_edges hW b1 hT hP (pt_isLaw true)
    (fun x _ => gapAt_eq_zero hW hP (by rw [unif_bool]; norm_num)) (fun y z _ hz => ?_)
    (x := true) (z := true) (z' := false) (by norm_num [bsc]) (by norm_num [bsc]) ?_)
  · have : y.1 = z := by by_contra h; rw [ite_eq_right h] at hz; exact lt_irrefl _ hz
    rcases y with ⟨a, b⟩
    simp only at this
    subst this
    rw [out_pt, out_pt]
    cases a <;> cases b <;> norm_num [out, unif, two, bsc]
  · rw [out_pt, out_unif_bsc]; norm_num [bsc, unif]

end RelayInitialSlope
