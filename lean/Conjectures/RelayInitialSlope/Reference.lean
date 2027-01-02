import Conjectures.RelayInitialSlope.Primitive

/-!
# The capacity-achieving reference

For a capacity-achieving input `P` of `W` with output law `q`, every row satisfies
`D(W_x ‖ q) ≤ C`, so no row charges a symbol missing from `q`. Symbols outside the support of `q` are
therefore impossible and contribute zero to every expression.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z S : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

/-- Relative entropy in bits. It is used only for laws `p` which charge no zero of `q`. -/
noncomputable def dv (p q : S → ℝ) : ℝ := ∑ s, p s * Real.logb 2 (p s / q s)

/-- The output law of the channel `W` for the input law `P`. -/
def out (P : X → ℝ) (W : X → Y → ℝ) (y : Y) : ℝ := ∑ x, P x * W x y

/-- The gap `g(x) = C - D(W_x ‖ q)` for the input law `P`. It is nonnegative when `P` achieves
capacity. -/
noncomputable def gapAt (W : X → Y → ℝ) (P : X → ℝ) (x : X) : ℝ :=
  mutInfo P W - dv (W x) (out P W)

lemma out_isLaw {P : X → ℝ} {W : X → Y → ℝ} (hP : IsLaw P) (hW : IsChannel W) :
    IsLaw (out P W) where
  nonneg y := sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) ((hW x).nonneg y)
  sum_one := by
    unfold out
    rw [sum_comm]
    simp only [← mul_sum, (hW _).sum_one, mul_one]
    exact hP.sum_one

lemma push_snd_ioLaw (P : X → ℝ) (W : X → Y → ℝ) : push (ioLaw P W) Prod.snd = out P W := by
  funext y
  unfold push ioLaw out
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by simp

lemma push_fst_ioLaw (P : X → ℝ) {W : X → Y → ℝ} (hW : IsChannel W) :
    push (ioLaw P W) Prod.fst = P := by
  funext x
  unfold push ioLaw
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp [← mul_sum, (hW _).sum_one]
  · intro b _ hb; simp [hb]
  · simp

/-- Gibbs' inequality. -/
lemma dv_nonneg {p q : S → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ s, 0 < p s → 0 < q s) :
    0 ≤ dv p q := by
  have h1 := tv_sq_le hp hq h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h1) (by positivity)

lemma eq_of_dv_eq_zero {p q : S → ℝ} (hp : IsLaw p) (hq : IsLaw q) (h : ∀ s, 0 < p s → 0 < q s)
    (h0 : dv p q = 0) : p = q := by
  have h1 := tv_sq_le hp hq h
  have h2 : tv p q = 0 := by
    unfold dv at h0
    rw [h0, mul_zero] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  rw [tv_eq hp hq, div_eq_zero_iff] at h2
  have h3 := h2.resolve_right two_ne_zero
  funext s
  have := (sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg _).1 h3 s (mem_univ s)
  linarith [abs_eq_zero.1 this]

lemma dv_self (p : S → ℝ) : dv p p = 0 := by
  refine sum_eq_zero fun s _ => ?_
  by_cases h : p s = 0
  · simp [h]
  · rw [div_self h]; simp

lemma dv_term {p q : ℝ} (h : p ≠ 0 → q ≠ 0) :
    p * Real.logb 2 (p / q) = p * Real.logb 2 p - p * Real.logb 2 q := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [Real.logb_div h0 (h h0)]; ring

variable {W : X → Y → ℝ} {P : X → ℝ}

/-- The decomposition of mutual information relative to any output law. -/
lemma mutInfo_golden (hP : IsLaw P) (hW : IsChannel W) {q : Y → ℝ}
    (hq : ∀ x y, P x ≠ 0 → W x y ≠ 0 → q y ≠ 0) :
    mutInfo P W = ∑ x, P x * dv (W x) q - dv (out P W) q := by
  have hl := ioLaw_isLaw hP hW
  have e1 : mutInfo P W = ∑ v, ioLaw P W v * (Real.logb 2 (ioLaw P W v) - Real.logb 2 (P v.1) -
      Real.logb 2 (out P W v.2)) := by
    have m1 : ∀ v, mass (ioLaw P W) Prod.fst v = P v.1 := fun v => by
      rw [mass_eq_push, push_fst_ioLaw P hW]
    have m2 : ∀ v, mass (ioLaw P W) Prod.snd v = out P W v.2 := fun v => by
      rw [mass_eq_push, push_snd_ioLaw]
    have m3 : ∀ v, mass (ioLaw P W) (Prod.fst ⋈ Prod.snd) v = ioLaw P W v := fun v => by
      unfold mass; simp only [pr_apply, Prod.mk.eta]; simp
    unfold mutInfo MI H
    simp only [m1, m2, m3, mul_sub, sum_sub_distrib]; ring
  have e2 : dv (out P W) q = ∑ v, ioLaw P W v * (Real.logb 2 (out P W v.2) - Real.logb 2 (q v.2)) := by
    rw [← sum_push (ioLaw P W) Prod.snd fun y => Real.logb 2 (out P W y) - Real.logb 2 (q y),
      push_snd_ioLaw]
    refine sum_congr rfl fun y _ => ?_
    rw [dv_term, mul_sub]
    intro h0
    obtain ⟨x, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hq x y (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)
  have e3 : ∑ x, P x * dv (W x) q = ∑ v, ioLaw P W v * (Real.logb 2 (W v.1 v.2) -
      Real.logb 2 (q v.2)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    unfold dv
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h0 : P x = 0
    · simp [h0, ioLaw]
    · rw [dv_term (hq x y h0)]; simp only [ioLaw]; ring
  rw [e1, e2, e3, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h0 : ioLaw P W v = 0
  · simp [h0]
  · have h1 : Real.logb 2 (ioLaw P W v) = Real.logb 2 (P v.1) + Real.logb 2 (W v.1 v.2) :=
      Real.logb_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    rw [h1]; ring

lemma out_ne_zero (hP : IsLaw P) (hW : IsChannel W) {x : X} {y : Y} (h : P x ≠ 0) (h' : W x y ≠ 0) :
    out P W y ≠ 0 := by
  refine ne_of_gt (sum_pos' (fun x _ => mul_nonneg (hP.nonneg x) ((hW x).nonneg y))
    ⟨x, mem_univ _, mul_pos ((hP.nonneg x).lt_of_ne h.symm) (((hW x).nonneg y).lt_of_ne h'.symm)⟩)

lemma mutInfo_eq_sum (hP : IsLaw P) (hW : IsChannel W) :
    mutInfo P W = ∑ x, P x * dv (W x) (out P W) := by
  rw [mutInfo_golden hP hW (fun x y h h' => out_ne_zero hP hW h h'), dv_self, sub_zero]

section optimal
variable (hW : IsChannel W) (hP : CapacityAchieving W P)
include hW hP

/-- Mixing in a row with small probability. -/
lemma dv_mix_le (x : X) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    dv (W x) (fun y => (1 - t) * out P W y + t * W x y) ≤ mutInfo P W := by
  set P' : X → ℝ := fun x' => (1 - t) * P x' + t * (if x' = x then 1 else 0) with hP'
  have hl := hP.1
  have l' : IsLaw P' := ⟨fun x' => add_nonneg (mul_nonneg (by linarith) (hl.nonneg _))
    (mul_nonneg h0.le (by split_ifs <;> norm_num)), by
      simp only [hP', sum_add_distrib, ← mul_sum, hl.sum_one]; simp⟩
  have o' : out P' W = fun y => (1 - t) * out P W y + t * W x y := by
    funext y
    unfold out
    simp only [hP', add_mul, sum_add_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · simp
  have pos : ∀ y, out P W y ≠ 0 → out P' W y ≠ 0 := fun y hy => by
    rw [o']
    have a1 := (out_isLaw hl hW).nonneg y
    have a2 := mul_pos (show 0 < 1 - t by linarith) (a1.lt_of_ne hy.symm)
    have a3 := mul_nonneg h0.le ((hW x).nonneg y)
    exact ne_of_gt (by linarith)
  have g1 := mutInfo_golden hl hW (q := out P' W) fun x y h h' => pos y (out_ne_zero hl hW h h')
  have g2 := mutInfo_eq_sum l' hW
  have g3 := hP.2 P' l'
  have g4 := dv_nonneg (out_isLaw hl hW) (out_isLaw l' hW) fun y hy =>
    ((out_isLaw l' hW).nonneg y).lt_of_ne (pos y hy.ne').symm
  have g5 : ∑ x', P' x' * dv (W x') (out P' W) =
      (1 - t) * ∑ x', P x' * dv (W x') (out P' W) + t * dv (W x) (out P' W) := by
    simp only [hP', add_mul, sum_add_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · simp
  rw [g2, g5] at g3
  rw [← o']
  have g6 : (1 - t) * mutInfo P W ≤ (1 - t) * ∑ x', P x' * dv (W x') (out P' W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have : t * dv (W x) (out P' W) ≤ t * mutInfo P W := by linarith
  exact le_of_mul_le_mul_left this h0

/-- No row charges a symbol which the capacity-achieving output law misses. -/
theorem out_pos_of_row {x : X} {y : Y} (h : W x y ≠ 0) : 0 < out P W y := by
  have hq := out_isLaw hP.1 hW
  refine (hq.nonneg y).lt_of_ne fun h0 => ?_
  have w0 : 0 < W x y := ((hW x).nonneg y).lt_of_ne h.symm
  set c := ∑ y', W x y' * Real.logb 2 (W x y')
  obtain ⟨m, hm⟩ := exists_nat_gt ((mutInfo P W - c) / W x y)
  rw [div_lt_iff₀ w0] at hm
  have t0 : (0 : ℝ) < 2 ^ (-((m : ℝ) + 1)) := by positivity
  have t1 : (2 : ℝ) ^ (-((m : ℝ) + 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have h1 := dv_mix_le hW hP x t0 t1
  set t : ℝ := 2 ^ (-((m : ℝ) + 1)) with ht
  have wle : ∀ y', W x y' ≤ 1 := fun y' => by
    rw [← (hW x).sum_one]; exact single_le_sum (fun i _ => (hW x).nonneg i) (mem_univ y')
  have qle : ∀ y', out P W y' ≤ 1 := fun y' => by
    rw [← hq.sum_one]; exact single_le_sum (fun i _ => hq.nonneg i) (mem_univ y')
  have h2 : c + W x y * ((m : ℝ) + 1) ≤ dv (W x) fun y => (1 - t) * out P W y + t * W x y := by
    have e : W x y * ((m : ℝ) + 1) = ∑ y', if y' = y then W x y * ((m : ℝ) + 1) else 0 := by simp
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun y' _ => ?_
    have n0 := (hW x).nonneg y'
    rcases n0.eq_or_lt with h3 | h3
    · have : y' ≠ y := fun e => by rw [e] at h3; exact h h3.symm
      simp [← h3, this]
    · have n1 : 0 < (1 - t) * out P W y' + t * W x y' :=
        add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hq.nonneg _)) (mul_pos t0 h3)
      rw [dv_term fun _ => n1.ne', sub_eq_add_neg]
      refine add_le_add le_rfl ?_
      rw [← mul_neg]
      split_ifs with h4
      · subst h4
        refine mul_le_mul_of_nonneg_left ?_ n0
        rw [← h0, mul_zero, zero_add, Real.logb_mul t0.ne' h3.ne', ht,
          Real.logb_rpow (by norm_num) (by norm_num)]
        have := Real.logb_nonpos (b := 2) (by norm_num) n0 (wle y')
        linarith
      · refine mul_nonneg n0 (neg_nonneg.2 (Real.logb_nonpos (by norm_num) n1.le ?_))
        nlinarith [wle y', qle y']
  nlinarith

lemma dv_le_mutInfo (x : X) : dv (W x) (out P W) ≤ mutInfo P W := by
  have hc : ContinuousAt (fun t : ℝ => dv (W x) fun y => (1 - t) * out P W y + t * W x y) 0 := by
    unfold dv
    refine tendsto_finsetSum _ fun y _ => ?_
    by_cases h0 : W x y = 0
    · simp [h0]
    · have h1 := (out_pos_of_row hW hP h0).ne'
      refine ContinuousAt.mul continuousAt_const ?_
      unfold Real.logb
      refine ContinuousAt.div_const (ContinuousAt.log (ContinuousAt.div continuousAt_const
        (by fun_prop) (by simpa using h1)) (by simpa using ⟨h0, h1⟩)) _
  have h1 : Filter.Tendsto (fun t : ℝ => dv (W x) fun y => (1 - t) * out P W y + t * W x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dv (W x) (out P W))) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact dv_mix_le hW hP x ht.1 ht.2

/-- The gaps are nonnegative. -/
theorem gapAt_nonneg (x : X) : 0 ≤ gapAt W P x := sub_nonneg.2 (dv_le_mutInfo hW hP x)

/-- The identity `I_{P'}(X; Y) = C - P'g - D(P'W ‖ q)`. -/
theorem mutInfo_eq {P' : X → ℝ} (hP' : IsLaw P') :
    mutInfo P' W = mutInfo P W - ∑ x, P' x * gapAt W P x - dv (out P' W) (out P W) := by
  rw [mutInfo_golden hP' hW (q := out P W) fun x y _ h => (out_pos_of_row hW hP h).ne']
  unfold gapAt
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP'.sum_one]; ring

/-- The capacity-achieving input is supported on rows with zero gap. -/
theorem gapAt_eq_zero {x : X} (h : P x ≠ 0) : gapAt W P x = 0 := by
  have h1 := mutInfo_eq hW hP hP.1
  rw [dv_self] at h1
  have h2 : ∑ x, P x * gapAt W P x = 0 := by linarith
  have h3 := (sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (hP.1.nonneg x) (gapAt_nonneg hW hP x)).1 h2 x (mem_univ x)
  exact (mul_eq_zero.1 h3).resolve_left h

lemma out_pos_of_out {P' : X → ℝ} {y : Y} (h : 0 < out P' W y) :
    0 < out P W y := by
  obtain ⟨x, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact out_pos_of_row hW hP (right_ne_zero_of_mul h1)

/-- The capacity-achieving output law is unique. -/
theorem out_unique {P' : X → ℝ} (hP' : CapacityAchieving W P') : out P' W = out P W := by
  have h1 := mutInfo_eq hW hP hP'.1
  have h2 : 0 ≤ ∑ x, P' x * gapAt W P x :=
    sum_nonneg fun x _ => mul_nonneg (hP'.1.nonneg x) (gapAt_nonneg hW hP x)
  have h3 := dv_nonneg (out_isLaw hP'.1 hW) (out_isLaw hP.1 hW)
    fun y hy => out_pos_of_out hW hP hy
  have h4 := hP'.2 P hP.1
  exact eq_of_dv_eq_zero (out_isLaw hP'.1 hW) (out_isLaw hP.1 hW)
    (fun y hy => out_pos_of_out hW hP hy) (by linarith)

end optimal

end RelayInitialSlope
