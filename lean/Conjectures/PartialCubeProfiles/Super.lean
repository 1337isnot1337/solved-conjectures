import Conjectures.PartialCubeProfiles.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A bounded superharmonic function and the occupation of large balls

In dimension at least three the function `(1 + |x|²/r²)^(-1/4)` is superharmonic for the walk once `r` is
large, with an explicit decrease. Exponential bounds for the occupation of every ball follow. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The squared Euclidean norm of a site. -/
def sq (x : Site d) : ℝ := ∑ i, (x i : ℝ) ^ 2

lemma sq_nonneg' (x : Site d) : 0 ≤ sq x := Finset.sum_nonneg fun i _ => by positivity

@[simp] lemma sq_zero : sq (0 : Site d) = 0 := by simp [sq]

/-- The sign of a step. -/
def sgn (e : Dir d) : ℝ := if e.2 then 1 else -1

lemma sgn_sq (e : Dir d) : sgn e ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num

lemma sq_add_vec (x : Site d) (e : Dir d) : sq (x + vec e) = sq x + 2 * sgn e * x e.1 + 1 := by
  have h : ∀ i, ((x + vec e) i : ℝ) ^ 2 =
      (x i : ℝ) ^ 2 + (if i = e.1 then 2 * sgn e * x e.1 + 1 else 0) := by
    intro i
    by_cases hi : i = e.1
    · subst hi
      simp only [vec, sgn, Pi.add_apply, Pi.single_eq_same, ite_true]
      split_ifs <;> push_cast <;> ring
    · simp [vec, hi]
  simp only [sq, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

lemma avg_sgn (c : Fin d → ℝ) : avg (fun e => sgn e * c e.1) = 0 := by
  simp [avg, sgn, Fintype.sum_prod_type]

lemma avg_fst [NeZero d] (c : Fin d → ℝ) : avg (fun e => c e.1) = (∑ i, c i) / d := by
  have := d_pos (d := d)
  simp only [avg, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp; ring

/-- Third order upper bound for the power `-1/4` near one. -/
lemma rpow_quarter_le {s : ℝ} (hs : |s| ≤ 1 / 2) :
    (1 + s) ^ (-(1 / 4) : ℝ) ≤ 1 - s / 4 + 5 / 32 * s ^ 2 + 2 * |s| ^ 3 := by
  have h1 := (abs_le.1 hs).1
  have h2 := (abs_le.1 hs).2
  have hp : 0 < 1 + s := by linarith
  have ha := abs_nonneg s
  have hlog : s - s ^ 2 / 2 - 2 * |s| ^ 3 ≤ Real.log (1 + s) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
    have h3 : |s| ^ (2 + 1) / (1 - |s|) ≤ 2 * |s| ^ 3 := by
      rw [div_le_iff₀ (by linarith), show 2 + 1 = 3 from rfl]
      nlinarith [mul_nonneg (pow_nonneg ha 3) (by linarith : 0 ≤ 1 - 2 * |s|)]
    have := (abs_le.1 (h.trans h3)).1
    norm_num at this; linarith
  set q := s ^ 2 / 2 + 2 * |s| ^ 3 with hq
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 3 / 2 * |s| ^ 2 := by rw [hq, hs2]; nlinarith [pow_nonneg ha 2]
  have hy : Real.log (1 + s) * (-(1 / 4)) ≤ -(1 / 4) * (s - q) := by rw [hq]; linarith
  set y := -(1 / 4) * (s - q) with hydef
  have hyabs : |y| ≤ 1 / 2 * |s| := by
    rw [hydef, abs_mul]
    have : |s - q| ≤ |s| + q := (abs_sub s q).trans (by rw [abs_of_nonneg hq0])
    rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    nlinarith
  have he : Real.exp y ≤ 1 + y + y ^ 2 / 2 + |y| ^ 3 := by
    have h := Real.exp_bound (x := y) (by linarith) (n := 3) (by norm_num)
    have := (abs_le.1 h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith [pow_nonneg (abs_nonneg y) 3]
  rw [Real.rpow_def_of_pos hp]
  refine (Real.exp_le_exp.2 hy).trans (he.trans ?_)
  have h5 : |y| ^ 3 ≤ 1 / 8 * |s| ^ 3 := by
    calc |y| ^ 3 ≤ (1 / 2 * |s|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hyabs 3
      _ = _ := by ring
  have h6 : y ^ 2 ≤ 1 / 16 * (s ^ 2 + 5 * |s| ^ 3) := by
    have e : y ^ 2 = 1 / 16 * (s ^ 2 - 2 * s * q + q ^ 2) := by rw [hydef]; ring
    have e1 : -2 * s * q ≤ 3 * |s| ^ 3 := by
      have := neg_abs_le s
      nlinarith [mul_le_mul_of_nonneg_left hq1 ha, mul_nonneg hq0 (by linarith : 0 ≤ |s| + s)]
    have e2 : q ^ 2 ≤ 2 * |s| ^ 3 := by
      have : q ^ 2 ≤ (3 / 2 * |s| ^ 2) ^ 2 := pow_le_pow_left₀ hq0 hq1 2
      nlinarith [pow_nonneg ha 3]
    rw [e]; linarith
  have : 1 + y = 1 - s / 4 + (s ^ 2 / 2 + 2 * |s| ^ 3) / 4 := by rw [hydef, hq]; ring
  nlinarith [pow_nonneg ha 3]

/-- The bounded superharmonic function at scale `r`. -/
noncomputable def G (r : ℝ) (x : Site d) : ℝ := (1 + sq x / r ^ 2) ^ (-(1 / 4) : ℝ)

/-- Its decrease, up to the factor `r²`. -/
noncomputable def U (r : ℝ) (x : Site d) : ℝ := (1 + sq x / r ^ 2) ^ (-(5 / 4) : ℝ)

lemma one_le_base (r : ℝ) (x : Site d) : 1 ≤ 1 + sq x / r ^ 2 := by
  have := sq_nonneg' x; have : 0 ≤ sq x / r ^ 2 := by positivity
  linarith

lemma G_nonneg (r : ℝ) (x : Site d) : 0 ≤ G r x :=
  Real.rpow_nonneg (zero_le_one.trans (one_le_base r x)) _
lemma G_le_one (r : ℝ) (x : Site d) : G r x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_base r x) (by norm_num)
lemma U_pos (r : ℝ) (x : Site d) : 0 < U r x :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_base r x)) _

lemma U_anti {r a : ℝ} {x : Site d} (h : 1 + sq x / r ^ 2 ≤ a) : a ^ (-(5 / 4) : ℝ) ≤ U r x :=
  Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_base r x)) h (by norm_num)

lemma avg_sq_vec [NeZero d] (x : Site d) : avg (fun e => (2 * sgn e * x e.1 + 1 : ℝ) ^ 2) =
    1 + 4 * sq x / d := by
  have e : (fun e : Dir d => (2 * sgn e * x e.1 + 1 : ℝ) ^ 2) =
      fun e => (4 * (x e.1 : ℝ) ^ 2 + 1) + sgn e * (4 * x e.1) := by
    funext e; linear_combination 4 * (x e.1 : ℝ) ^ 2 * sgn_sq e
  rw [e, avg_add, avg_sgn (fun i => 4 * (x i : ℝ)), avg_fst (fun i => 4 * (x i : ℝ) ^ 2 + 1)]
  have := d_pos (d := d)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, sq]; field_simp; ring

lemma avg_lin_vec [NeZero d] (x : Site d) : avg (fun e => (2 * sgn e * x e.1 + 1 : ℝ)) = 1 := by
  have e : (fun e : Dir d => (2 * sgn e * x e.1 + 1 : ℝ)) =
      fun e => 1 + sgn e * (2 * x e.1) := by funext e; ring
  rw [e, avg_add, avg_sgn (fun i => 2 * (x i : ℝ))]; simp

/-- The explicit decrease of `G` under one step. -/
theorem G_step [NeZero d] (hd : 3 ≤ d) {r : ℝ} (hr : 20000 ≤ r) (x : Site d) :
    avg (fun e => G r (x + vec e)) ≤ G r x - U r x / (48 * r ^ 2) := by
  have hr0 : 0 < r := by linarith
  set u := r ^ 2 + sq x with hu
  have hsx := sq_nonneg' x
  have hu0 : 0 < u := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set q := √u with hq
  have hq2 : q ^ 2 = u := Real.sq_sqrt hu0.le
  have hqr : r ≤ q := Real.le_sqrt_of_sq_le (by rw [hu]; linarith)
  have hq0 : 0 < q := by linarith
  let s : Dir d → ℝ := fun e => (2 * sgn e * x e.1 + 1) / u
  have hx : ∀ i, |(x i : ℝ)| ≤ q := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs, hu]
    have : (x i : ℝ) ^ 2 ≤ sq x :=
      Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
    nlinarith
  have hs : ∀ e, |s e| ≤ 3 / q := fun e => by
    have h1 : |2 * sgn e * x e.1 + 1| ≤ 3 * q := by
      have h2 : |sgn e| = 1 := by unfold sgn; split_ifs <;> simp
      calc _ ≤ |2 * sgn e * x e.1| + |1| := abs_add_le _ _
        _ = 2 * |(x e.1 : ℝ)| + 1 := by rw [abs_mul, abs_mul, h2]; norm_num
        _ ≤ 3 * q := by linarith [hx e.1]
    rw [abs_div, abs_of_pos hu0, div_le_div_iff₀ hu0 hq0, ← hq2]
    nlinarith
  have hbase : 1 + sq x / r ^ 2 = u / r ^ 2 := by rw [hu]; field_simp
  have hfac : ∀ e, G r (x + vec e) = G r x * (1 + s e) ^ (-(1 / 4) : ℝ) := fun e => by
    have h1 : |s e| ≤ 1 / 2 := (hs e).trans (by rw [div_le_iff₀ hq0]; linarith)
    have h2 := (abs_le.1 h1).1
    have hs' : 1 + sq (x + vec e) / r ^ 2 = (1 + sq x / r ^ 2) * (1 + s e) := by
      rw [hbase, sq_add_vec]; simp only [s, hu]
      have : r ^ 2 + sq x ≠ 0 := by rw [← hu]; exact hu0.ne'
      field_simp; ring
    unfold G
    rw [hs', Real.mul_rpow (by rw [hbase]; positivity) (by linarith)]
  have hU : U r x = G r x * (r ^ 2 / u) := by
    unfold U G
    rw [hbase, show (-(5 / 4) : ℝ) = -(1 / 4) + (-1) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_neg_one, inv_div]
  have hav : avg (fun e => (1 + s e) ^ (-(1 / 4) : ℝ)) ≤ 1 - 1 / (48 * u) := by
    have h1 : ∀ e, (1 + s e) ^ (-(1 / 4) : ℝ) ≤
        (1 + 54 / q ^ 3) + (-(1 / (4 * u)) * (2 * sgn e * x e.1 + 1) +
          5 / (32 * u ^ 2) * (2 * sgn e * x e.1 + 1 : ℝ) ^ 2) := fun e => by
      refine (rpow_quarter_le ((hs e).trans (by rw [div_le_iff₀ hq0]; linarith))).trans ?_
      have h2 : |s e| ^ 3 ≤ 27 / q ^ 3 := by
        refine (pow_le_pow_left₀ (abs_nonneg _) (hs e) 3).trans (le_of_eq ?_)
        rw [div_pow]; norm_num
      have e1 : s e / 4 = 1 / (4 * u) * (2 * sgn e * x e.1 + 1) := by simp only [s]; field_simp
      have e2 : 5 / 32 * s e ^ 2 = 5 / (32 * u ^ 2) * (2 * sgn e * x e.1 + 1 : ℝ) ^ 2 := by
        simp only [s]; field_simp
      have e3 : 54 / q ^ 3 = 2 * (27 / q ^ 3) := by ring
      rw [e1, e2, e3]; linarith
    refine (avg_mono h1).trans ?_
    rw [avg_add (fun _ => 1 + 54 / q ^ 3), avg_const, avg_add, avg_mul_left, avg_mul_left, avg_sq_vec,
      avg_lin_vec]
    have h3 : 1 + 4 * sq x / d ≤ 1 + 4 / 3 * u := by
      have : 4 * sq x / d ≤ 4 * sq x / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd3
      have : sq x ≤ u := by rw [hu]; nlinarith
      linarith
    have h4 : 5 / (32 * u ^ 2) * (1 + 4 * sq x / d) ≤ 5 / (32 * u ^ 2) * (1 + 4 / 3 * u) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 54 / q ^ 3 + 5 / (32 * u ^ 2) ≤ 1 / (48 * u) := by
      rw [← hq2]
      have : 54 / q ^ 3 + 5 / (32 * (q ^ 2) ^ 2) ≤ 55 / q ^ 3 := by
        have : 5 / (32 * (q ^ 2) ^ 2) ≤ 1 / q ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hq0 3]
        have e : 55 / q ^ 3 = 54 / q ^ 3 + 1 / q ^ 3 := by ring
        linarith
      refine this.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hq0 2]
    have h6 : 5 / (32 * u ^ 2) * (1 + 4 / 3 * u) = 5 / (32 * u ^ 2) + 5 / (24 * u) := by
      field_simp; ring
    have h7 : 1 / (4 * u) = 5 / (24 * u) + 2 * (1 / (48 * u)) := by field_simp; ring
    rw [h6] at h4
    linarith
  calc avg (fun e => G r (x + vec e)) = G r x * avg (fun e => (1 + s e) ^ (-(1 / 4) : ℝ)) := by
        rw [← avg_mul_left]; simp only [hfac]
    _ ≤ G r x * (1 - 1 / (48 * u)) := mul_le_mul_of_nonneg_left hav (G_nonneg r x)
    _ = _ := by rw [hU]; field_simp

/-- One more step of the walk. -/
lemma integral_pos_succ [NeZero d] (F : Site d → ℝ) (n : ℕ) :
    ∫ ω, F (pos ω (n + 1)) ∂(W d) = ∫ ω, avg (fun e => F (pos ω n + vec e)) ∂(W d) := by
  have h : Dep (d := d) (n + 1) fun ω => F (pos ω (n + 1)) := (dep_pos le_rfl).comp F
  rw [integral_splice h.integrable n]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [pos_splice_add]
  rw [← integral_first]
  simp [pos]

/-- The expected decrease of `G` over `ℓ` steps, up to the factor `48 r²`. -/
noncomputable def V [NeZero d] (r : ℝ) (ℓ : ℕ) (x : Site d) : ℝ :=
  ∑ i ∈ Finset.range ℓ, ∫ ω, U r (x + pos ω i) ∂(W d)

lemma V_nonneg [NeZero d] (r : ℝ) (ℓ : ℕ) (x : Site d) : 0 ≤ V r ℓ x :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => (U_pos _ _).le

lemma V_one [NeZero d] (r : ℝ) (x : Site d) : V r 1 x = U r x := by simp [V]

lemma G_steps [NeZero d] (hd : 3 ≤ d) {r : ℝ} (hr : 20000 ≤ r) (x : Site d) (ℓ : ℕ) :
    ∫ ω, G r (x + pos ω ℓ) ∂(W d) ≤ G r x - V r ℓ x / (48 * r ^ 2) := by
  induction ℓ with
  | zero => simp [V]
  | succ ℓ ih =>
    rw [integral_pos_succ (fun y => G r (x + y)) ℓ]
    have hi : ∀ F : Site d → ℝ, Integrable (fun ω => F (pos ω ℓ)) (W d) := fun F =>
      ((dep_pos le_rfl).comp F).integrable
    calc _ ≤ ∫ ω, (G r (x + pos ω ℓ) - U r (x + pos ω ℓ) / (48 * r ^ 2)) ∂(W d) := by
          refine integral_mono (hi fun y => avg fun e => G r (x + (y + vec e)))
            (hi fun y => G r (x + y) - U r (x + y) / (48 * r ^ 2)) fun ω => ?_
          simpa only [add_assoc] using G_step hd hr (x + pos ω ℓ)
      _ = (∫ ω, G r (x + pos ω ℓ) ∂(W d)) - (∫ ω, U r (x + pos ω ℓ) ∂(W d)) / (48 * r ^ 2) := by
          rw [integral_sub (hi fun y => G r (x + y)) (hi fun y => U r (x + y) / (48 * r ^ 2)),
            integral_div]
      _ ≤ _ := by rw [V, Finset.sum_range_succ, ← V, add_div]; linarith

/-- Exponential bound for the occupation, sampled at multiples of `ℓ` and uniform in the time. -/
theorem occ_block [NeZero d] (hd : 3 ≤ d) {r : ℝ} (hr : 20000 ≤ r) (x : Site d) (ℓ : ℕ) (t : ℝ) :
    Pr {ω | ∃ M : ℕ, 96 * r ^ 2 * t ≤ ∑ k ∈ Finset.range M, V r ℓ (x + pos ω (k * ℓ))} ≤
      2 * Real.exp (-t) := by
  have hr0 : 0 < r := by linarith
  set θ := 1 / (96 * r ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  let Z : ℕ → Steps d → ℝ := fun k ω => (1 + G r (x + pos ω (k * ℓ))) *
    Real.exp (θ * ∑ j ∈ Finset.range k, V r ℓ (x + pos ω (j * ℓ)) - t)
  have hv := ville (d := d) (t := fun k => k * ℓ) (ℓ := fun _ => ℓ) (by simp)
    (fun k => by ring) (Z := Z) (c := 2 * Real.exp (-t)) ?_ ?_ ?_ ?_
  · refine (Pr_mono ?_).trans hv
    rintro ω ⟨M, hM⟩
    refine ⟨M, ?_⟩
    have h1 : 0 ≤ θ * ∑ k ∈ Finset.range M, V r ℓ (x + pos ω (k * ℓ)) - t := by
      have h2 := mul_le_mul_of_nonneg_left hM hθ0.le
      have h3 : θ * (96 * r ^ 2 * t) = t := by rw [hθ]; field_simp
      linarith
    have := Real.one_le_exp h1
    have := G_nonneg r (x + pos ω (M * ℓ))
    simp only [Z]; nlinarith
  · intro k
    refine ((dep_pos le_rfl).comp fun y => 1 + G r (x + y)).comp2
      ((Dep.sum (f := fun j ω => V r ℓ (x + pos ω (j * ℓ))) fun j hj => ?_).comp
        fun a => Real.exp (θ * a - t)) (· * ·)
    exact (dep_pos (Nat.mul_le_mul_right ℓ (Finset.mem_range.1 hj).le)).comp fun y => V r ℓ (x + y)
  · intro k ω
    have := G_nonneg r (x + pos ω (k * ℓ))
    positivity
  · intro k ω
    set y := x + pos ω (k * ℓ) with hy
    have e : ∀ ω', Z (k + 1) (splice (k * ℓ) ω ω') = (1 + G r (y + pos ω' ℓ)) *
        (Real.exp (θ * V r ℓ y) *
          Real.exp (θ * ∑ j ∈ Finset.range k, V r ℓ (x + pos ω (j * ℓ)) - t)) := by
      intro ω'
      simp only [Z]
      rw [show (k + 1) * ℓ = k * ℓ + ℓ by ring, pos_splice_add, Finset.sum_range_succ,
        pos_splice_le le_rfl, ← Real.exp_add, hy, add_assoc]
      congr 2
      rw [Finset.sum_congr rfl fun j hj => by
        rw [pos_splice_le (Nat.mul_le_mul_right ℓ (Finset.mem_range.1 hj).le)]]
      ring
    simp only [e]
    rw [integral_mul_const, integral_add (integrable_const _)
      (((dep_pos le_rfl).comp fun z => G r (y + z)).integrable), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 := G_steps hd hr y ℓ
    have h2 := G_nonneg r y
    have h3 := G_le_one r y
    have h4 := V_nonneg r ℓ y
    have h5 : V r ℓ y / (48 * r ^ 2) = 2 * (θ * V r ℓ y) := by rw [hθ]; field_simp; ring
    rw [h5] at h1
    have h6 := Real.add_one_le_exp (-(θ * V r ℓ y))
    have h7 : 0 ≤ θ * V r ℓ y := by positivity
    have h8 : Real.exp (θ * V r ℓ y) * Real.exp (-(θ * V r ℓ y)) = 1 := by
      rw [← Real.exp_add]; simp
    have h9 := Real.exp_pos (θ * V r ℓ y)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    calc _ ≤ (1 + G r y) * (1 - θ * V r ℓ y) * Real.exp (θ * V r ℓ y) :=
          mul_le_mul_of_nonneg_right (by nlinarith) h9.le
      _ ≤ (1 + G r y) * Real.exp (-(θ * V r ℓ y)) * Real.exp (θ * V r ℓ y) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h9.le
      _ = 1 + G r y := by rw [mul_assoc, mul_comm (Real.exp (-_)), h8, mul_one]
  · intro ω
    have := G_le_one r (x + pos ω (0 * ℓ))
    have := Real.exp_pos (-t)
    simp only [Z, Finset.range_zero, Finset.sum_empty, mul_zero, zero_sub]
    nlinarith

/-- Exponential bound for the weighted occupation at all times. -/
theorem occ [NeZero d] (hd : 3 ≤ d) {r : ℝ} (hr : 20000 ≤ r) (x : Site d) (t : ℝ) :
    Pr {ω | ∃ N : ℕ, 96 * r ^ 2 * t ≤ ∑ k ∈ Finset.range N, U r (x + pos ω k)} ≤
      2 * Real.exp (-t) := by
  simpa [V_one] using occ_block hd hr x 1 t

end PartialCubeProfiles
