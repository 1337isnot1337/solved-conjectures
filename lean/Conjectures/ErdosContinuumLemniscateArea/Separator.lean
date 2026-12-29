import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# A polynomial that separates zero from most of the disc

We construct a polynomial that is close to `1` at zero and small at all points of the unit disc
whose distance from the positive real axis is at least `ε`. The degree and the logarithm of the
maximum are at most `exp (C / ε)`. The construction moves the pole of `-(ε/4) / (w - ε/4)` along
the positive axis in small steps. At each step the function is replaced by a Taylor polynomial in
the reciprocal of the distance to the new pole.
-/

open Set Metric Filter Topology Polynomial

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- **Truncation of a power series.** -/
theorem exists_truncation {g : ℂ → ℂ} {ρ R A : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hA : ∀ w, ‖w‖ = ρ → ‖g w‖ ≤ A) (K : ℕ) :
    ∃ P : ℂ[X], P.natDegree ≤ K ∧ (∀ w, ‖w‖ ≤ 2 * ρ → ‖P.eval w‖ ≤ A * 2 ^ (K + 1)) ∧
      (∀ w, ‖w‖ ≤ ρ / 2 → ‖P.eval w‖ ≤ 2 * A) ∧
      ∀ q, 0 ≤ q → q ≤ 1 / 2 → ∀ w, ‖w‖ ≤ q * ρ → ‖P.eval w - g w‖ ≤ 2 * A * q ^ (K + 1) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (ρ : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]))
  set u : ℕ → ℂ := fun l => (l.factorial : ℂ)⁻¹ * iteratedDeriv l g 0 with hu
  have hcl : closure (ball (0 : ℂ) ρ) ⊆ ball 0 R := by
    rw [closure_ball _ hρ.ne']; exact closedBall_subset_ball hρR
  have hub : ∀ l, ‖u l‖ ≤ A / ρ ^ l := fun l => by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ
      (hg.mono hcl).diffContOnCl fun w hw => hA w (mem_sphere_zero_iff_norm.1 hw)
    have h2 : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
    rw [hu]; simp only
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ h2]
    exact h1.trans (le_of_eq (by ring))
  have hterm : ∀ q : ℝ, ∀ w : ℂ, ‖w‖ ≤ q * ρ → ∀ l, ‖u l * w ^ l‖ ≤ A * q ^ l := by
    intro q w hw l
    rw [norm_mul, norm_pow]
    calc ‖u l‖ * ‖w‖ ^ l ≤ A / ρ ^ l * (q * ρ) ^ l := by gcongr; exact hub l
      _ = A * q ^ l := by rw [mul_pow]; field_simp
  set P : ℂ[X] := ∑ l ∈ Finset.range (K + 1), C (u l) * X ^ l with hP
  have hPe : ∀ w, P.eval w = ∑ l ∈ Finset.range (K + 1), u l * w ^ l := fun w => by
    rw [hP, eval_finsetSum]; simp
  refine ⟨P, ?_, fun w hw => ?_, fun w hw => ?_, fun q hq hq1 w hw => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  · rw [hPe]
    calc _ ≤ ∑ l ∈ Finset.range (K + 1), A * 2 ^ l :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm 2 w hw l)
      _ = A * (2 ^ (K + 1) - 1) := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]; norm_num
      _ ≤ _ := by gcongr; linarith
  · rw [hPe]
    calc _ ≤ ∑ l ∈ Finset.range (K + 1), A * (1 / 2) ^ l :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm (1 / 2) w (by linarith) l)
      _ = A * ∑ l ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ l := by rw [Finset.mul_sum]
      _ ≤ A * 2 := by
          gcongr
          exact (Summable.sum_le_tsum _ (fun _ _ => by positivity) summable_geometric_two).trans
            tsum_geometric_two.le
      _ = _ := mul_comm _ _
  · have hwR : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; nlinarith
    have h1 := Complex.hasSum_taylorSeries_on_ball hg hwR
    have h2 : HasSum (fun l => u l * w ^ l) (g w) := by
      refine h1.congr_fun fun l => ?_
      rw [hu]; simp [smul_eq_mul]; ring
    have h3 := (hasSum_nat_add_iff' (K + 1)).2 h2
    rw [← hPe] at h3
    have h4 : HasSum (fun l => A * q ^ (K + 1) * q ^ l) (A * q ^ (K + 1) * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq (by linarith)).mul_left _
    have h5 := h3.norm_le_of_bounded h4 fun l => by
      refine (hterm q w hw _).trans (le_of_eq ?_)
      ring
    rw [norm_sub_rev]
    refine h5.trans ?_
    have h6 : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    calc A * q ^ (K + 1) * (1 - q)⁻¹ ≤ A * q ^ (K + 1) * 2 := by gcongr
      _ = _ := by ring

/-- **Moving the pole.** After `j` steps the function is a polynomial in the reciprocal of the
distance to the pole `a + j h`. -/
theorem exists_moved {a h : ℝ} (hh : 0 < h) (j : ℕ) :
    ∃ P : ℂ[X], (∀ x, ‖x‖ ≤ 1 → ‖P.eval x‖ ≤ 2 ^ (6 * 2 ^ j)) ∧
      ∀ w : ℂ, (∀ i ≤ j, 64 * h ≤ ‖w - ((a + i * h : ℝ) : ℂ)‖) →
        ‖P.eval (h / (w - ((a + j * h : ℝ) : ℂ))) + 64 * h / (w - a)‖ ≤ (1 - (1 / 2) ^ j) / 100 := by
  induction j with
  | zero =>
    refine ⟨-C 64 * X, fun x hx => ?_, fun w _ => ?_⟩
    · simp only [eval_mul, eval_neg, eval_C, eval_X, norm_mul, norm_neg, Complex.norm_ofNat]
      norm_num; linarith
    · simp [mul_div_assoc]
  | succ j ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    set m := 2 ^ j with hm
    have hmj : j + 1 ≤ m := Nat.lt_two_pow_self
    set A : ℝ := 2 ^ (6 * m) with hA
    have hne : ∀ x : ℂ, ‖x‖ < 1 → 1 + x ≠ 0 := fun x hx h0 => by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hx
      exact lt_irrefl _ hx
    obtain ⟨Q, -, hQ1, -, hQ2⟩ := exists_truncation (g := fun x => P.eval (x / (1 + x)))
      (ρ := 1 / 2) (R := 1) (A := A) (by norm_num) (by norm_num)
      (P.differentiable.comp_differentiableOn (differentiableOn_id.div (by fun_prop)
        fun x hx => hne x (mem_ball_zero_iff.1 hx)))
      (fun x hx => hP1 _ (by
        have h1 := norm_sub_norm_le (1 : ℂ) (-x)
        rw [norm_one, norm_neg, hx, sub_neg_eq_add] at h1
        rw [norm_div, hx]
        exact div_le_one_of_le₀ (by linarith) (norm_nonneg _))) (4 * m)
    refine ⟨Q, fun x hx => (hQ1 x (by linarith)).trans ?_, fun w hw => ?_⟩
    · rw [hA, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by rw [pow_succ]; omega)
    · have h1 := hP2 w fun i hi => hw i (by omega)
      set b : ℂ := ((a + j * h : ℝ) : ℂ) with hb
      have hb' : ((a + ((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) = b + h := by rw [hb]; push_cast; ring
      have h2 := hw (j + 1) le_rfl
      have h3 := hw j (Nat.le_succ j)
      rw [hb'] at h2 ⊢
      have hw1 : w - (b + h) ≠ 0 := norm_pos_iff.1 (by linarith)
      have hw2 : w - b ≠ 0 := norm_pos_iff.1 (by linarith)
      have hx : ‖(h : ℂ) / (w - (b + h))‖ ≤ 1 / 64 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le,
          div_le_iff₀ (norm_pos_iff.2 hw1)]
        linarith
      have h4 := hQ2 (1 / 32) (by norm_num) (by norm_num) _ (hx.trans (by norm_num))
      have h5 : (h : ℂ) / (w - (b + h)) / (1 + h / (w - (b + h))) = h / (w - b) := by
        have : 1 + (h : ℂ) / (w - (b + h)) = (w - b) / (w - (b + h)) := by field_simp; ring
        rw [this]; field_simp
      rw [h5] at h4
      have h6 : 2 * A * (1 / 32) ^ (4 * m + 1) ≤ (1 / 2) ^ (j + 1) / 100 := by
        have e1 : 2 * A * (1 / 32 : ℝ) ^ (4 * m + 1) = (1 / 2) ^ (14 * m + 4) := by
          rw [hA, show (1 / 32 : ℝ) = (1 / 2) ^ 5 by norm_num, ← pow_mul,
            show 5 * (4 * m + 1) = 6 * m + 1 + (14 * m + 4) by ring, pow_add _ (6 * m + 1),
            pow_succ _ (6 * m), one_div, inv_pow 2 (6 * m)]
          field_simp
        have e2 : (1 / 2 : ℝ) ^ (14 * m + 4) ≤ (1 / 2) ^ (j + 1 + 7) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [e1]
        refine e2.trans ?_
        rw [pow_add]
        have : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
        linarith
      calc _ = ‖(Q.eval (h / (w - (b + h))) - P.eval (h / (w - b))) +
            (P.eval (h / (w - b)) + 64 * h / (w - a))‖ := by congr 1; ring
        _ ≤ (1 / 2) ^ (j + 1) / 100 + (1 - (1 / 2) ^ j) / 100 :=
            (norm_add_le _ _).trans (add_le_add (h4.trans h6) h1)
        _ = _ := by rw [pow_succ]; ring

/-- **The separating polynomial.** -/
theorem exists_separator {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ} (hs : 2048 / ε ≤ s) :
    ∃ H : ℂ[X], H.natDegree ≤ 6 * 2 ^ s ∧ (∀ w, ‖w‖ ≤ 1 → ‖H.eval w‖ ≤ 2 * 2 ^ (6 * 2 ^ s)) ∧
      ‖H.eval 0 - 1‖ ≤ 1 / 50 ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ b : ℝ, 0 ≤ b → ε ≤ ‖w - b‖) → ‖H.eval w‖ ≤ 1 / 4 + 1 / 50 := by
  set h := ε / 256 with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨P, hP1, hP2⟩ := exists_moved (a := ε / 4) hh0 s
  set b : ℝ := ε / 4 + s * h with hb
  have hb8 : 8 ≤ b := by
    rw [div_le_iff₀ hε] at hs
    rw [hb, hh]; linarith
  have hdist : ∀ w : ℂ, ‖w‖ ≤ 4 → 4 ≤ ‖w - b‖ := fun w hw => by
    have h1 := norm_sub_norm_le (b : ℂ) w
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev] at h1
    linarith
  obtain ⟨H, hH1, -, hH2, hH3⟩ := exists_truncation (g := fun w => P.eval (h / (w - b)))
    (ρ := 4) (R := 8) (A := 2 ^ (6 * 2 ^ s)) (by norm_num) (by norm_num)
    (P.differentiable.comp_differentiableOn (DifferentiableOn.div (by fun_prop) (by fun_prop)
      fun w hw h0 => by
        rw [sub_eq_zero.1 h0, mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hw
        linarith))
    (fun w hw => hP1 _ (by
      have h1 := hdist w hw.le
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      exact div_le_one_of_le₀ (by rw [hh]; linarith) (norm_nonneg _))) (6 * 2 ^ s)
  have hkey : ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ i ≤ s, 64 * h ≤ ‖w - ((ε / 4 + i * h : ℝ) : ℂ)‖) →
      ‖H.eval w + 64 * h / (w - (ε / 4 : ℝ))‖ ≤ 1 / 50 := by
    intro w hw hwi
    have h1 := hP2 w hwi
    have h2 := hH3 (1 / 4) (by norm_num) (by norm_num) w (by linarith)
    have h3 : 2 * 2 ^ (6 * 2 ^ s) * (1 / 4 : ℝ) ^ (6 * 2 ^ s + 1) ≤ 1 / 100 := by
      have e1 : 2 * 2 ^ (6 * 2 ^ s) * (1 / 4 : ℝ) ^ (6 * 2 ^ s + 1) = (1 / 2) ^ (6 * 2 ^ s + 1) := by
        rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, ← mul_assoc,
          mul_comm 2, ← pow_succ, ← mul_pow]
        norm_num
      have e2 : (1 / 2 : ℝ) ^ (6 * 2 ^ s + 1) ≤ (1 / 2) ^ 7 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
          have := Nat.one_le_two_pow (n := s); omega)
      rw [e1]; exact e2.trans (by norm_num)
    have h4 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
    calc _ = ‖(H.eval w - P.eval (h / (w - b))) +
          (P.eval (h / (w - b)) + 64 * h / (w - (ε / 4 : ℝ)))‖ := by congr 1; ring
      _ ≤ 1 / 100 + (1 - (1 / 2) ^ s) / 100 :=
          (norm_add_le _ _).trans (add_le_add (h2.trans h3) h1)
      _ ≤ _ := by linarith
  have h64 : 64 * h = ε / 4 := by rw [hh]; ring
  refine ⟨H, hH1, fun w hw => hH2 w (by linarith), ?_, fun w hw hwb => ?_⟩
  · have h1 := hkey 0 (by simp) fun i _ => by
      rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), h64]
      have : 0 ≤ (i : ℝ) * h := by positivity
      linarith
    have h2 : 64 * (h : ℂ) / (0 - ((ε / 4 : ℝ) : ℂ)) = -1 := by
      have : 64 * (h : ℂ) = ((ε / 4 : ℝ) : ℂ) := by rw [← h64]; push_cast; ring
      have h0 : ((ε / 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ε / 4 ≠ 0)
      rw [this, zero_sub, div_neg, div_self h0]
    rwa [h2, ← sub_eq_add_neg] at h1
  · have h1 := hkey w hw fun i _ => by
      rw [h64]; exact (by linarith : ε / 4 ≤ ε).trans (hwb _ (by positivity))
    have h2 : ‖64 * (h : ℂ) / (w - (ε / 4 : ℝ))‖ ≤ 1 / 4 := by
      have h3 := hwb (ε / 4) (by positivity)
      rw [show 64 * (h : ℂ) = ((ε / 4 : ℝ) : ℂ) by rw [← h64]; push_cast; ring, norm_div,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      linarith
    calc ‖H.eval w‖ = ‖(H.eval w + 64 * h / (w - (ε / 4 : ℝ))) - 64 * h / (w - (ε / 4 : ℝ))‖ := by
          rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

end

end ErdosContinuumLemniscateArea
