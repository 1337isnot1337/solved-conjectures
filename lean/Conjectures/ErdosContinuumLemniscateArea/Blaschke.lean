import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Zeros of a bounded holomorphic function

We divide by finite Blaschke products. This gives a bound for the number of zeros, and a
factorization into linear factors and a function without zeros on a closed disc.
-/

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {f g : ℂ → ℂ} {R ρ R₀ : ℝ}

/-- `|R² - conj x * w| ² - R² |w - x|² = (R² - |x|²) (R² - |w|²)`. -/
lemma blaschke_identity (R : ℝ) (x w : ℂ) : ‖(R : ℂ) ^ 2 - conj x * w‖ ^ 2 =
    R ^ 2 * ‖w - x‖ ^ 2 + (R ^ 2 - ‖x‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [sq]
  ring

lemma blaschke_pos (hR : 0 < R) {x w : ℂ} (hx : ‖x‖ < R) (hw : ‖w‖ ≤ R) :
    0 < ‖(R : ℂ) ^ 2 - conj x * w‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h1 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg x, norm_nonneg w]

/-- Division by a Blaschke product. -/
theorem blaschke_bound (hR : 0 < R) (hR₀ : R < R₀) {p : ℕ} {x : Fin p → ℂ} (hx : ∀ i, ‖x i‖ < R)
    (hg : DifferentiableOn ℂ g (ball 0 R₀)) {B : ℝ}
    (hB : ∀ w, ‖w‖ = R → ‖(∏ i, (w - x i)) * g w‖ ≤ B) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖(∏ i, (w - x i)) * g w‖ ≤ B * ∏ i, (R * ‖w - x i‖ / ‖(R : ℂ) ^ 2 - conj (x i) * w‖) := by
  set k : ℂ → ℂ := fun w => (∏ i, (((R : ℂ) ^ 2 - conj (x i) * w) / R)) * g w with hk
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hsub : closure (ball (0 : ℂ) R) ⊆ ball 0 R₀ := by
    rw [closure_ball _ hR.ne']; exact closedBall_subset_ball hR₀
  have hkd : DiffContOnCl ℂ k (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    refine DifferentiableWithinAt.mul (Differentiable.differentiableAt ?_).differentiableWithinAt
      ((hg w (hsub hw)).mono hsub)
    fun_prop
  have hks : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖k w‖ ≤ B := by
    intro w hw
    rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hw
    refine le_trans (le_of_eq ?_) (hB w hw)
    rw [hk, norm_mul, norm_mul, norm_prod, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := blaschke_identity R (x i) w
    rw [hw, sub_self, mul_zero, add_zero, ← mul_pow] at h1
    have h2 := (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    rw [norm_div, h2, Complex.norm_real, Real.norm_of_nonneg hR.le]
    field_simp
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hkd hks
    (show w ∈ closure (ball (0 : ℂ) R) by rw [closure_ball _ hR.ne']; simpa using hw)
  have h4 : ‖(∏ i, (w - x i)) * g w‖ =
      ‖k w‖ * ∏ i, (R * ‖w - x i‖ / ‖(R : ℂ) ^ 2 - conj (x i) * w‖) := by
    rw [hk, norm_mul, norm_mul, norm_prod, norm_prod, mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have := blaschke_pos hR (hx i) hw
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    generalize ‖(R : ℂ) ^ 2 - conj (x i) * w‖ = D at this ⊢
    field_simp
  rw [h4]
  gcongr

/-- One more linear factor can be split off at a zero. -/
lemma split_zero (hg : DifferentiableOn ℂ g (ball 0 R₀)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) R₀)
    (h0 : g a = 0) : ∃ g' : ℂ → ℂ, DifferentiableOn ℂ g' (ball 0 R₀) ∧
      ∀ w, g w = (w - a) * g' w := by
  refine ⟨dslope g a, (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).2 hg,
    fun w => ?_⟩
  have := sub_smul_dslope g a w
  rw [h0, sub_zero, smul_eq_mul] at this
  exact this.symm

/-- Factorization over a finite set of distinct zeros. -/
lemma factor_finset (hg : DifferentiableOn ℂ g (ball 0 R₀)) (s : Finset ℂ)
    (hs : ∀ a ∈ s, a ∈ ball (0 : ℂ) R₀ ∧ g a = 0) : ∃ g' : ℂ → ℂ,
      DifferentiableOn ℂ g' (ball 0 R₀) ∧ ∀ w, g w = (∏ a ∈ s, (w - a)) * g' w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g₁, h1, h2⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨haR, ha0⟩ := hs a (Finset.mem_insert_self a s)
    have h3 : g₁ a = 0 := by
      rw [h2 a] at ha0
      refine (mul_eq_zero.1 ha0).resolve_left (Finset.prod_ne_zero_iff.2 fun b hb => ?_)
      exact sub_ne_zero.2 fun h => ha (h ▸ hb)
    obtain ⟨g₂, h4, h5⟩ := split_zero h1 haR h3
    exact ⟨g₂, h4, fun w => by rw [h2 w, h5 w, Finset.prod_insert ha]; ring⟩

/-- **The number of zeros.** A holomorphic function that is bounded by `1` on the unit circle and
has the distinct zeros `s` of modulus at most `ρ` is at most `ρ ^ |s|` at zero. -/
theorem norm_zero_le_pow (hR₀ : 1 < R₀) (hg : DifferentiableOn ℂ g (ball 0 R₀)) (hρ1 : ρ < 1)
    (s : Finset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ ρ ∧ g a = 0) (hB : ∀ w, ‖w‖ = 1 → ‖g w‖ ≤ 1) :
    ‖g 0‖ ≤ ρ ^ s.card := by
  obtain ⟨g', h1, h2⟩ := factor_finset hg s fun a ha =>
    ⟨by rw [mem_ball_zero_iff]; linarith [(hs a ha).1], (hs a ha).2⟩
  let e := s.equivFin.symm
  have h3 : ∀ w, g w = (∏ i, (w - (e i : ℂ))) * g' w := fun w => by
    rw [h2 w, Equiv.prod_comp e fun a : s => w - (a : ℂ), Finset.prod_coe_sort s fun a => w - a]
  have h4 := blaschke_bound one_pos hR₀ (x := fun i => (e i : ℂ))
    (fun i => ((hs _ (e i).2).1).trans_lt hρ1) h1 (B := 1)
    (fun w hw => by rw [← h3]; exact hB w hw) (w := 0) (by simp)
  rw [← h3, one_mul] at h4
  refine h4.trans ?_
  calc _ ≤ ∏ _i : Fin s.card, ρ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
        simpa using (hs _ (e i).2).1
    _ = _ := by simp

/-- **Factorization.** A holomorphic function that does not vanish identically is a product of linear
factors and of a function without zeros on a smaller closed disc. -/
theorem exists_factorization (hρ : 0 < ρ) (hρR : ρ < R₀) (hf : DifferentiableOn ℂ f (ball 0 R₀))
    {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ ρ) (hf₀ : f w₀ ≠ 0) :
    ∃ p : ℕ, ∃ ζ : Fin p → ℂ, ∃ g : ℂ → ℂ, (∀ i, ‖ζ i‖ ≤ ρ) ∧ DifferentiableOn ℂ g (ball 0 R₀) ∧
      (∀ w, ‖w‖ ≤ ρ → g w ≠ 0) ∧ ∀ w, f w = (∏ i, (w - ζ i)) * g w := by
  by_contra hcon
  have hall : ∀ p : ℕ, ∃ ζ : Fin p → ℂ, ∃ g : ℂ → ℂ, (∀ i, ‖ζ i‖ ≤ ρ) ∧
      DifferentiableOn ℂ g (ball 0 R₀) ∧ ∀ w, f w = (∏ i, (w - ζ i)) * g w := by
    intro p
    induction p with
    | zero => exact ⟨Fin.elim0, f, fun i => i.elim0, hf, by simp⟩
    | succ p ih =>
      obtain ⟨ζ, g, h1, h2, h3⟩ := ih
      obtain ⟨a, ha, h0⟩ : ∃ a, ‖a‖ ≤ ρ ∧ g a = 0 := by
        by_contra hno
        push Not at hno
        exact hcon ⟨p, ζ, g, h1, h2, hno, h3⟩
      obtain ⟨g', h4, h5⟩ := split_zero h2 (by rw [mem_ball_zero_iff]; linarith) h0
      refine ⟨Fin.cons a ζ, g', fun i => Fin.cases ha h1 i, h4, fun w => ?_⟩
      rw [h3 w, h5 w, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]; ring
  obtain ⟨R, hρR', hRR⟩ := exists_between hρR
  have hR0 : 0 < R := by linarith
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono fun w hw => by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]; exact hRR)
  -- a uniform contraction factor
  set κ := √(1 - ((R ^ 2 - ρ ^ 2) / (2 * R ^ 2)) ^ 2) with hκ
  have hq : 0 < (R ^ 2 - ρ ^ 2) / (2 * R ^ 2) := div_pos (by nlinarith) (by positivity)
  have hq1 : (R ^ 2 - ρ ^ 2) / (2 * R ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hκ1 : κ < 1 := by
    rw [hκ, Real.sqrt_lt' one_pos]; nlinarith [pow_pos hq 2]
  have hfac : ∀ x : ℂ, ‖x‖ ≤ ρ → R * ‖w₀ - x‖ / ‖(R : ℂ) ^ 2 - conj x * w₀‖ ≤ κ := by
    intro x hx
    have hpos := blaschke_pos hR0 (hx.trans_lt hρR') (hw₀.trans hρR'.le)
    refine Real.le_sqrt_of_sq_le ?_
    have hid := blaschke_identity R x w₀
    have hup : ‖(R : ℂ) ^ 2 - conj x * w₀‖ ≤ 2 * R ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le, norm_mul, Complex.norm_conj]
      nlinarith [mul_le_mul hx hw₀ (norm_nonneg _) hρ.le]
    have h1 : (R ^ 2 - ρ ^ 2) ^ 2 ≤ (R ^ 2 - ‖x‖ ^ 2) * (R ^ 2 - ‖w₀‖ ^ 2) := by
      rw [sq]
      have a1 : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have a2 : ‖w₀‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₀ 2
      exact mul_le_mul (by linarith) (by linarith) (by nlinarith) (by nlinarith)
    have h2 : ‖(R : ℂ) ^ 2 - conj x * w₀‖ ^ 2 ≤ (2 * R ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hup 2
    rw [div_pow, div_le_iff₀ (by positivity), mul_pow, div_pow]
    have h3 : (R ^ 2 - ρ ^ 2) ^ 2 / (2 * R ^ 2) ^ 2 * ‖(R : ℂ) ^ 2 - conj x * w₀‖ ^ 2 ≤
        (R ^ 2 - ρ ^ 2) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; gcongr
    linarith
  have hbound : ∀ p : ℕ, ‖f w₀‖ ≤ B * κ ^ p := by
    intro p
    obtain ⟨ζ, g, h1, h2, h3⟩ := hall p
    have hB0 : 0 ≤ B := by
      obtain ⟨u, hu⟩ : (sphere (0 : ℂ) R).Nonempty := NormedSpace.sphere_nonempty.2 hR0.le
      exact (norm_nonneg _).trans (hB u hu)
    have h4 := blaschke_bound hR0 hRR (fun i => (h1 i).trans_lt hρR') h2 (B := B)
      (fun w hw => by rw [← h3]; exact hB w (mem_sphere_zero_iff_norm.2 hw)) (hw₀.trans hρR'.le)
    rw [← h3] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    calc _ ≤ ∏ _i : Fin p, κ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
          hfac _ (h1 i)
      _ = _ := by simp
  have hlim : Tendsto (fun p : ℕ => B * κ ^ p) atTop (𝓝 (B * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hκ1).const_mul B
  have := ge_of_tendsto' hlim hbound
  rw [mul_zero] at this
  exact hf₀ (norm_le_zero_iff.1 this)

end

end ErdosContinuumLemniscateArea
