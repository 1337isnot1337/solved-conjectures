import Conjectures.PisotRajchmanNormality.Code
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A bounded difference inequality with a long delay

Azuma's inequality for bounded functions `X k` of a random code. The function `X k` is decided by
the letters before the stopping rule `ρ k` and has mean at most zero given the letters before `σ k`.
If `ρ k ≤ σ j` for `k + L ≤ j`, the sums over the residue classes modulo `L` are controlled
separately.
-/

open MeasureTheory Filter Topology Finset ProbabilityTheory
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

lemma exp_mul_le {s c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) :
    Real.exp (s * x) ≤ Real.cosh (s * c) + x * (Real.sinh (s * c) / c) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have ha : 0 ≤ (1 + x / c) / 2 := by
    have : -1 ≤ x / c := by rw [le_div_iff₀ hc]; linarith
    linarith
  have hb : 0 ≤ (1 - x / c) / 2 := by
    have : x / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
    linarith
  have h3 := convexOn_exp.right (Set.mem_univ (s * c)) (Set.mem_univ (-(s * c))) ha hb (by ring)
  have h4 : ((1 + x / c) / 2) • (s * c) + ((1 - x / c) / 2) • (-(s * c)) = s * x := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [h4] at h3
  refine h3.trans (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]; simp only [smul_eq_mul]; field_simp; ring

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_exp_sum {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) {c : ℝ}
    (hc : ∀ i ω, |X i ω| ≤ c) (s : ℝ) (n : ℕ) :
    Integrable (fun ω => Real.exp (s * ∑ k ∈ range n, X k ω)) P := by
  refine Integrable.of_bound
    ((Finset.measurable_sum _ fun i _ => hm i).const_mul s).exp.aestronglyMeasurable (Real.exp (|s| * (n * c))) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hc i ω).trans (by simp))

/-- The exponential moment of a sum of bounded differences. -/
lemma integral_exp_sum_le {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ i ω, |X i ω| ≤ c) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (h : ∀ i < n, ∫ ω, Real.exp (s * ∑ k ∈ range i, X k ω) * X i ω ∂P ≤ 0) :
    ∫ ω, Real.exp (s * ∑ k ∈ range n, X k ω) ∂P ≤ Real.exp ((s * c) ^ 2 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have hi := integrable_exp_sum (P := P) hm hc s n
    have hi2 : Integrable (fun ω => Real.exp (s * ∑ k ∈ range n, X k ω) * X n ω) P :=
      hi.mul_bdd (hm n).aestronglyMeasurable (ae_of_all _ fun ω => hc n ω)
    have hsh : 0 ≤ Real.sinh (s * c) / c :=
      div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) hc0.le
    calc _ ≤ ∫ ω, (Real.cosh (s * c) * Real.exp (s * ∑ k ∈ range n, X k ω)
          + (Real.sinh (s * c) / c) * (Real.exp (s * ∑ k ∈ range n, X k ω) * X n ω)) ∂P := by
          refine integral_mono (integrable_exp_sum hm hc s (n + 1))
            ((hi.const_mul _).add (hi2.const_mul _)) fun ω => ?_
          simp only
          rw [sum_range_succ, mul_add, Real.exp_add]
          have := mul_le_mul_of_nonneg_left (exp_mul_le (s := s) hc0 (hc n ω))
            (Real.exp_pos (s * ∑ k ∈ range n, X k ω)).le
          linarith
      _ = Real.cosh (s * c) * ∫ ω, Real.exp (s * ∑ k ∈ range n, X k ω) ∂P
          + (Real.sinh (s * c) / c) *
            ∫ ω, Real.exp (s * ∑ k ∈ range n, X k ω) * X n ω ∂P := by
          rw [integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ Real.exp ((s * c) ^ 2 / 2) * Real.exp ((s * c) ^ 2 / 2) ^ n + 0 := by
          refine add_le_add ?_ (mul_nonpos_of_nonneg_of_nonpos hsh (h n (by omega)))
          exact mul_le_mul (Real.cosh_le_exp_half_sq _) h1
            (integral_nonneg fun ω => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by ring

/-- Azuma's inequality for a sum of `n ≥ 1` terms. -/
lemma azuma {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ i ω, |X i ω| ≤ c) {n : ℕ} (hn : 0 < n)
    (h : ∀ s : ℝ, 0 ≤ s → ∀ i < n, ∫ ω, Real.exp (s * ∑ k ∈ range i, X k ω) * X i ω ∂P ≤ 0)
    {lam : ℝ} (hl : 0 ≤ lam) :
    P.real {ω | lam ≤ ∑ k ∈ range n, X k ω} ≤ Real.exp (-(lam ^ 2 / (2 * (n * c ^ 2)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := lam / (n * c ^ 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ k ∈ range n, X k ω) lam hs0
    (integrable_exp_sum hm hc s n)
  refine h1.trans ?_
  have h2 := integral_exp_sum_le hm hc0 hc hs0 n (h s hs0)
  calc _ ≤ Real.exp (-s * lam) * Real.exp ((s * c) ^ 2 / 2) ^ n := by
        gcongr; exact h2
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, hs]
        congr 1; field_simp; ring

end

lemma sum_range_mul_eq {E : Type*} [AddCommMonoid E] (f : ℕ → E) (L n : ℕ) :
    ∑ k ∈ range (L * n), f k = ∑ r ∈ range L, ∑ i ∈ range n, f (r + i * L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_range_succ]; congr 2; ring

variable {m : ℕ} {p : Fin m → ℝ}

/-- **The bounded difference inequality with delay `L`.** -/
theorem code_azuma (hp : Weights p) {σ ρ : ℕ → Code m → ℕ} (hρ : ∀ k, Stopping (ρ k))
    {L : ℕ} (hL : 0 < L) (hle : ∀ k j, k + L ≤ j → ∀ ω, ρ k ω ≤ σ j ω) {X : ℕ → Code m → ℝ}
    (hX : ∀ k, Determined (ρ k) (X k)) {c : ℝ} (hc0 : 0 < c) (hc : ∀ k ω, |X k ω| ≤ c)
    (hmean : ∀ (k : ℕ) (H : Code m → ℝ) (C : ℝ), Determined (σ k) H → Measurable H →
      (∀ ω, 0 ≤ H ω) → (∀ ω, H ω ≤ C) → ∫ ω, H ω * X k ω ∂codeLaw p ≤ 0)
    (J : ℕ) {lam : ℝ} (hl : 0 ≤ lam) :
    (codeLaw p).real {ω | lam ≤ ∑ k ∈ range J, X k ω}
      ≤ L * Real.exp (-(lam ^ 2 / (2 * c ^ 2 * (L * (J + L))))) := by
  classical
  have h1 := hp.isProbabilityMeasure_code
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set n := J / L + 1 with hn
  let X' : ℕ → Code m → ℝ := fun k => if k < J then X k else fun _ => 0
  have hX'm : ∀ k, Measurable (X' k) := fun k => by
    simp only [X']; split_ifs
    · exact (hX k).measurable (hρ k)
    · exact measurable_const
  have hX'd : ∀ k, Determined (ρ k) (X' k) := fun k => by
    simp only [X']; split_ifs
    · exact hX k
    · exact fun _ _ _ => rfl
  have hX'c : ∀ k ω, |X' k ω| ≤ c := fun k ω => by
    simp only [X']; split_ifs
    · exact hc k ω
    · simpa using hc0.le
  have hJ : J ≤ L * n := by
    have := Nat.lt_div_mul_add (a := J) hL
    rw [hn, mul_add_one, mul_comm]; omega
  have hsum : ∀ ω, ∑ k ∈ range J, X k ω = ∑ r ∈ range L, ∑ i ∈ range n, X' (r + i * L) ω := by
    intro ω
    rw [← sum_range_mul_eq (fun k => X' k ω),
      ← sum_subset (range_subset_range.2 hJ) fun k _ hk => by
        simp only [X']; rw [ite_eq_right (by simpa using hk)]]
    exact sum_congr rfl fun k hk => by simp only [X']; rw [ite_eq_left (mem_range.1 hk)]
  have hcls : ∀ r, (codeLaw p).real {ω | lam / L ≤ ∑ i ∈ range n, X' (r + i * L) ω}
      ≤ Real.exp (-(lam ^ 2 / (2 * c ^ 2 * (L * (J + L))))) := by
    intro r
    refine (azuma (fun i => hX'm _) hc0 (fun i ω => hX'c _ ω) (Nat.succ_pos _) ?_
      (by positivity)).trans ?_
    · intro s hs i _
      by_cases hi : r + i * L < J
      · have e : X' (r + i * L) = X (r + i * L) := by simp only [X']; rw [ite_eq_left hi]
        rw [e]
        refine hmean _ _ (Real.exp (s * (i * c))) ?_ ?_ (fun ω => (Real.exp_pos _).le) fun ω => ?_
        · intro ω ω' hω
          simp only
          congr 2
          refine sum_congr rfl fun k hk => ?_
          have hk := mem_range.1 hk
          refine ((hX'd _).mono (hle _ (r + i * L) ?_)) ω ω' hω
          have : (k + 1) * L ≤ i * L := Nat.mul_le_mul_right _ hk
          linarith
        · exact ((Finset.measurable_sum _ fun i _ => hX'm _).const_mul s).exp
        · rw [Real.exp_le_exp]
          gcongr
          refine (sum_le_sum fun k _ => (le_abs_self _).trans (hX'c _ ω)).trans (by simp)
      · have e : X' (r + i * L) = fun _ => 0 := by simp only [X']; rw [ite_eq_right hi]
        simp [e]
    · rw [Real.exp_le_exp, neg_le_neg_iff]
      have h3 : ((n : ℕ) : ℝ) * L ≤ J + L := by
        have : n * L ≤ J + L := by
          rw [hn, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
        exact_mod_cast this
      have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by rw [hn]; positivity
      rw [div_pow, div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc _ = 2 * c ^ 2 * (L * (((n : ℕ) : ℝ) * L)) := by ring
        _ ≤ _ := by gcongr
  calc _ ≤ (codeLaw p).real (⋃ r ∈ range L, {ω | lam / L ≤ ∑ i ∈ range n, X' (r + i * L) ω}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq, hsum] at hω
        by_contra hcon
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
        have := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hL.ne') hcon
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hL'.ne'] at this
        exact absurd hω (not_le.2 this)
    _ ≤ ∑ r ∈ range L, (codeLaw p).real {ω | lam / L ≤ ∑ i ∈ range n, X' (r + i * L) ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ _ := (sum_le_sum fun r _ => hcls r).trans (by simp)

end EffectiveSelfSimilarNormality
