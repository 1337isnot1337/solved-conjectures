import Conjectures.NemethSeberryShuAlternativePairCounting
import Conjectures.NemethSeberryShuAlternativePairContraction
import Conjectures.NemethSeberryShuSwapLipschitz
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The geometric generating series for frequency-pair multiplicities and its
exact evaluation as the inverse square root of the Gram determinant. -/

open Classical Filter Finset
open scoped BigOperators Matrix

namespace NemethSeberryShu

noncomputable section

variable {ν : Type*} [Fintype ν]

private def multiplicityBoxEmbedding (n : ℕ) : (ν → Fin (n + 1)) ↪ (ν → ℕ) where
  toFun m c := m c
  inj' := by
    intro m m' h
    funext c
    exact Fin.ext (congrFun h c)

private theorem hasSum_geometric_pi (x : ν → ℝ) (hx0 : ∀ c, 0 ≤ x c)
    (hx1 : ∀ c, x c < 1) :
    HasSum (fun m : ν → ℕ => ∏ c, x c ^ m c) (∏ c, (1 - x c)⁻¹) := by
  classical
  let f (m : ν → ℕ) : ℝ := ∏ c, x c ^ m c
  let box (n : ℕ) : Finset (ν → ℕ) := univ.map (multiplicityBoxEmbedding n)
  have hf : ∀ m, 0 ≤ f m := fun m => prod_nonneg fun c _ => pow_nonneg (hx0 c) _
  have hbox : Tendsto box atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro u
    refine ⟨u.sup (fun m => univ.sup m), ?_⟩
    intro n hn m hm
    apply Finset.mem_map.mpr
    refine ⟨fun c => ⟨m c, Nat.lt_succ_of_le ?_⟩, mem_univ _, rfl⟩
    exact (le_sup (mem_univ c)).trans ((le_sup hm).trans hn)
  have hboxsum (n : ℕ) :
      (∑ m ∈ box n, f m) = ∏ c : ν, ∑ k ∈ range (n + 1), x c ^ k := by
    unfold box
    rw [sum_map]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.prod_sum (fun (c : ν) (i : Fin (n + 1)) => x c ^ (i : ℕ))).symm
  have hlimit : Tendsto (fun n => ∑ m ∈ box n, f m) atTop
      (nhds (∏ c, (1 - x c)⁻¹)) := by
    simp_rw [hboxsum]
    apply tendsto_finsetProd
    intro c _
    exact (hasSum_geometric_of_lt_one (hx0 c) (hx1 c)).tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a h => by omega⟩)
  have hs : Summable f := by
    apply summable_of_sum_le hf (c := ∏ c, (1 - x c)⁻¹)
    intro u
    apply ge_of_tendsto hlimit
    filter_upwards [hbox.eventually_ge_atTop u] with n hn
    exact sum_mono_set_of_nonneg hf hn
  apply hasSum_of_subseq_of_summable (s := box) _ hbox hlimit
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _)] using hs

private def multiplicityFiberEquiv (r : ℕ) :
    WordMultiplicities ν r ≃ {m : ν → ℕ // ∑ c, m c = r} where
  toFun m := ⟨fun c => m.1 c, m.2⟩
  invFun m := ⟨fun c => ⟨m.1 c, Nat.lt_succ_of_le (calc
    m.1 c ≤ ∑ d, m.1 d := single_le_sum (fun d _ => Nat.zero_le (m.1 d)) (mem_univ c)
    _ = r := m.2)⟩, m.2⟩
  left_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv _ := rfl

private def multiplicityTotalEquiv : (Σ r : ℕ, WordMultiplicities ν r) ≃ (ν → ℕ) :=
  (Equiv.sigmaCongrRight multiplicityFiberEquiv).trans
    (Equiv.sigmaFiberEquiv (fun m : ν → ℕ => ∑ c, m c))

/-- Summing all complete homogeneous coefficients in a finite set of
nonnegative weights gives the product of the coordinate geometric series. -/
theorem hasSum_wordMultiplicities_geometric (x : ν → ℝ) (hx0 : ∀ c, 0 ≤ x c)
    (hx1 : ∀ c, x c < 1) :
    HasSum (fun r => ∑ m : WordMultiplicities ν r, ∏ c, x c ^ (m.1 c : ℕ))
      (∏ c, (1 - x c)⁻¹) := by
  classical
  have h := multiplicityTotalEquiv.hasSum_iff.mpr (hasSum_geometric_pi x hx0 hx1)
  exact h.sigma (fun r => hasSum_fintype fun m : WordMultiplicities ν r =>
    ∏ c, x c ^ (m.1 c : ℕ))

variable {p : ℕ} [Fact p.Prime]

/-- Pairing opposite frequencies turns the Gram determinant into a square. -/
theorem centeredCirculant_det_eq_pairing_square (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    (1 - (centeredCirculant S)ᵀ * centeredCirculant S).det =
      (∏ c : FrequencyPairs p, (1 - ‖centeredFourier S c.1.1‖ ^ 2)) ^ 2 := by
  classical
  let f (l : ZMod p) := 1 - ‖centeredFourier S l‖ ^ 2
  have hf0 : f 0 = 1 := by simp [f, centeredFourier]
  rw [centeredCirculant_det S hS]
  change (∏ l : ZMod p, f l) = _
  rw [← prod_erase_mul univ f (mem_univ 0), hf0, mul_one]
  rw [prod_subtype (p := fun l : ZMod p => l ≠ 0) (univ.erase 0) (by simp) f,
    ← (signedFrequencyEquiv hp).prod_comp,
    Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, signedFrequencyEquiv_false]
  have htrue (c : FrequencyPairs p) :
      (signedFrequencyEquiv hp (c, true)).1 = -c.1.1 := by
    simpa only [Bool.not_false, signedFrequencyEquiv_false] using
      signedFrequencyEquiv_true hp c false
  have hneg (l : ZMod p) : f (-l) = f l := by
    simp only [f, centeredFourier_neg, Complex.norm_conj]
  calc
    _ = ∏ c : FrequencyPairs p, f c.1.1 * f c.1.1 := by
      apply prod_congr rfl
      intro c _
      exact congrArg (fun y => f y * f c.1.1) (htrue c) |>.trans
        (congrArg (· * f c.1.1) (hneg c.1.1))
    _ = _ := by
      change (∏ c : FrequencyPairs p, f c.1.1 * f c.1.1) =
        (∏ c : FrequencyPairs p, f c.1.1) ^ 2
      rw [Finset.prod_mul_distrib, pow_two]

/-- The product of the coordinate geometric sums is the exponential of the
exact logarithmic determinant correction. -/
theorem pairingGeometricProduct_eq_exp_logDeterminantCorrection (hp : 2 < p)
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    (∏ c : FrequencyPairs p, (1 - ‖centeredFourier S c.1.1‖ ^ 2)⁻¹) =
      Real.exp (logDeterminantCorrection S) := by
  let a : ℝ := ∏ c : FrequencyPairs p, (1 - ‖centeredFourier S c.1.1‖ ^ 2)
  have ha : 0 < a := by
    apply prod_pos
    intro c _
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hgap _) two_ne_zero)
  calc
    _ = a⁻¹ := Finset.prod_inv_distrib (fun c : FrequencyPairs p =>
      1 - ‖centeredFourier S c.1.1‖ ^ 2)
    _ = Real.exp (logDeterminantCorrection S) := ?_
  rw [logDeterminantCorrection,
    centeredCirculant_det_eq_pairing_square hp hS]
  change a⁻¹ = Real.exp (-Real.log (a ^ 2) / 2)
  rw [Real.log_pow]
  push_cast
  rw [show -((2 : ℝ) * Real.log a) / 2 = -Real.log a by ring,
    Real.exp_neg, Real.exp_log ha]

/-- The logarithmic correction is nonnegative under the Fourier gap. -/
theorem one_le_exp_logDeterminantCorrection (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    1 ≤ Real.exp (logDeterminantCorrection S) := by
  rw [← pairingGeometricProduct_eq_exp_logDeterminantCorrection hp hS hgap]
  apply Finset.one_le_prod₀
  intro c _
  refine (one_le_inv₀ (sub_pos.mpr ?_)).2 (sub_le_self _ (sq_nonneg _))
  exact pow_lt_one₀ (norm_nonneg _) (hgap _) two_ne_zero

end

end NemethSeberryShu
