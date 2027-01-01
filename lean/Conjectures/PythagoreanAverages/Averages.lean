import Conjectures.PythagoreanAverages.Action

/-!
# Pythagorean averages: the averages of two and three functions

The vanishing theorem for bounded functions on a probability space, as a statement about the
`L²` norm of the average of two translates and about the integrals of three translates.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace MultAction

variable (A : MultAction μ)

/-- The function `𝔼 (T_{P₁/P₃} F) (T_{P₂/P₃} G)`, where the average is uniform over the integer
triangle `1 ≤ c n < m ≤ N` and `P₁, P₂, P₃` are the values of `q 0, q 1, q 2` at `(m, n)`. -/
def avg (q : Fin 3 → Quad) (c N : ℕ) (F G : X → ℂ) (x : X) : ℂ :=
  ((tri c N).card : ℂ)⁻¹ *
    ∑ z ∈ tri c N, F (A.rat (ratA q z) x) * G (A.rat (ratB q z) x)

/-- The average over the integer triangle of the integrals
`∫ T_{P₁} F₀ · T_{P₂} F₁ · T_{P₃} F₂ dμ`. -/
def tripleAvg (q : Fin 3 → Quad) (c N : ℕ) (F : Fin 3 → X → ℂ) : ℂ :=
  ((tri c N).card : ℂ)⁻¹ *
    ∑ z ∈ tri c N, ∫ x, ∏ k, F k (A.T ((q k).val z.1 z.2).toPNat' x) ∂μ

theorem T_eq_rat (n : ℕ) : A.T n.toPNat' = A.rat (pr n) := by
  rw [← A.rat_pr]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [show ((Nat.toPNat' 0 : ℕ+) : ℕ) = 1 from rfl, pr_one]; simp [pr]
  · rw [Nat.toPNat'_coe, ite_eq_left h]

theorem rat_mul_apply (r s : PosRat) (x : X) : A.rat (r * s) x = A.rat r (A.rat s x) := by
  rw [_root_.map_mul]; rfl

theorem ae_rat {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) (r : PosRat) : ∀ᵐ x ∂μ, P (A.rat r x) :=
  (A.preserves_rat r).quasiMeasurePreserving.ae h

theorem avg_congr (q : Fin 3 → Quad) (c N : ℕ) {F F' G G' : X → ℂ} (hF : F =ᵐ[μ] F')
    (hG : G =ᵐ[μ] G') : A.avg q c N F G =ᵐ[μ] A.avg q c N F' G' := by
  have h1 : ∀ᵐ x ∂μ, ∀ z ∈ tri c N, F (A.rat (ratA q z) x) = F' (A.rat (ratA q z) x) :=
    (Finset.eventually_all _).mpr fun z _ => A.ae_rat hF _
  have h2 : ∀ᵐ x ∂μ, ∀ z ∈ tri c N, G (A.rat (ratB q z) x) = G' (A.rat (ratB q z) x) :=
    (Finset.eventually_all _).mpr fun z _ => A.ae_rat hG _
  filter_upwards [h1, h2] with x h3 h4
  unfold avg
  rw [sum_congr rfl fun z hz => by rw [h3 z hz, h4 z hz]]

variable [IsFiniteMeasure μ]

/-- The average of bounded functions as a bounded function. -/
def avgFunc (q : Fin 3 → Quad) (c N : ℕ) (F G : Func X) : Func X :=
  (((tri c N).card : ℂ)⁻¹) • ∑ z ∈ tri c N, A.shift (ratA q z) F * A.shift (ratB q z) G

theorem sum_func_apply {ι : Type*} (s : Finset ι) (F : ι → Func X) (x : X) :
    (∑ i ∈ s, F i : Func X) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ← ih]; rfl

omit [IsFiniteMeasure μ] in
theorem avgFunc_apply (q : Fin 3 → Quad) (c N : ℕ) (F G : Func X) (x : X) :
    A.avgFunc q c N F G x = A.avg q c N F G x := by
  unfold avgFunc avg
  rw [OAI.EuclideanFiveColor.BoundedMeasurable.smul_apply, sum_func_apply]; rfl

theorem l2_sum {ι : Type*} (s : Finset ι) (F : ι → Func X) :
    l2 μ (∑ i ∈ s, F i) = ∑ i ∈ s, l2 μ (F i) := map_sum _ _ _

theorem norm_l2_smul (c : ℂ) (F : Func X) : ‖l2 μ (c • F)‖ = ‖c‖ * ‖l2 μ F‖ := by
  rw [← norm_smul]; rfl

theorem norm_l2 (F : Func X) : ENNReal.ofReal ‖l2 μ F‖ = eLpNorm F 2 μ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (l2_ae μ F)

theorem pairSum_eq (q : Fin 3 → Quad) (c N : ℕ) (F G : Func X) :
    pairSum (A.multiplier G) q c (l2 μ F) N =
      l2 μ (∑ z ∈ tri c N, A.shift (ratA q z) F * A.shift (ratB q z) G) := by
  rw [l2_sum]
  refine sum_congr rfl fun z _ => ?_
  change mulLpCLM μ (A.shift _ G) (A.rep.op _ (l2 μ F)) = _
  rw [A.rep_l2, mulLp_l2, mul_comm]

theorem norm_avgFunc (q : Fin 3 → Quad) (c N : ℕ) (F G : Func X) :
    ‖l2 μ (A.avgFunc q c N F G)‖ =
      ((tri c N).card : ℝ)⁻¹ * ‖pairSum (A.multiplier G) q c (l2 μ F) N‖ := by
  rw [avgFunc, norm_l2_smul, pairSum_eq, norm_inv, Complex.norm_natCast]

theorem tendsto_avgFunc {q : Fin 3 → Quad} {c : ℕ} (hc2 : c ≤ 2) {F G : Func X}
    (h : Decays (A.multiplier G) q c (l2 μ F)) :
    Tendsto (fun N => ‖l2 μ (A.avgFunc q c N F G)‖) atTop (𝓝 0) := by
  have h1 := h.const_mul 16
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 6] with N hN
  rw [norm_avgFunc, inv_mul_eq_div, ← mul_div_assoc]
  have h2 : ((N : ℝ) ^ 2) ≤ 16 * (tri c N).card := by exact_mod_cast card_tri_ge hc2 hN
  have h3 : (0 : ℝ) < (tri c N).card := by exact_mod_cast tri_nonempty hc2 hN
  have h4 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  rw [div_le_div_iff₀ h3 h4]
  nlinarith [norm_nonneg (pairSum (A.multiplier G) q c (l2 μ F) N)]

omit [IsFiniteMeasure μ] in
theorem avgFunc_swap (q : Fin 3 → Quad) (c N : ℕ) (F G : Func X) :
    A.avgFunc (q ∘ Equiv.swap 0 1) c N G F = A.avgFunc q c N F G := by
  unfold avgFunc
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have h1 : ratA (q ∘ Equiv.swap 0 1) z = ratB q z := rfl
  have h2 : ratB (q ∘ Equiv.swap 0 1) z = ratA q z := rfl
  rw [h1, h2, mul_comm]

/-- **Vanishing of the norm** for bounded functions, in spectral terms. -/
theorem avgFunc_vanishing (hFKM : FKMTheorem) {F G : Func X} (hF : CondC A.rep (l2 μ F))
    (hG : CondC A.rep (l2 μ G)) {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (hc2 : c ≤ 2) (h0 : q 0 ≠ .add) (h1 : q 1 ≠ .add)
    (h : specMeasure A.rep (l2 μ F) pretSet = 0 ∨ specMeasure A.rep (l2 μ G) pretSet = 0) :
    Tendsto (fun N => ‖l2 μ (A.avgFunc q c N F G)‖) atTop (𝓝 0) := by
  rcases h with h | h
  · exact A.tendsto_avgFunc hc2 (vanishing hFKM hF hG _ h hq hc hc2 h0)
  · simp only [← A.avgFunc_swap q c _ F G]
    exact A.tendsto_avgFunc hc2 (vanishing hFKM hG hF _ h
      (hq.comp (Equiv.swap 0 1).injective) (fun j => hc _) hc2 h1)

/-! ### Integrals of three functions -/

omit [IsFiniteMeasure μ] in
theorem integral_prod_eq {a : Fin 3 → ℕ} (F : Fin 3 → X → ℂ) :
    ∫ x, ∏ k, F k (A.T (a k).toPNat' x) ∂μ =
      ∫ x, F 0 (A.rat (pr (a 0) / pr (a 2)) x) * F 1 (A.rat (pr (a 1) / pr (a 2)) x) *
        F 2 x ∂μ := by
  have hm := A.preserves_rat (pr (a 2))
  have he : MeasurableEmbedding (A.rat (pr (a 2))) :=
    MeasurableEquiv.measurableEmbedding
      { toEquiv := A.rat (pr (a 2))
        measurable_toFun := hm.measurable
        measurable_invFun := by
          have h := (A.preserves_rat (pr (a 2))⁻¹).measurable
          rw [map_inv] at h; exact h }
  symm
  rw [← hm.integral_comp he]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Fin.prod_univ_three, T_eq_rat]
  rw [← A.rat_mul_apply, ← A.rat_mul_apply, div_mul_cancel, div_mul_cancel]

theorem tripleAvg_eq (q : Fin 3 → Quad) (c N : ℕ) (F : Fin 3 → Func X) :
    A.tripleAvg q c N (fun k => F k) =
      ∫ x, A.avgFunc q c N (F 0) (F 1) x * F 2 x ∂μ := by
  unfold tripleAvg
  simp only [avgFunc_apply, avg, integral_prod_eq]
  simp_rw [mul_assoc, integral_const_mul, sum_mul]
  rw [integral_finsetSum]
  · simp only [mul_assoc]; rfl
  · intro z _
    exact integrable μ (A.shift (ratA q z) (F 0) * A.shift (ratB q z) (F 1) * F 2)

theorem norm_integral_mul_le (F G : Func X) :
    ‖∫ x, F x * G x ∂μ‖ ≤ ‖l2 μ F‖ * ‖l2 μ G‖ := by
  have h : ∫ x, F x * G x ∂μ = ⟪l2 μ (bmConj G), l2 μ F⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [l2_ae μ (bmConj G), l2_ae μ F] with x h1 h2
    rw [h1, h2]; simp [RCLike.inner_apply]
  have h2 : ‖l2 μ (bmConj G)‖ = ‖l2 μ G‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_l2_sq, norm_l2_sq]
    simp
  rw [h, mul_comm, ← h2]
  exact norm_inner_le_norm _ _

theorem norm_tripleAvg_le (q : Fin 3 → Quad) (c N : ℕ) (F : Fin 3 → Func X) :
    ‖A.tripleAvg q c N (fun k => F k)‖ ≤
      ‖l2 μ (A.avgFunc q c N (F 0) (F 1))‖ * ‖l2 μ (F 2)‖ := by
  rw [tripleAvg_eq]; exact norm_integral_mul_le _ _

omit [IsFiniteMeasure μ] in
theorem tripleAvg_perm (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → Quad) (c N : ℕ) (F : Fin 3 → X → ℂ) :
    A.tripleAvg (q ∘ σ) c N (F ∘ σ) = A.tripleAvg q c N F := by
  unfold tripleAvg
  congr 1
  refine sum_congr rfl fun z _ => integral_congr_ae (.of_forall fun x => ?_)
  exact Equiv.prod_comp σ fun k => F k (A.T ((q k).val z.1 z.2).toPNat' x)

/-- Vanishing of the integrals when one function is orthogonal to the pretentious part. -/
theorem tripleAvg_func (hFKM : FKMTheorem) {F : Fin 3 → Func X} {i j : Fin 3} (hij : i ≠ j)
    (hi : CondC A.rep (l2 μ (F i))) (hj : CondC A.rep (l2 μ (F j)))
    {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (hc2 : c ≤ 2) (h0 : q i ≠ .add)
    (h : specMeasure A.rep (l2 μ (F i)) pretSet = 0) :
    Tendsto (fun N => A.tripleAvg q c N (fun k => F k)) atTop (𝓝 0) := by
  have hσ : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
  obtain ⟨σ, h1, h2⟩ := hσ i j hij
  subst h1 h2
  have h3 := A.tendsto_avgFunc hc2 (vanishing hFKM hi hj (A.multiplier (F (σ 1))) h
    (hq.comp σ.injective) (fun j => hc _) hc2 h0)
  have h4 := h3.mul_const ‖l2 μ (F (σ 2))‖
  rw [zero_mul] at h4
  refine squeeze_zero_norm (fun N => ?_) h4
  rw [← A.tripleAvg_perm σ]
  exact A.norm_tripleAvg_le (q ∘ σ) c N (F ∘ σ)

end MultAction

end PythagoreanAverages

end
