import Conjectures.NormalityBeyondPisot.TwistedScenery

/-!
# Self-similar measures

A non-atomic self-similar probability is also self-similar for an alphabet with an involution:
two maps that do not commute give two compositions of length two with the same ratio and different
translation parts, and a further composition with many maps separates their images. This replaces
the disintegration of Algom, Baker and Shmerkin.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality
open BugeaudCantorSelfNormal (shift)
open scoped ENNReal

namespace NormalityBeyondPisot

variable {ν : Measure ℝ} {n m : ℕ} {p r t : Fin n → ℝ} {q s u : Fin m → ℝ}

/-- The invariance in terms of sets. -/
lemma selfSimilar_apply (h : ν = ∑ j, ENNReal.ofReal (p j) • ν.map fun x => r j * x + t j) {A : Set ℝ}
    (hA : MeasurableSet A) : ν A = ∑ j, ENNReal.ofReal (p j) * ν {x | r j * x + t j ∈ A} := by
  conv_lhs => rw [h, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hA]
  rfl

/-- The weights of the composed system. -/
def compWeight (p : Fin n → ℝ) (q : Fin m → ℝ) (k : Fin (n * m)) : ℝ :=
  p (finProdFinEquiv.symm k).1 * q (finProdFinEquiv.symm k).2

/-- The translation parts of the composed system. -/
def compTrans (r t : Fin n → ℝ) (u : Fin m → ℝ) (k : Fin (n * m)) : ℝ :=
  r (finProdFinEquiv.symm k).1 * u (finProdFinEquiv.symm k).2 + t (finProdFinEquiv.symm k).1

lemma compWeight_mk (p : Fin n → ℝ) (q : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    compWeight p q (finProdFinEquiv (i, j)) = p i * q j := by
  rw [compWeight, Equiv.symm_apply_apply]

lemma compTrans_mk (r t : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    compTrans r t u (finProdFinEquiv (i, j)) = r i * u j + t i := by
  rw [compTrans, Equiv.symm_apply_apply]

/-- The composition of two systems with the same invariant probability. -/
lemma comp_selfSimilar (h : IsSelfSimilar ν p r t) (h' : IsSelfSimilar ν q s u) :
    IsSelfSimilar ν (compWeight p q) (compWeight r s) (compTrans r t u) where
  prob := h.prob
  weights := ⟨fun k => mul_pos (h.weights.pos _) (h'.weights.pos _), by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [compWeight_mk, ← Finset.mul_sum, h'.weights.sum, mul_one, h.weights.sum]⟩
  ratio_ne k := mul_ne_zero (h.ratio_ne _) (h'.ratio_ne _)
  ratio_lt k := by
    rw [compWeight, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h'.ratio_lt _).le).trans_lt (h.ratio_lt _)
  invariant := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.finsetSum_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, selfSimilar_apply h.invariant hA]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAi : MeasurableSet {x | r i * x + t i ∈ A} := (by fun_prop : Measurable fun x => r i * x + t i) hA
    rw [selfSimilar_apply h'.invariant hAi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.smul_apply, Measure.map_apply (by fun_prop) hA, compWeight_mk, compWeight_mk, compTrans_mk,
      ENNReal.ofReal_mul (h.weights.pos i).le, smul_eq_mul, mul_assoc]
    congr 3
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    ring_nf

/-- The systems of long compositions. -/
lemma exists_iterate (h : IsSelfSimilar ν p r t) {c D : ℝ} (hc : ∀ j, |r j| ≤ c)
    (hD : ∀ j x, |x| ≤ D → |r j * x + t j| ≤ D) (i : Fin n) (N : ℕ) :
    ∃ (m : ℕ) (q s u : Fin m → ℝ), IsSelfSimilar ν q s u ∧ (∀ j, |s j| ≤ c ^ (N + 1)) ∧
      (∀ j x, |x| ≤ D → |s j * x + u j| ≤ D) ∧ ∃ j, |s j| = |r i| ^ (N + 1) := by
  induction N with
  | zero => exact ⟨n, p, r, t, h, by simpa using hc, hD, i, by simp⟩
  | succ N ih =>
    obtain ⟨m, q, s, u, h1, h2, h3, j, h4⟩ := ih
    refine ⟨n * m, _, _, _, comp_selfSimilar h h1, fun k => ?_, fun k x hx => ?_, finProdFinEquiv (i, j), ?_⟩
    · rw [compWeight, abs_mul, pow_succ' c]
      exact mul_le_mul (hc _) (h2 _) (abs_nonneg _) ((abs_nonneg _).trans (hc (finProdFinEquiv.symm k).1))
    · have := hD (finProdFinEquiv.symm k).1 _ (h3 (finProdFinEquiv.symm k).2 x hx)
      have e : compWeight r s k * x + compTrans r t u k
          = r (finProdFinEquiv.symm k).1 * (s (finProdFinEquiv.symm k).2 * x + u (finProdFinEquiv.symm k).2)
            + t (finProdFinEquiv.symm k).1 := by rw [compWeight, compTrans]; ring
      rwa [e]
    · rw [compWeight_mk, abs_mul, h4]; ring

/-- Two maps with equal weights and ratios and different translation parts give an alphabet with an
involution, after composition with strong contractions. -/
lemma twisted_of_pair (h : IsSelfSimilar ν p r t) (h' : IsSelfSimilar ν q s u) {D η : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ j x, |x| ≤ D → |r j * x + t j| ≤ D) (hD' : ∀ j x, |x| ≤ D → |s j * x + u j| ≤ D)
    (hη : ∀ j, |s j| ≤ η) {α β : Fin n} (hp : p α = p β) (hr : r α = r β) (ht : t α ≠ t β)
    (hs : 4 * D * η ≤ |t α - t β|) (j₀ : Fin m) :
    Twisted (compWeight p q) (compWeight r s) (compTrans r t u)
      (fun k => finProdFinEquiv (Equiv.swap α β (finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) D
      (|t α - t β| / 2) := by
  have hαβ : α ≠ β := fun h => ht (by rw [h])
  have hC := comp_selfSimilar h h'
  have hsw : ∀ (v : Fin n → ℝ), v α = v β → ∀ i, v (Equiv.swap α β i) = v i := fun v hv i => by
    by_cases h1 : i = α
    · rw [h1, Equiv.swap_apply_left, hv]
    · by_cases h2 : i = β
      · rw [h2, Equiv.swap_apply_right, hv]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨hC.weights, hC.ratio_ne, hC.ratio_lt, fun k => ?_, fun k => ?_, fun k => ?_,
    ⟨finProdFinEquiv (α, j₀), ?_⟩, hD0, fun k x hx => ?_, half_pos (abs_pos.2 (sub_ne_zero.2 ht)), fun k hk x y hx hy => ?_⟩
  · obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply, Equiv.swap_apply_self]
  · rw [compWeight_mk, hsw p hp]; rfl
  · rw [compWeight_mk, hsw r hr]; rfl
  · rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]
    intro h1
    exact hαβ.symm (congrArg Prod.fst (finProdFinEquiv.injective h1))
  · have e : compWeight r s k * x + compTrans r t u k
        = r (finProdFinEquiv.symm k).1 * (s (finProdFinEquiv.symm k).2 * x + u (finProdFinEquiv.symm k).2)
          + t (finProdFinEquiv.symm k).1 := by rw [compWeight, compTrans]; ring
    rw [e]; exact hD _ _ (hD' _ x hx)
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply] at hk ⊢
    have hi : |t i - t (Equiv.swap α β i)| = |t α - t β| := by
      by_cases h1 : i = α
      · rw [h1, Equiv.swap_apply_left]
      · by_cases h2 : i = β
        · rw [h2, Equiv.swap_apply_right, abs_sub_comm]
        · exact absurd (by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]) hk
    rw [compWeight_mk, compTrans_mk, compWeight_mk, compTrans_mk, hsw r hr]
    have e : r i * s j * x + (r i * u j + t i) - (r i * s j * y + (r i * u j + t (Equiv.swap α β i)))
        = (t i - t (Equiv.swap α β i)) - -(r i * s j * (x - y)) := by ring
    rw [e]
    have h3 : |-(r i * s j * (x - y))| ≤ 2 * D * η := by
      rw [abs_neg, abs_mul, abs_mul]
      have h4 : |x - y| ≤ 2 * D := by
        have h5 := abs_le.1 hx
        have h6 := abs_le.1 hy
        exact abs_le.2 (by constructor <;> linarith)
      have h5 : |r i| * |s j| ≤ η :=
        (mul_le_of_le_one_left (abs_nonneg _) (h.ratio_lt i).le).trans (hη j)
      have h6 : 0 ≤ η := (abs_nonneg _).trans (hη j)
      calc |r i| * |s j| * |x - y| ≤ η * (2 * D) := mul_le_mul h5 h4 (abs_nonneg _) h6
        _ = 2 * D * η := by ring
    have h7 := abs_sub_abs_le_abs_sub (t i - t (Equiv.swap α β i)) (-(r i * s j * (x - y)))
    rw [hi] at h7
    linarith

/-- If all maps commute then the measure is a point mass. -/
lemma exists_not_commute (h : IsSelfSimilar ν p r t) [NullSingletonClass ν] (i₀ : Fin n) :
    ∃ i j, r i * t j + t i ≠ r j * t i + t j := by
  by_contra hne
  push Not at hne
  set x₀ := t i₀ / (1 - r i₀) with hx
  have h1 : ∀ j, r j ≠ 1 := fun j hj => by have := h.ratio_lt j; rw [hj] at this; simp at this
  have hfix : ∀ j, r j * x₀ + t j = x₀ := fun j => by
    have h2 : (1 - r i₀) ≠ 0 := sub_ne_zero.2 (h1 i₀).symm
    have h3 := hne i₀ j
    rw [hx]; field_simp; linarith
  obtain ⟨c, B, hc0, hc1, hB, hsc, -, hpt⟩ := exists_code_bounds (r := r) h.ratio_lt t
  have key : ∀ N : ℕ, ∀ z : Code n, |pt r t z - x₀| ≤ |scale r z N| * (B + |x₀|) := by
    intro N
    induction N with
    | zero =>
      intro z
      simp only [scale, Finset.range_zero, Finset.prod_empty, abs_one, one_mul]
      exact (abs_sub _ _).trans (add_le_add (hpt z) le_rfl)
    | succ N ih =>
      intro z
      have h7 : scale r z (N + 1) = r (z 0) * scale r (shift 1 z) N := by
        rw [scale, Finset.prod_range_succ', mul_comm, scale]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by rw [shift, add_comm]
      have h8 : pt r t z - x₀ = r (z 0) * (pt r t (shift 1 z) - x₀) := by
        rw [pt_step h.ratio_lt]; linear_combination hfix (z 0)
      rw [h8, h7, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
  have hall : ∀ z : Code n, pt r t z = x₀ := fun z => by
    have h2 : Tendsto (fun N : ℕ => c ^ N * (B + |x₀|)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const (B + |x₀|)
    have h3 := ge_of_tendsto' h2 fun N => (key N z).trans
      (mul_le_mul_of_nonneg_right (hsc z N) (add_nonneg hB (abs_nonneg _)))
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))
  have hP := h.weights.isProbabilityMeasure_code
  have h4 : ν {x₀} = 1 := by
    rw [← h.map_pt, Measure.map_apply (measurable_pt r t) (measurableSet_singleton _)]
    have : pt r t ⁻¹' {x₀} = univ := eq_univ_of_forall fun z => hall z
    rw [this, measure_univ]
  rw [measure_singleton] at h4
  exact zero_ne_one h4

/-- **Self-similar measures (Algom, Problem 4.2).** Let `ν` be a non-atomic self-similar probability
for finitely many maps `x ↦ r_i x + t_i`, `0 < |r_i| < 1`, with positive weights. If `b > 1` and
`log |r_i| / log b` is irrational for some `i`, then for every `C¹` diffeomorphism `f` of the line
the greedy orbit of `f x` in base `b` is distributed as the Rényi–Parry probability for `ν`-almost
every `x`. No separation of the maps is assumed. -/
theorem self_similar_equidistribution {b : ℝ} (hb : 1 < b) (h : IsSelfSimilar ν p r t) [NullSingletonClass ν]
    (hirr : ∃ i, Irrational (log |r i| / log b)) {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂ν, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  obtain ⟨i, hi⟩ := hirr
  obtain ⟨α, β, hne⟩ := exists_not_commute h i
  obtain ⟨c, hc0, hc1, hc⟩ := Contracting.bound (r := r) h.ratio_lt
  set D := (∑ j, |t j|) / (1 - c) with hD
  have hc1' : 0 < 1 - c := sub_pos.2 hc1
  have hD0 : 0 ≤ D := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hc1'.le
  have hDm : ∀ j x, |x| ≤ D → |r j * x + t j| ≤ D := fun j x hx => by
    have h1 : |t j| ≤ ∑ j, |t j| := Finset.single_le_sum (f := fun j => |t j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j, |t j| = D * (1 - c) := by rw [hD, div_mul_cancel₀ _ hc1'.ne']
    have h3 : |r j| * |x| ≤ c * D := mul_le_mul (hc j) hx (abs_nonneg _) hc0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; linarith
  -- the pairs `αβ` and `βα`
  have h2 := comp_selfSimilar h h
  have hD2 : ∀ k x, |x| ≤ D → |compWeight r r k * x + compTrans r t t k| ≤ D := fun k x hx => by
    have e : compWeight r r k * x + compTrans r t t k
        = r (finProdFinEquiv.symm k).1 * (r (finProdFinEquiv.symm k).2 * x + t (finProdFinEquiv.symm k).2)
          + t (finProdFinEquiv.symm k).1 := by rw [compWeight, compTrans]; ring
    rw [e]; exact hDm _ _ (hDm _ x hx)
  set A : Fin (n * n) := finProdFinEquiv (α, β) with hA
  set A' : Fin (n * n) := finProdFinEquiv (β, α) with hA'
  have hpA : compWeight p p A = compWeight p p A' := by rw [hA, hA', compWeight_mk, compWeight_mk, mul_comm]
  have hrA : compWeight r r A = compWeight r r A' := by rw [hA, hA', compWeight_mk, compWeight_mk, mul_comm]
  have htA : compTrans r t t A ≠ compTrans r t t A' := by rw [hA, hA', compTrans_mk, compTrans_mk]; exact hne
  have hlim : Tendsto (fun N : ℕ => 4 * D * c ^ (N + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).comp (tendsto_add_atTop_nat 1)).const_mul (4 * D)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 htA)))).exists
  obtain ⟨m, q, s, u, h3, h4, h5, j, h6⟩ := exists_iterate h hc hDm i N
  have hT := twisted_of_pair h2 h3 hD0 hD2 h5 h4 hpA hrA htA hN.le j
  have h7 := hT.equidistributes hb (f := f) ⟨finProdFinEquiv (finProdFinEquiv (i, i), j), ?_⟩ hf hf'
  · rwa [(comp_selfSimilar h2 h3).map_pt] at h7
  · rw [compWeight_mk, compWeight_mk, abs_mul, abs_mul, h6]
    have e : log (|r i| * |r i| * |r i| ^ (N + 1)) / log b = ((N + 3 : ℕ) : ℝ) * (log |r i| / log b) := by
      have : |r i| * |r i| * |r i| ^ (N + 1) = |r i| ^ (N + 3) := by ring
      rw [this, log_pow, mul_div_assoc]
    rw [e]
    exact hi.natCast_mul (by omega)

end NormalityBeyondPisot
