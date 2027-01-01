import Conjectures.PartialCubeProfiles.Exit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Poisson.Basic

/-! # The local law: a Poisson process of walks -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The numbers of visits of the walk from `x` to the sites of `K`, over all times. -/
noncomputable def vcnt (K : Finset (Site d)) (x : Site d) (ω : Steps d) (u : K) : ℕ := {j : ℕ | x + pos ω j = (u : Site d)}.ncard

lemma vcnt_meas (K : Finset (Site d)) (x : Site d) : Measurable (vcnt K x) := by
  refine measurable_pi_iff.2 fun u => ?_
  have h1 : ∀ j : ℕ, MeasurableSet {ω : Steps d | x + pos ω j = (u : Site d)} := fun j => ((dep_pos (k := j) le_rfl).comp fun y => x + y = (u : Site d)).measurableSet
  have h2 : Measurable fun ω : Steps d => ∑' j : ℕ, {ω : Steps d | x + pos ω j = (u : Site d)}.indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    Measurable.tsum fun j => measurable_const.indicator (h1 j)
  have e : (fun ω => vcnt K x ω u) = fun ω => ⌊(∑' j : ℕ, {ω : Steps d | x + pos ω j = (u : Site d)}.indicator (fun _ => (1 : ℝ≥0∞)) ω).toReal⌋₊ := by
    funext ω
    have e1 : ∑' j : ℕ, {ω : Steps d | x + pos ω j = (u : Site d)}.indicator (fun _ => (1 : ℝ≥0∞)) ω = ({j : ℕ | x + pos ω j = (u : Site d)}.encard : ℝ≥0∞) := by
      rw [← ENNReal.tsum_set_one, tsum_subtype {j : ℕ | x + pos ω j = (u : Site d)} fun _ => (1 : ℝ≥0∞)]; rfl
    rw [e1, vcnt, Set.ncard]
    cases h : ({j : ℕ | x + pos ω j = (u : Site d)}.encard) with
    | top => simp
    | coe n => simp
  rw [e]; exact Nat.measurable_floor.comp h2.ennreal_toReal

/-- Almost surely every site is visited finitely often. -/
lemma fin_visits (hd : 3 ≤ d) (x u : Site d) : ∀ᵐ ω ∂(W d), {j : ℕ | x + pos ω j = (u : Site d)}.Finite := by
  filter_upwards [bc (Gr_summable hd x u)] with ω hω
  obtain ⟨n, hn⟩ := eventually_atTop.1 hω
  exact (Finset.range n).finite_toSet.subset fun j hj => by
    by_contra hcon
    exact hn j (by simpa using hcon) hj

/-- The generating function of the visits is the product of the factors along the path. -/
lemma gen_visits (hd : 3 ≤ d) {w : Site d → ℝ} {K : Finset (Site d)} (h : IsPat w K) (x : Site d) :
    ∀ᵐ ω ∂(W d), ∏ u : K, w u ^ vcnt K x ω u = allW w x ω := by
  have h1 : ∀ᵐ ω ∂(W d), ∀ u : K, {j : ℕ | x + pos ω j = (u : Site d)}.Finite := ae_all_iff.2 fun u => fin_visits hd x u
  filter_upwards [h1] with ω hω
  classical
  have h2 : {j : ℕ | x + pos ω j ∈ K}.Finite := by
    refine (Set.finite_iUnion hω).subset fun j hj => mem_iUnion.2 ⟨⟨_, hj⟩, rfl⟩
  obtain ⟨n, hn⟩ := h2.bddAbove
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (h.allW_lim x ω)
  filter_upwards [eventually_gt_atTop n] with ℓ hℓ
  have e1 : ∀ u : K, vcnt K x ω u = ((Finset.range ℓ).filter fun j => x + pos ω j = u).card := fun u => by
    rw [vcnt, ← ncard_coe_finset]; congr 1; ext j
    simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    exact ⟨fun hj => ⟨(hn (show x + pos ω j ∈ K by rw [hj]; exact u.2)).trans_lt hℓ, hj⟩, fun hj => hj.2⟩
  have e2 : ∏ t ∈ Finset.range ℓ, w (x + pos ω t) = ∏ t ∈ (Finset.range ℓ).filter (fun t => x + pos ω t ∈ K), w (x + pos ω t) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs with hK
    · rfl
    · exact h.off _ hK
  rw [e2, ← Finset.prod_fiberwise_of_maps_to (s := (Finset.range ℓ).filter fun t => x + pos ω t ∈ K) (t := K) (g := fun t => x + pos ω t)
    fun t ht => (Finset.mem_filter.1 ht).2, ← Finset.prod_coe_sort K]
  refine Finset.prod_congr rfl fun u _ => ?_
  have e3 : ((Finset.range ℓ).filter fun t => x + pos ω t ∈ K).filter (fun t => x + pos ω t = u) = (Finset.range ℓ).filter fun j => x + pos ω j = u := by
    ext t; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [h.2]; exact u.2⟩, h.2⟩⟩
  rw [e3, e1 u, Finset.prod_congr rfl (g := fun _ => w u) fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.prod_const]

/-- **The local law of a pattern** on a set `K` containing its support. -/
theorem local_law_on (hd : 3 ≤ d) (V : Pat d) {K : Finset (Site d)} (hK : V.support ⊆ K) :
    ∑ x ∈ K, eqK K x * ∫ ω, (1 - allW (wt V) x ω) ∂(W d) = cap V := by
  simp only [(wt_pat V).exit hd, Finset.mul_sum]
  rw [Finset.sum_comm, cap, capW]
  refine Finset.sum_congr rfl fun u hu => ?_
  calc _ = (1 - wt V u) * futInf (wt V) u * ∑ x ∈ K, eqK K x * Gr x u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [last_exit hd K (hK hu), mul_one]

/-- The intensity of the local law: the visits to `K` of a walk from `x ∈ K` have the weight `e_K(x)`. -/
noncomputable def wlk (K : Finset (Site d)) : Measure (K → ℕ) := ∑ x ∈ K, ENNReal.ofReal (eqK K x) • (W d).map (vcnt K x)

instance (K : Finset (Site d)) : IsFiniteMeasure (wlk K) := ⟨by
  have h : ∀ x, IsProbabilityMeasure ((W d).map (vcnt K x)) := fun x => (Measure.isProbabilityMeasure_map_iff (vcnt_meas K x).aemeasurable).2 inferInstance
  rw [wlk, Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 fun x _ => ?_
  rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩

/-- **The visits to `K` of random interlacements at level `w`**: the sum of the visits of independent walks whose number is
Poisson distributed and whose intensity is `w` times `wlk K`. The number of walks is `n` with the density `e^(-w m) w^n / n!` with respect
to the `n`-th power of `wlk K`, where `m` is the total mass of `wlk K`. -/
noncomputable def ilc (K : Finset (Site d)) (w : ℝ) : Measure (K → ℕ) :=
  ENNReal.ofReal (Real.exp (-(w * (wlk K).real univ))) •
    Measure.sum fun n : ℕ => ENNReal.ofReal (w ^ n / n.factorial) • (Measure.pi fun _ : Fin n => wlk K).map fun N => ∑ i, N i

/-- The integral of a multiplicative function of the counts. -/
lemma ilc_integral (K : Finset (Site d)) {w : ℝ} (hw : 0 ≤ w) {F : (K → ℕ) → ℝ} (h0 : ∀ N, 0 ≤ F N) (h1 : ∀ N, F N ≤ 1) (hF0 : F 0 = 1)
    (hF : ∀ N N', F (N + N') = F N * F N') : ∫ N, F N ∂(ilc K w) = Real.exp (-(w * ∫ N, (1 - F N) ∂(wlk K))) := by
  have hm : Measurable F := Measurable.of_discrete
  have hsum : ∀ (n : ℕ) (N : Fin n → K → ℕ), F (∑ i, N i) = ∏ i, F (N i) := fun n N => by
    induction n with
    | zero => simp [hF0]
    | succ n ih => rw [Fin.sum_univ_succ, hF, ih, Fin.prod_univ_succ]
  set μ := wlk K
  set I := ∫ N, F N ∂μ
  have hi : Integrable F μ := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun N => by rw [Real.norm_of_nonneg (h0 N)]; exact h1 N)
  have hI0 : 0 ≤ I := integral_nonneg h0
  let ν : ℕ → Measure (K → ℕ) := fun n => (Measure.pi fun _ : Fin n => μ).map fun N => ∑ i, N i
  have hsm : ∀ n : ℕ, Measurable fun N : Fin n → K → ℕ => ∑ i, N i := fun n => Measurable.of_discrete
  have e1 : ∀ n, ∫ N, F N ∂(ν n) = I ^ n := fun n => by
    simp only [ν]
    rw [integral_map (hsm n).aemeasurable hm.aestronglyMeasurable]
    simp only [hsum]
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
  have hνf : ∀ n, IsFiniteMeasure (ν n) := fun n => by simp only [ν]; infer_instance
  have hiν : ∀ n, Integrable F (ν n) := fun n => (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun N => by rw [Real.norm_of_nonneg (h0 N)]; exact h1 N)
  have hs : HasSum (fun n : ℕ => w ^ n / n.factorial * I ^ n) (Real.exp (w * I)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (w * I)
    rw [← Real.exp_eq_exp_ℝ] at this
    refine this.congr_fun fun n => ?_
    rw [mul_pow]; ring
  have hl : ∫⁻ N, ENNReal.ofReal (F N) ∂(Measure.sum fun n : ℕ => ENNReal.ofReal (w ^ n / n.factorial) • ν n) = ENNReal.ofReal (Real.exp (w * I)) := by
    rw [lintegral_sum_measure, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
    refine tsum_congr fun n => ?_
    rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal (hiν n) (ae_of_all _ h0), e1, ENNReal.ofReal_mul (by positivity)]
  have e2 : ∫ N, F N ∂(Measure.sum fun n : ℕ => ENNReal.ofReal (w ^ n / n.factorial) • ν n) = Real.exp (w * I) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable, hl, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [ilc, integral_smul_measure, e2, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add, integral_sub (integrable_const _) hi, integral_const, smul_eq_mul, mul_one]
  congr 1; ring

lemma ilc_prob (K : Finset (Site d)) {w : ℝ} (hw : 0 ≤ w) : IsProbabilityMeasure (ilc K w) := by
  have h := ilc_integral K hw (F := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) rfl (fun _ _ => (one_mul 1).symm)
  simp only [sub_self, integral_zero, mul_zero, neg_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h
  exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact h⟩

/-- **The Laplace transform of the local law** is `e^(-w c(V))`. -/
theorem ilc_laplace (hd : 3 ≤ d) (V : Pat d) {K : Finset (Site d)} (hK : V.support ⊆ K) {w : ℝ} (hw : 0 ≤ w) :
    ∫ N, ∏ u : K, wt V u ^ N u ∂(ilc K w) = Real.exp (-(w * cap V)) := by
  have hp : IsPat (wt V) K := ⟨(wt_pat V).nonneg, (wt_pat V).le_one, fun u hu => (wt_pat V).off u fun h => hu (hK h)⟩
  have h0 : ∀ N : K → ℕ, 0 ≤ ∏ u : K, wt V u ^ N u := fun N => Finset.prod_nonneg fun u _ => pow_nonneg (hp.nonneg _) _
  have h1 : ∀ N : K → ℕ, ∏ u : K, wt V u ^ N u ≤ 1 := fun N => Finset.prod_le_one₀ (fun u _ => pow_nonneg (hp.nonneg _) _) fun u _ => pow_le_one₀ (hp.nonneg _) (hp.le_one _)
  have hm : Measurable fun N : K → ℕ => ∏ u : K, wt V u ^ N u := Measurable.of_discrete
  rw [ilc_integral K hw h0 h1 (by simp) fun N N' => by simp only [Pi.add_apply, pow_add]; exact Finset.prod_mul_distrib]
  congr 3
  rw [wlk, integral_finsetSum_measure fun x _ => ?_, ← local_law_on hd V hK]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_map (vcnt_meas K x).aemeasurable (f := fun N : K → ℕ => 1 - ∏ u : K, wt V u ^ N u) Measurable.of_discrete.aestronglyMeasurable, ENNReal.toReal_ofReal (show 0 ≤ eqK K x from Pr_nonneg _), smul_eq_mul]
    congr 1
    exact integral_congr_ae ((gen_visits hd hp x).mono fun ω hω => congrArg (fun t : ℝ => 1 - t) hω)
  · have : IsProbabilityMeasure ((W d).map (vcnt K x)) := (Measure.isProbabilityMeasure_map_iff (vcnt_meas K x).aemeasurable).2 inferInstance
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_const (1 : ℝ)).mono' (measurable_const.sub hm).aestronglyMeasurable (ae_of_all _ fun N => ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 N, h1 N]

end PartialCubeProfiles
