import Conjectures.PartialCubeProfiles.Cov
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Last exits and the constants of the patterns -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The expected number of visits to `u`, starting at `x`. -/
noncomputable def Gr (x u : Site d) : ℝ := ∑' i : ℕ, Pr {ω | x + pos ω i = u}

lemma Gr_summable (hd : 3 ≤ d) (x u : Site d) : Summable fun i : ℕ => Pr {ω | x + pos ω i = u} := by
  obtain ⟨C, hC, h⟩ := ball_count (d := d) hd
  obtain ⟨ρ, h1, h2⟩ := (h.and (eventually_ge_atTop ‖emb (u - x)‖)).exists
  refine summable_of_sum_range_le (c := C * ρ ^ 2) (fun _ => Pr_nonneg _) fun n => (Finset.sum_le_sum fun i _ => Pr_mono ?_).trans (h1 n)
  intro ω hω
  have : pos ω i = u - x := by rw [← show x + pos ω i = u from hω]; abel
  change ‖emb (pos ω i)‖ ≤ ρ
  rw [this]; exact h2

lemma Gr_symm (x u : Site d) : Gr x u = Gr u x := by
  refine tsum_congr fun i => ?_
  have hm : MeasurableSet {ω : Steps d | u + pos ω i = x} := ((dep_pos (k := i) le_rfl).comp fun y => u + y = x).measurableSet
  rw [← Pr_rev i hm]
  congr 1; ext ω
  simp only [mem_ofPred_eq, mem_preimage, pos_rev le_rfl, Nat.sub_self, pos_zero, zero_sub]
  constructor
  · rintro rfl; abel
  · rintro rfl; abel

variable {w : Site d → ℝ} {K : Finset (Site d)}

/-- The product of the factors along the whole path from `x`, the start included. -/
noncomputable def allW (w : Site d → ℝ) (x : Site d) (ω : Steps d) : ℝ := ⨅ ℓ, ∏ t ∈ Finset.range ℓ, w (x + pos ω t)

omit [NeZero d] in
lemma IsPat.allW_lim (h : IsPat w K) (x : Site d) (ω : Steps d) :
    Tendsto (fun ℓ => ∏ t ∈ Finset.range ℓ, w (x + pos ω t)) atTop (𝓝 (allW w x ω)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => by
    rw [Finset.prod_range_succ]; exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => h.nonneg _) (h.le_one _))
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Finset.prod_nonneg fun _ _ => h.nonneg _⟩

/-- The mean of one minus the product of all factors, by the last effective visit. -/
theorem IsPat.exit (hd : 3 ≤ d) (h : IsPat w K) (x : Site d) :
    ∫ ω, (1 - allW w x ω) ∂(W d) = ∑ u ∈ K, (1 - w u) * futInf w u * Gr x u := by
  have e1 : ∀ ℓ : ℕ, ∫ ω, (1 - ∏ t ∈ Finset.range ℓ, w (x + pos ω t)) ∂(W d) =
      ∑ u ∈ K, ∑' i : ℕ, if i ∈ Finset.range ℓ then (1 - w u) * fut w (ℓ - 1 - i) u * Pr {ω | x + pos ω i = u} else 0 := fun ℓ => by
    have := h.expected_trace ℓ {0} (ψ := fun z => if z = 0 then 1 else 0) (fun z hz => by simpa using hz) x
    simp only [Finset.sum_singleton, ite_true, one_mul, prodW, sub_zero] at this
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tsum_eq_sum (s := Finset.range ℓ) fun i hi => by simp only [hi, ite_false]]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    congr 1
    have hm : MeasurableSet {ω : Steps d | x + pos ω i = u} := ((dep_pos (k := i) le_rfl).comp fun y => x + y = u).measurableSet
    rw [Pr_eq_integral hm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    by_cases hx : x + pos ω i = u
    · rw [indicator_of_mem (show ω ∈ {ω : Steps d | x + pos ω i = u} from hx), ite_eq_left (by rw [hx, sub_self])]
    · rw [indicator_of_notMem (show ω ∉ {ω : Steps d | x + pos ω i = u} from hx), ite_eq_right (fun h' => hx (sub_eq_zero.1 h'))]
  have l1 : Tendsto (fun ℓ : ℕ => ∫ ω, (1 - ∏ t ∈ Finset.range ℓ, w (x + pos ω t)) ∂(W d)) atTop (𝓝 (∫ ω, (1 - allW w x ω) ∂(W d))) := by
    have hp0 : ∀ ℓ ω, 0 ≤ ∏ t ∈ Finset.range ℓ, w (x + pos (d := d) ω t) := fun ℓ ω => Finset.prod_nonneg fun _ _ => h.nonneg _
    have hp1 : ∀ ℓ ω, ∏ t ∈ Finset.range ℓ, w (x + pos (d := d) ω t) ≤ 1 := fun ℓ ω => Finset.prod_le_one₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_one _
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun ℓ => ?_) (integrable_const _) (fun ℓ => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => (h.allW_lim x ω).const_sub 1)
    · have : Dep ℓ fun ω : Steps d => 1 - ∏ t ∈ Finset.range ℓ, w (x + pos ω t) :=
        (Dep.prod (f := fun t ω => w (x + pos ω t)) fun t ht => (dep_pos (Finset.mem_range.1 ht).le).comp fun y => w (x + y)).comp fun t => 1 - t
      exact this.integrable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp0 ℓ ω, hp1 ℓ ω]
  simp only [e1] at l1
  refine tendsto_nhds_unique l1 (tendsto_finsetSum _ fun u _ => ?_)
  rw [Gr, ← tsum_mul_left]
  have hw0 := h.nonneg u
  have hw1 := h.le_one u
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => Pr {ω | x + pos ω i = u}) (Gr_summable hd x u) (fun i => ?_) (Eventually.of_forall fun ℓ i => ?_)
  · have h2 : Tendsto (fun ℓ : ℕ => ℓ - 1 - i) atTop atTop := (tendsto_sub_atTop_nat i).comp (tendsto_sub_atTop_nat 1)
    refine ((((h.tendsto_fut u).comp h2).const_mul (1 - w u)).mul_const (Pr {ω | x + pos ω i = u})).congr' ?_
    filter_upwards [eventually_gt_atTop i] with ℓ hℓ
    simp only [Finset.mem_range, hℓ, ite_true, Function.comp]
  · split_ifs
    · have a1 := h.fut_nonneg (ℓ - 1 - i) u
      have a2 := h.fut_le_one (ℓ - 1 - i) u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) a1) (Pr_nonneg _))]
      exact mul_le_of_le_one_left (Pr_nonneg _) ((mul_le_of_le_one_left a1 (by linarith)).trans a2)
    · rw [norm_zero]; exact Pr_nonneg _

/-- The mean of the product of the factors at all later times. -/
lemma IsPat.futInf_eq (h : IsPat w K) (u : Site d) : futInf w u = ∫ ω, ⨅ k, ∏ j ∈ Finset.range k, w (u + pos ω (j + 1)) ∂(W d) := by
  refine tendsto_nhds_unique (h.tendsto_fut u) ?_
  have hp0 : ∀ ℓ ω, 0 ≤ ∏ t ∈ Finset.range ℓ, w (u + pos (d := d) ω (t + 1)) := fun ℓ ω => Finset.prod_nonneg fun _ _ => h.nonneg _
  have hp1 : ∀ ℓ ω, ∏ t ∈ Finset.range ℓ, w (u + pos (d := d) ω (t + 1)) ≤ 1 := fun ℓ ω => Finset.prod_le_one₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_one _
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun ℓ => (dep_fut w ℓ u).integrable.aestronglyMeasurable) (integrable_const _)
    (fun ℓ => ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hp0 ℓ ω)]; exact hp1 ℓ ω) (ae_of_all _ fun ω => ?_)
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => by
    rw [Finset.prod_range_succ]; exact mul_le_of_le_one_right (hp0 k ω) (h.le_one _)) ⟨0, by rintro _ ⟨k, rfl⟩; exact hp0 k ω⟩

/-- The constant `c(V) = ∑_u (1 - e^{-V(u)}) E_u exp(-∑_{j ≥ 1} V(S_j))`. -/
theorem cap_eq (V : Pat d) :
    cap V = ∑ u ∈ V.support, (1 - wt V u) * ∫ ω, ⨅ k, ∏ j ∈ Finset.range k, wt V (u + pos ω (j + 1)) ∂(W d) :=
  Finset.sum_congr rfl fun u _ => by rw [(wt_pat V).futInf_eq u]

/-- The factors of the set `K`: zero on `K` and one elsewhere. -/
def offW (K : Finset (Site d)) (u : Site d) : ℝ := if u ∈ K then 0 else 1

omit [NeZero d] in
lemma offW_pat (K : Finset (Site d)) : IsPat (offW K) K :=
  ⟨fun u => by rw [offW]; split_ifs <;> norm_num, fun u => by rw [offW]; split_ifs <;> norm_num, fun u hu => by simp [offW, hu]⟩

/-- The probability from `u` of no later visit to `K`. -/
noncomputable def eqK (K : Finset (Site d)) (u : Site d) : ℝ := Pr {ω | ∀ j, 1 ≤ j → u + pos ω j ∉ K}

lemma eqK_eq (K : Finset (Site d)) (u : Site d) : eqK K u = futInf (offW K) u := by
  have hm : MeasurableSet {ω : Steps d | ∀ j, 1 ≤ j → u + pos ω j ∉ K} := by
    have : {ω : Steps d | ∀ j, 1 ≤ j → u + pos ω j ∉ K} = ⋂ j : ℕ, {ω | u + pos ω (j + 1) ∉ K} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j => h (j + 1) (by omega), fun h j hj => by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact h k⟩
    rw [this]
    exact MeasurableSet.iInter fun j => ((dep_pos (k := j + 1) le_rfl).comp fun y => u + y ∉ K).measurableSet
  rw [eqK, Pr_eq_integral hm, (offW_pat K).futInf_eq u]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  beta_reduce
  have hp0 : ∀ k, 0 ≤ ∏ j ∈ Finset.range k, offW K (u + pos ω (j + 1)) := fun k => Finset.prod_nonneg fun _ _ => (offW_pat K).nonneg _
  by_cases h : ∀ j, 1 ≤ j → u + pos ω j ∉ K
  · rw [indicator_of_mem (show ω ∈ {ω : Steps d | ∀ j, 1 ≤ j → u + pos ω j ∉ K} from h)]
    have : ∀ k, ∏ j ∈ Finset.range k, offW K (u + pos ω (j + 1)) = 1 := fun k =>
      Finset.prod_eq_one fun j _ => (offW_pat K).off _ (h (j + 1) (by omega))
    simp only [this, ciInf_const]
  · rw [indicator_of_notMem (show ω ∉ {ω : Steps d | ∀ j, 1 ≤ j → u + pos ω j ∉ K} from h)]
    push Not at h
    obtain ⟨j, hj, hjK⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    refine le_antisymm (le_ciInf hp0) (ciInf_le_of_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hp0 k⟩ (k + 1) (le_of_eq ?_))
    exact Finset.prod_eq_zero (Finset.self_mem_range_succ k) (by simp [offW, hjK])

/-- **The last exit decomposition.** -/
theorem last_exit (hd : 3 ≤ d) (K : Finset (Site d)) {u : Site d} (hu : u ∈ K) : ∑ x ∈ K, eqK K x * Gr x u = 1 := by
  have h := (offW_pat K).exit hd u
  have e : ∀ ω : Steps d, allW (offW K) u ω = 0 := fun ω => by
    have hp0 : ∀ k, 0 ≤ ∏ j ∈ Finset.range k, offW K (u + pos ω j) := fun k => Finset.prod_nonneg fun _ _ => (offW_pat K).nonneg _
    refine le_antisymm (ciInf_le_of_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hp0 k⟩ 1 (le_of_eq ?_)) (le_ciInf hp0)
    simp [offW, hu]
  simp only [e, sub_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [eqK_eq, Gr_symm x u]; simp [offW, hx]

/-- **The local law of a pattern.** Starting from the sites `x` of the support with the weights `e_K(x)`, the walk gives
`1 - exp(-∑_{j ≥ 0} V(S_j))` the total mean `c(V)`. -/
theorem local_law (hd : 3 ≤ d) (V : Pat d) :
    ∑ x ∈ V.support, eqK V.support x * ∫ ω, (1 - allW (wt V) x ω) ∂(W d) = cap V := by
  simp only [(wt_pat V).exit hd, Finset.mul_sum]
  rw [Finset.sum_comm, cap, capW]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := last_exit hd V.support hu
  calc _ = (1 - wt V u) * futInf (wt V) u * ∑ x ∈ V.support, eqK V.support x * Gr x u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [this, mul_one]

/-- The expected number of visits to the origin. -/
noncomputable def gg (d : ℕ) [NeZero d] : ℝ := Gr (0 : Site d) 0

omit [NeZero d] in
lemma star_support : (star d).support = {0} := by simp [star, Finsupp.support_single]

omit [NeZero d] in
lemma wt_star (u : Site d) : wt (star d) u = offW {0} u := by
  rw [wt, star, Finsupp.single_apply, offW]
  by_cases h : u = 0
  · subst h; simp [ex]
  · rw [ite_eq_right (Ne.symm h), ex_zero, ite_eq_right (by simpa using h)]

/-- The constant of a single visit is the probability of no return. -/
lemma ks_eq : ks d = Pr {ω : Steps d | ∀ j, 1 ≤ j → pos ω j ≠ 0} := by
  have h1 := eqK_eq ({0} : Finset (Site d)) 0
  have e : (wt (star d)) = offW {0} := funext wt_star
  rw [ks, cap, capW, star_support, Finset.sum_singleton, e, ← h1, eqK]
  simp [offW]

/-- **Renewal:** `c({0}, ∞) = 1/g`. -/
theorem ks_mul_gg (hd : 3 ≤ d) : ks d * gg d = 1 := by
  have h := last_exit hd ({0} : Finset (Site d)) (Finset.mem_singleton_self 0)
  rw [Finset.sum_singleton] at h
  rw [ks_eq, gg, ← h, eqK]; simp

lemma ks_pos (hd : 3 ≤ d) : 0 < ks d := lt_of_le_of_ne ks_nonneg fun h => by
  have := ks_mul_gg (d := d) hd; rw [← h, zero_mul] at this; exact zero_ne_one this

end PartialCubeProfiles
