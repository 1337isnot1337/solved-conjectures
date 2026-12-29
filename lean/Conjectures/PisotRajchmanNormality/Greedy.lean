import Conjectures.PisotRajchmanNormality.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The greedy map and its renewal equation

`greedy b x = b x - ⌊b x⌋`. For a bounded test function `g` the numbers
`x n u = ∫_0^u g (T^n y) dy` satisfy a renewal equation along the orbit of `1`. We prove that
every bounded solution of this equation satisfies `x n u → u L` with an explicit `L`.
-/

open Filter Topology Finset

namespace PisotRajchmanNormality

/-- The greedy map `T_b x = b x - ⌊b x⌋`, on the whole real line. -/
noncomputable def greedy (b x : ℝ) : ℝ := b * x - ⌊b * x⌋

lemma greedy_eq_fract (b x : ℝ) : greedy b x = Int.fract (b * x) := rfl

lemma greedy_nonneg (b x : ℝ) : 0 ≤ greedy b x := Int.fract_nonneg _

lemma greedy_lt_one (b x : ℝ) : greedy b x < 1 := Int.fract_lt_one _

lemma greedy_mem (b x : ℝ) : greedy b x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨greedy_nonneg b x, (greedy_lt_one b x).le⟩

lemma floor_add_greedy (b x : ℝ) : (⌊b * x⌋ : ℝ) + greedy b x = b * x := by
  unfold greedy; ring

lemma iterate_greedy_mem (b : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (greedy b)^[n] u ∈ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => exact hu
  | succ n => rw [Function.iterate_succ_apply']; exact greedy_mem _ _

lemma iterate_greedy_mem' (b y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (greedy b)^[n] y ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']; exact ⟨greedy_nonneg _ _, greedy_lt_one _ _⟩

lemma one_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp

/-- The weight `b^{-j-1} ⌊b T^j u⌋` of the renewal equation. -/
noncomputable def wt (b u : ℝ) (j : ℕ) : ℝ := (b⁻¹) ^ (j + 1) * ⌊b * (greedy b)^[j] u⌋

section

variable {b : ℝ} (hb : 1 < b)
include hb

lemma wt_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) : 0 ≤ wt b u j := by
  have h1 := (iterate_greedy_mem b hu j).1
  have h2 : (0 : ℝ) ≤ ⌊b * (greedy b)^[j] u⌋ := by
    exact_mod_cast Int.floor_nonneg.2 (by positivity)
  have : 0 < b⁻¹ := by positivity
  unfold wt; positivity

lemma sum_wt (u : ℝ) (n : ℕ) :
    ∑ j ∈ range n, wt b u j = u - (b⁻¹) ^ n * (greedy b)^[n] u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, wt, Function.iterate_succ_apply']
    have h := floor_add_greedy b ((greedy b)^[n] u)
    have hb0 : b ≠ 0 := by positivity
    have : (⌊b * (greedy b)^[n] u⌋ : ℝ) = b * (greedy b)^[n] u - greedy b ((greedy b)^[n] u) := by
      linarith
    rw [this, pow_succ]
    field_simp
    ring

lemma pow_inv_tendsto : Tendsto (fun n : ℕ => (b⁻¹) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)

lemma summable_pow_inv : Summable (fun n : ℕ => (b⁻¹) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)

lemma hasSum_wt {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasSum (wt b u) u := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (wt_nonneg hb hu)]
  simp only [sum_wt hb]
  have : Tendsto (fun n : ℕ => (b⁻¹) ^ n * (greedy b)^[n] u) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (pow_inv_tendsto hb)
    · have := (iterate_greedy_mem b hu n).1; positivity
    · exact mul_le_of_le_one_right (by positivity) (iterate_greedy_mem b hu n).2
  simpa using tendsto_const_nhds (x := u) |>.sub this

/-- The normalising constant `∑_j b^{-j} T^j 1`. -/
noncomputable def mass (b : ℝ) : ℝ := ∑' j : ℕ, (b⁻¹) ^ j * (greedy b)^[j] 1

lemma summable_mass {f : ℕ → ℝ} {C : ℝ} (h : ∀ j, |f j| ≤ C) :
    Summable fun j : ℕ => (b⁻¹) ^ j * f j := by
  refine Summable.of_norm_bounded ((summable_pow_inv hb).mul_right C) fun j => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact h j

omit hb in
lemma abs_orbit_le (j : ℕ) : |(greedy b)^[j] 1| ≤ 1 := by
  have := iterate_greedy_mem b one_mem j
  rw [abs_of_nonneg this.1]; exact this.2

lemma one_le_mass : 1 ≤ mass b := by
  have := (summable_mass hb (abs_orbit_le)).sum_le_tsum (range 1) (fun j _ => by
    have := (iterate_greedy_mem b one_mem j).1; positivity)
  simpa [mass] using this

/-- Solutions of the renewal equation that belongs to the greedy map. -/
structure Renewal (b : ℝ) (x : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  step : ∀ n, ∀ u ∈ Set.Icc (0 : ℝ) 1,
    x (n + 1) u = b⁻¹ * (⌊b * u⌋ * x n 1 + x n (greedy b u))
  bound : ∀ n, ∀ u ∈ Set.Icc (0 : ℝ) 1, |x n u| ≤ C

variable {x : ℕ → ℝ → ℝ} {C : ℝ}

omit hb in
lemma Renewal.neg (h : Renewal b x C) : Renewal b (fun n u => -x n u) C :=
  ⟨fun n u hu => by rw [h.step n u hu]; ring, fun n u hu => by rw [abs_neg]; exact h.bound n u hu⟩

omit hb in
lemma Renewal.expand (h : Renewal b x C) (n : ℕ) : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    x n u = ∑ j ∈ range n, wt b u j * x (n - 1 - j) 1 + (b⁻¹) ^ n * x 0 ((greedy b)^[n] u) := by
  induction n with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    rw [h.step n u hu, ih _ (greedy_mem b u), sum_range_succ', mul_add, mul_add, mul_sum]
    have e : ∀ j ∈ range n, b⁻¹ * (wt b (greedy b u) j * x (n - 1 - j) 1)
        = wt b u (j + 1) * x (n + 1 - 1 - (j + 1)) 1 := by
      intro j _
      have : n - 1 - j = n + 1 - 1 - (j + 1) := by omega
      rw [this, wt, wt, Function.iterate_succ_apply, pow_succ _ (j + 1)]
      ring
    rw [sum_congr rfl e]
    simp only [wt, Function.iterate_succ_apply, Function.iterate_zero, id, Nat.sub_zero,
      Nat.add_sub_cancel, pow_succ]
    ring

lemma Renewal.tendsto (h : Renewal b x C) {F : Filter ℕ} (hF : F ≤ atTop) {y : ℕ → ℝ}
    (hy : ∀ j, Tendsto (fun n => x (n - 1 - j) 1) F (𝓝 (y j))) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => x n u) F (𝓝 (∑' j, wt b u j * y j)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.bound 0 1 one_mem)
  have h1 : Tendsto (fun n => ∑' j, if j < n then wt b u j * x (n - 1 - j) 1 else 0) F
      (𝓝 (∑' j, wt b u j * y j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => wt b u j * C)
      ((hasSum_wt hb hu).summable.mul_right C) (fun j => ?_) (Eventually.of_forall fun n j => ?_)
    · refine ((hy j).const_mul _).congr' ?_
      filter_upwards [hF (eventually_gt_atTop j)] with n hn
      rw [ite_eq_left hn]
    · split_ifs
      · rw [norm_mul, Real.norm_of_nonneg (wt_nonneg hb hu j)]
        exact mul_le_mul_of_nonneg_left (h.bound _ _ one_mem) (wt_nonneg hb hu j)
      · simpa using mul_nonneg (wt_nonneg hb hu j) hC
  have h2 : Tendsto (fun n => (b⁻¹) ^ n * x 0 ((greedy b)^[n] u)) F (𝓝 0) := by
    refine Tendsto.mono_left ?_ hF
    refine squeeze_zero_norm (a := fun n => (b⁻¹) ^ n * C) (fun n => ?_)
      (by simpa using (pow_inv_tendsto hb).mul_const C)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact h.bound _ _ (iterate_greedy_mem b hu n)
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [h.expand n u hu, tsum_eq_sum (s := range n)]
  · congr 1
    exact sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)
  · intro j hj
    exact ite_eq_right (fun hh => hj (Finset.mem_range.2 hh))

/-- The conserved quantity of the renewal equation. -/
lemma Renewal.conserved (h : Renewal b x C) (n : ℕ) :
    ∑' j : ℕ, (b⁻¹) ^ j * x n ((greedy b)^[j] 1) = ∑' j : ℕ, (b⁻¹) ^ j * x 0 ((greedy b)^[j] 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hs : Summable fun j : ℕ => (b⁻¹) ^ j * x n ((greedy b)^[j] 1) :=
      summable_mass hb (C := C) fun j => h.bound _ _ (iterate_greedy_mem b one_mem j)
    have e : ∀ j : ℕ, (b⁻¹) ^ j * x (n + 1) ((greedy b)^[j] 1)
        = wt b 1 j * x n 1 + (b⁻¹) ^ (j + 1) * x n ((greedy b)^[j + 1] 1) := by
      intro j
      rw [h.step n _ (iterate_greedy_mem b one_mem j), wt, Function.iterate_succ_apply']
      ring
    simp only [e]
    rw [((hasSum_wt hb one_mem).summable.mul_right _).tsum_add ((summable_nat_add_iff 1).2 hs),
      tsum_mul_right, (hasSum_wt hb one_mem).tsum_eq, hs.tsum_eq_zero_add]
    simp

lemma Renewal.cluster_le (h : Renewal b x C) {M : ℝ}
    (hM : MapClusterPt M atTop fun n => x n 1) :
    M * mass b ≤ ∑' j : ℕ, (b⁻¹) ^ j * x 0 ((greedy b)^[j] 1) := by
  -- pass to the largest cluster value
  set Λ : Set ℝ := {y | MapClusterPt y atTop fun n => x n 1}
  have hsub : ∀ y ∈ Λ, y ∈ Set.Icc (-C) C := fun y hy =>
    isClosed_Icc.mem_of_mapClusterPt hy
      (Eventually.of_forall fun n => abs_le.1 (h.bound n 1 one_mem))
  have hcomp : IsCompact Λ :=
    isCompact_Icc.of_isClosed_subset isClosed_setOfPred_clusterPt hsub
  obtain ⟨M', hM', hmax⟩ := hcomp.exists_isGreatest ⟨M, hM⟩
  have hM0 : M ≤ M' := hmax hM
  have hmass := one_le_mass hb
  refine (mul_le_mul_of_nonneg_right hM0 (by linarith)).trans (le_of_eq ?_)
  obtain ⟨U, hU, hUM⟩ := mapClusterPt_iff_ultrafilter.1 hM'
  -- limits of all shifts
  have hsh : ∀ i : ℕ, Tendsto (fun n : ℕ => n - i) (U : Filter ℕ) atTop := fun i =>
    (tendsto_sub_atTop_nat i).mono_left hU
  have hex : ∀ i : ℕ, ∃ y ≤ M', Tendsto (fun n => x (n - i) 1) U (𝓝 y) := by
    intro i
    have hle : (U.map (fun n => x (n - i) 1) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
      rw [le_principal_iff]
      exact mem_map.2 (univ_mem' fun n => abs_le.1 (h.bound _ 1 one_mem))
    obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds _ hle
    have hy' : Tendsto (fun n => x (n - i) 1) U (𝓝 y) := hy
    refine ⟨y, hmax ?_, hy'⟩
    exact mapClusterPt_iff_ultrafilter.2 ⟨U.map (fun n => n - i), hsh i, hy'⟩
  choose y hyM hy using hex
  have hrec : ∀ i, y i = ∑' j, wt b 1 j * y (i + 1 + j) := by
    intro i
    refine tendsto_nhds_unique (hy i) ?_
    have := h.tendsto hb (F := (U : Filter ℕ).map (fun n => n - i)) (hsh i)
      (y := fun j => y (i + 1 + j)) (fun j => ?_) one_mem
    · exact this
    · rw [tendsto_map'_iff]
      refine (hy (i + 1 + j)).congr fun n => ?_
      simp only [Function.comp]
      congr 1; omega
  have hall : ∀ i, y i = M' := by
    intro i
    induction i with
    | zero => exact tendsto_nhds_unique (hy 0) (by simpa using hUM)
    | succ i ih =>
      have hw := hasSum_wt hb one_mem
      have hyb : ∀ j, |y j| ≤ C := fun j =>
        le_of_tendsto (hy j).abs (Eventually.of_forall fun n => h.bound _ 1 one_mem)
      have hs2 : Summable fun j => wt b 1 j * y (i + 1 + j) :=
        Summable.of_norm_bounded (hw.summable.mul_right C) fun j => by
          rw [norm_mul, Real.norm_of_nonneg (wt_nonneg hb one_mem j)]
          exact mul_le_mul_of_nonneg_left (hyb _) (wt_nonneg hb one_mem j)
      have h0 : HasSum (fun j => wt b 1 j * (M' - y (i + 1 + j))) 0 := by
        have := (hw.mul_right M').sub hs2.hasSum
        rw [← hrec i, ih, one_mul, sub_self] at this
        simpa only [mul_sub] using this
      have h1 := (hasSum_zero_iff_of_nonneg (fun j =>
        mul_nonneg (wt_nonneg hb one_mem j) (sub_nonneg.2 (hyM _)))).1 h0
      have h2 := congrFun h1 0
      simp only [Pi.zero_apply, add_zero] at h2
      have h3 : 0 < wt b 1 0 := by
        have : (1 : ℤ) ≤ ⌊b * 1⌋ := Int.le_floor.2 (by push_cast; linarith)
        have : (1 : ℝ) ≤ ⌊b * 1⌋ := by exact_mod_cast this
        simp only [wt, Function.iterate_zero, id]
        positivity
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact absurd h4 h3.ne'
      · linarith
  have hlim : ∀ u ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => x n u) U (𝓝 (u * M')) := by
    intro u hu
    have := h.tendsto hb hU (y := fun _ => M') (fun j => ?_) hu
    · rwa [tsum_mul_right, (hasSum_wt hb hu).tsum_eq] at this
    · have := hy (1 + j)
      rw [hall] at this
      exact this.congr fun n => by rw [Nat.sub_sub]
  have h5 : Tendsto (fun n => ∑' j : ℕ, (b⁻¹) ^ j * x n ((greedy b)^[j] 1)) U
      (𝓝 (∑' j : ℕ, (b⁻¹) ^ j * ((greedy b)^[j] 1 * M'))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => (b⁻¹) ^ j * C)
      ((summable_pow_inv hb).mul_right C) (fun j => ?_) (Eventually.of_forall fun n j => ?_)
    · exact (hlim _ (iterate_greedy_mem b one_mem j)).const_mul _
    · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact h.bound _ _ (iterate_greedy_mem b one_mem j)
  simp only [h.conserved hb] at h5
  rw [tendsto_nhds_unique tendsto_const_nhds h5, mass, mul_comm, ← tsum_mul_right]
  exact tsum_congr fun j => by ring

/-- Convergence of the solutions of the renewal equation. -/
theorem Renewal.limit (h : Renewal b x C) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => x n u) atTop
      (𝓝 (u * ((∑' j : ℕ, (b⁻¹) ^ j * x 0 ((greedy b)^[j] 1)) / mass b))) := by
  have hm : 0 < mass b := lt_of_lt_of_le one_pos (one_le_mass hb)
  have h1 : Tendsto (fun n => x n 1) atTop
      (𝓝 ((∑' j : ℕ, (b⁻¹) ^ j * x 0 ((greedy b)^[j] 1)) / mass b)) := by
    rw [tendsto_iff_ultrafilter]
    intro U hU
    have hle : (U.map (fun n => x n 1) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
      rw [le_principal_iff]
      exact mem_map.2 (univ_mem' fun n => abs_le.1 (h.bound _ 1 one_mem))
    obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds _ hle
    have hy' : Tendsto (fun n => x n 1) U (𝓝 y) := hy
    have e1 := h.cluster_le hb (mapClusterPt_iff_ultrafilter.2 ⟨U, hU, hy'⟩)
    have e2 := h.neg.cluster_le hb (mapClusterPt_iff_ultrafilter.2 ⟨U, hU, hy'.neg⟩)
    simp only [mul_neg, tsum_neg] at e2
    have : y = (∑' j : ℕ, (b⁻¹) ^ j * x 0 ((greedy b)^[j] 1)) / mass b := by
      rw [eq_div_iff hm.ne']; linarith
    rwa [← this]
  have := h.tendsto hb le_rfl (fun j => h1.comp
    ((tendsto_sub_atTop_nat j).comp (tendsto_sub_atTop_nat 1))) hu
  rwa [tsum_mul_right, (hasSum_wt hb hu).tsum_eq] at this

end

end PisotRajchmanNormality
