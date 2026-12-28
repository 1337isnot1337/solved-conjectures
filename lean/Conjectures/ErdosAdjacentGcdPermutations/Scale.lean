import Conjectures.ErdosAdjacentGcdPermutations.Density
import Mathlib.Algebra.BigOperators.Field

/-!
# Limit of the cost of a scaled partition

If the blocks of a partition are the rough multiples of blocks of smooth numbers, then the cost of
the blocks in a set of rough parts of density `κ` is asymptotic to `κ * mass * u`, where `mass` is
the sum of `w s / lab s` over the smooth numbers `s`.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology

open Classical in
/-- The number of rough numbers up to `x` with property `p`. -/
noncomputable def cntR (j : ℕ) (p : ℕ → Prop) (x : ℕ) : ℕ :=
  #((Icc 1 x).filter fun r => Rough j r ∧ p r)

lemma Dens.exists_bound {j : ℕ} {p : ℕ → Prop} {κ : ℝ} (h : Dens j p κ) :
    ∃ K : ℝ, ∀ x : ℕ, |(cntR j p x : ℝ) - κ * x| ≤ K := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun x => by
    unfold cntR
    convert hK x⟩

lemma cntR_le (j : ℕ) (p : ℕ → Prop) (x : ℕ) : cntR j p x ≤ x := by
  classical
  unfold cntR
  refine (card_filter_le _ _).trans ?_
  simp

namespace Part

/-- The partition is invariant under multiplication by rough numbers, blocks have a constant rough
part, and entries are at most `M` times their label. -/
structure Scaled (P : Part) (j M : ℕ) : Prop where
  rp_nxt : ∀ n, P.nxt n ≠ 0 → rp j (P.nxt n) = rp j n
  nxt_mul : ∀ r s, Rough j r → 0 < s → P.nxt (r * s) = r * P.nxt s
  lab_mul : ∀ r s, Rough j r → 0 < s → P.lab (r * s) = r * P.lab s
  bound : ∀ n, 0 < n → n ≤ M * P.lab n

open Classical in
/-- The cost through `u` of the entries with property `A`. -/
noncomputable def cst (P : Part) (A : ℕ → Prop) (u : ℕ) : ℕ :=
  ∑ n ∈ (P.low u).filter A, P.w n

/-- The sum of `w s / lab s` over the smooth numbers. -/
noncomputable def mass (P : Part) (j : ℕ) : ℝ :=
  ∑' s, Set.indicator {s | Smooth j s} (fun s => (P.w s : ℝ) / P.lab s) s

variable {P : Part} {j M : ℕ}

lemma Scaled.lab_pos (h : P.Scaled j M) {n : ℕ} (hn : 0 < n) : 0 < P.lab n := by
  have := h.bound n hn
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0] at this
  omega

/-- A partition scaled at level `j` is scaled at every higher level. -/
lemma Scaled.mono (h : P.Scaled j M) {j' : ℕ} (hj : j ≤ j') : P.Scaled j' M where
  rp_nxt n hn := by
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h'
      · exact absurd P.zero hn
      · exact h'
    rw [← rp_rp hj (Nat.pos_of_ne_zero hn), h.rp_nxt n hn, rp_rp hj hn0]
  nxt_mul r s hr hs := h.nxt_mul r s (hr.mono hj) hs
  lab_mul r s hr hs := h.lab_mul r s (hr.mono hj) hs
  bound := h.bound

lemma Scaled.w_mul (h : P.Scaled j M) {r s : ℕ} (hr : Rough j r) (hs : 0 < s) :
    P.w (r * s) = P.w s := by
  have : r ≠ 0 := hr.1.ne'
  simp [w, h.nxt_mul r s hr hs, this]

open Classical in
lemma Scaled.cst_eq (h : P.Scaled j M) (p : ℕ → Prop) (u : ℕ) :
    P.cst (fun n => p (rp j n)) u =
      ∑ s ∈ (P.low u).filter (Smooth j), P.w s * cntR j p (u / P.lab s) := by
  unfold cst
  rw [← Finset.sum_fiberwise_of_maps_to (g := sp j) (t := (P.low u).filter (Smooth j))]
  · refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
    have hl := h.lab_pos hs2.1
    have hcard : #(((P.low u).filter fun n => p (rp j n)).filter fun n => sp j n = s) =
        cntR j p (u / P.lab s) := by
      refine Finset.card_bij (fun n _ => rp j n) (fun n hn => ?_) (fun n hn n' hn' he => ?_)
        fun r hr => ?_
      · simp only [mem_filter, mem_low] at hn
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
        have hr := rp_rough j h1
        have h5 : rp j n * s = n := h4 ▸ rp_mul_sp j n
        rw [← h5, h.lab_mul _ _ hr hs2.1] at h2
        simp only [mem_filter, mem_Icc]
        exact ⟨⟨hr.1, (Nat.le_div_iff_mul_le hl).2 h2⟩, hr, h3⟩
      · simp only [mem_filter] at hn hn'
        rw [← rp_mul_sp j n, ← rp_mul_sp j n', he, hn.2, hn'.2]
      · simp only [mem_filter, mem_Icc] at hr
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hr
        refine ⟨r * s, ?_, rp_mul h3 hs2⟩
        simp only [mem_filter, mem_low, rp_mul h3 hs2, sp_mul h3 hs2, h.lab_mul _ _ h3 hs2.1]
        exact ⟨⟨⟨Nat.mul_pos h1 hs2.1, (Nat.le_div_iff_mul_le hl).1 h2⟩, h4⟩, trivial⟩
    rw [← hcard, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_filter, mem_low] at hn
    conv_lhs => rw [← rp_mul_sp j n, hn.2]
    exact h.w_mul (rp_rough j hn.1.1.1) hs2.1
  · intro n hn
    simp only [mem_filter, mem_low] at hn ⊢
    have h1 := sp_smooth j n
    have hr := rp_rough j hn.1.1
    refine ⟨⟨h1.1, ?_⟩, h1⟩
    refine le_trans ?_ hn.1.2
    conv_rhs => rw [← rp_mul_sp j n, h.lab_mul _ _ hr h1.1]
    exact Nat.le_mul_of_pos_left _ hr.1

lemma cntR_div_tendsto {p : ℕ → Prop} {κ : ℝ} (hp : Dens j p κ) {t : ℕ} (ht : 0 < t) :
    Tendsto (fun u : ℕ => (cntR j p (u / t) : ℝ) / u) atTop (𝓝 (κ / t)) := by
  obtain ⟨K, hK⟩ := hp.exists_bound
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun u : ℕ => (K + |κ|) / (u : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [Real.dist_eq]
  have h1 : (cntR j p (u / t) : ℝ) / u - κ / t = (cntR j p (u / t) - κ * (u / t : ℝ)) / u := by
    field_simp
  rw [h1, abs_div, abs_of_pos hu']
  gcongr
  have h2 : ((u / t : ℕ) : ℝ) ≤ (u : ℝ) / t := Nat.cast_div_le
  have h3 : (u : ℝ) / t ≤ ((u / t : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ ht']
    have := Nat.lt_div_mul_add (a := u) ht
    have h4 : u ≤ (u / t + 1) * t := by rw [add_mul]; omega
    exact_mod_cast h4
  have h4 : |κ * ((u / t : ℕ) : ℝ) - κ * ((u : ℝ) / t)| ≤ |κ| := by
    rw [← mul_sub, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  calc |(cntR j p (u / t) : ℝ) - κ * ((u : ℝ) / t)|
      = |((cntR j p (u / t) : ℝ) - κ * ((u / t : ℕ) : ℝ))
          + (κ * ((u / t : ℕ) : ℝ) - κ * ((u : ℝ) / t))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hK _) h4)

lemma Scaled.bound_summable (M j : ℕ) :
    Summable (fun s => 2 * (M : ℝ) * Set.indicator {s | Smooth j s} (fun s : ℕ => 1 / (s : ℝ)) s) :=
  (hasSum_smooth j).summable.mul_left _

lemma Scaled.term_le (h : P.Scaled j M) {s : ℕ} (hs : 0 < s) :
    (P.w s : ℝ) / P.lab s ≤ 2 * (M : ℝ) * (1 / s) := by
  have h1 : (0 : ℝ) < P.lab s := by exact_mod_cast h.lab_pos hs
  have h2 : (0 : ℝ) < s := by exact_mod_cast hs
  have h3 : (s : ℝ) ≤ M * P.lab s := by exact_mod_cast h.bound s hs
  have h4 : (P.w s : ℝ) ≤ 2 := by exact_mod_cast P.w_le s
  rw [mul_one_div, div_le_div_iff₀ h1 h2]
  calc (P.w s : ℝ) * s ≤ 2 * (M * P.lab s) := by gcongr
    _ = _ := by ring

lemma Scaled.summable (h : P.Scaled j M) :
    Summable (fun s => Set.indicator {s | Smooth j s} (fun s => (P.w s : ℝ) / P.lab s) s) := by
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) (Scaled.bound_summable M j)
  · exact Set.indicator_nonneg (fun s _ => by positivity) s
  · by_cases hs : Smooth j s
    · simpa only [Set.indicator, Set.mem_ofPred_eq, hs, ite_true] using h.term_le hs.1
    · simp [Set.indicator, hs]

/-- **Cost of a set of rough parts.** -/
theorem Scaled.cst_tendsto (h : P.Scaled j M) {p : ℕ → Prop} {κ : ℝ} (hp : Dens j p κ) :
    Tendsto (fun u : ℕ => (P.cst (fun n => p (rp j n)) u : ℝ) / u) atTop
      (𝓝 (κ * P.mass j)) := by
  classical
  let f : ℕ → ℕ → ℝ := fun u s =>
    Set.indicator {s | Smooth j s} (fun s => (P.w s : ℝ) * ((cntR j p (u / P.lab s) : ℝ) / u)) s
  have h1 : ∀ u : ℕ, (P.cst (fun n => p (rp j n)) u : ℝ) / u = ∑' s, f u s := by
    intro u
    rw [h.cst_eq, tsum_eq_sum (s := (P.low u).filter (Smooth j))]
    · push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : Smooth j s := (mem_filter.1 hs).2
      simp only [f, Set.indicator, Set.mem_ofPred_eq, hs', ite_true]
      ring
    · intro s hs
      by_cases hs' : Smooth j s
      · have h2 : u < P.lab s := by
          by_contra h2
          exact hs (mem_filter.2 ⟨P.mem_low.2 ⟨hs'.1, by omega⟩, hs'⟩)
        have h3 := cntR_le j p (u / P.lab s)
        rw [Nat.div_eq_of_lt h2] at h3
        have h4 : cntR j p (u / P.lab s) = 0 := by
          rw [Nat.div_eq_of_lt h2]; omega
        simp [f, Set.indicator, h4]
      · simp [f, Set.indicator, hs']
  simp only [h1]
  rw [mass, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (Scaled.bound_summable M j) (fun s => ?_) ?_
  · by_cases hs : Smooth j s
    · simp only [f, Set.indicator, Set.mem_ofPred_eq, hs, ite_true]
      have := (cntR_div_tendsto hp (h.lab_pos hs.1)).const_mul (P.w s : ℝ)
      convert this using 2
      ring
    · simp [f, Set.indicator, hs]
  · filter_upwards [eventually_gt_atTop 0] with u hu s
    by_cases hs : Smooth j s
    · simp only [f, Set.indicator, Set.mem_ofPred_eq, hs, ite_true]
      have hu' : (0 : ℝ) < u := by exact_mod_cast hu
      have hl : (0 : ℝ) < P.lab s := by exact_mod_cast h.lab_pos hs.1
      rw [Real.norm_of_nonneg (by positivity)]
      refine le_trans ?_ (h.term_le hs.1)
      rw [div_eq_mul_inv (P.w s : ℝ)]
      gcongr
      rw [div_le_iff₀ hu', inv_mul_eq_div]
      exact le_trans (by exact_mod_cast cntR_le j p _) Nat.cast_div_le
    · simp [f, Set.indicator, hs]

/-- The limiting cost per unit of the cutoff. -/
noncomputable def dens (P : Part) (j : ℕ) : ℝ := delta j * P.mass j

lemma cst_true (P : Part) (u : ℕ) : P.cst (fun _ => True) u = P.H u := by
  simp [cst, H]

lemma Scaled.H_tendsto (h : P.Scaled j M) :
    Tendsto (fun u : ℕ => (P.H u : ℝ) / u) atTop (𝓝 (P.dens j)) := by
  have := h.cst_tendsto (dens_all j)
  simpa only [cst_true, dens] using this

lemma Scaled.class_tendsto (h : P.Scaled j M) {q : ℕ} (hq : q.Prime) (hqj : j < q) {b : ℕ}
    (hb : b < q) (T : ℕ) :
    Tendsto (fun u : ℕ => (P.cst (fun n => rp j n % q = b ∧ T ≤ rp j n) u : ℝ) / u) atTop
      (𝓝 (P.dens j / q)) := by
  have := h.cst_tendsto ((dens_class hq hqj b hb).ge T)
  convert this using 2
  unfold dens
  ring

/-- The limiting cost does not depend on the level used to compute it. -/
lemma Scaled.dens_mono (h : P.Scaled j M) {j' : ℕ} (hj : j ≤ j') : P.dens j' = P.dens j :=
  tendsto_nhds_unique (h.mono hj).H_tendsto h.H_tendsto

end Part

end ErdosAdjacentGcdPermutations
