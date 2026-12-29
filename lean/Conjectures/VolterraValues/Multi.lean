import Conjectures.VolterraValues.Entire
import Conjectures.VolterraValues.Pseudo
import Conjectures.VolterraValues.Small

/-!
# Analytic multifunctions given by zeros

For `g` holomorphic on `D × ℂ` with `g (z, 0) ≠ 0` the sets `{a} ∪ {a + 1/u : g (z, u) = 0}` form
an analytic multifunction. The values are the ranges of convergent sequences together with the
limits, and such sets are polynomially convex.
-/

open Set Metric Filter Topology

namespace VolterraValues

/-- The set `{a} ∪ {a + 1/u : g (z, u) = 0}`. -/
def zeroMulti (g : ℂ × ℂ → ℂ) (a : ℂ) (z : ℂ) : Set ℂ := {a} ∪ {w | ∃ u, g (z, u) = 0 ∧ w = a + u⁻¹}

variable {g : ℂ × ℂ → ℂ} {a : ℂ} {D : Set ℂ}

lemma mem_zeroMulti {z w : ℂ} (hw : w ≠ a) : w ∈ zeroMulti g a z ↔ g (z, (w - a)⁻¹) = 0 := by
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact absurd h hw
    · rwa [add_sub_cancel_left, inv_inv]
  · exact fun h => Or.inr ⟨_, h, by rw [inv_inv, add_sub_cancel]⟩

/-- The zeros stay away from `u = 0`. -/
lemma zeros_away (hD : IsOpen D) (hg : DifferentiableOn ℂ g (D ×ˢ univ))
    (h0 : ∀ z ∈ D, g (z, 0) ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    ∃ R > 0, ∀ᶠ z in 𝓝 z₀, zeroMulti g a z ⊆ closedBall a R := by
  have h1 : ∀ᶠ p in 𝓝 (z₀, (0 : ℂ)), g p ≠ 0 :=
    (hg.continuousOn.continuousAt ((hD.prod isOpen_univ).mem_nhds ⟨hz₀, trivial⟩)).eventually_ne
      (h0 z₀ hz₀)
  rw [nhds_prod_eq] at h1
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨δ⁻¹, inv_pos.2 hδ, hpa.mono fun z hz w hw => ?_⟩
  by_cases hwa : w = a
  · rw [hwa]; exact mem_closedBall_self (inv_pos.2 hδ).le
  have h2 := (mem_zeroMulti hwa).1 hw
  have hpos : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hwa)
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  refine hab hz (hδb (y := (w - a)⁻¹) ?_) h2
  rw [dist_zero_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hδ (not_le.1 h)

/-- The complement of the graph is pseudoconvex. -/
lemma isPseudoconvex_compl_graph (hD : IsOpen D) (hg : DifferentiableOn ℂ g (D ×ˢ univ)) :
    IsPseudoconvex {p : ℂ × ℂ | p.1 ∈ D ∧ p.2 ∉ zeroMulti g a p.1} := by
  have h1 := (isPseudoconvex_plane hD).prod_univ.ne_zero (g := fun p : ℂ × ℂ => p.2 - a) (by fun_prop)
  have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ => g (p.1, (p.2 - a)⁻¹))
      {p | p ∈ D ×ˢ univ ∧ p.2 - a ≠ 0} := by
    refine hg.comp (differentiableOn_fst.prodMk ?_) fun p hp => ⟨hp.1.1, trivial⟩
    exact DifferentiableOn.fun_inv (by fun_prop) fun p hp => hp.2
  convert h1.ne_zero h2 using 1
  ext ⟨z, w⟩
  constructor
  · rintro ⟨hz, hw⟩
    have hwa : w ≠ a := fun h => hw (Or.inl h)
    exact ⟨⟨⟨hz, trivial⟩, sub_ne_zero.2 hwa⟩, fun h => hw ((mem_zeroMulti hwa).2 h)⟩
  · rintro ⟨⟨⟨hz, -⟩, hwa⟩, h⟩
    exact ⟨hz, fun hw => h ((mem_zeroMulti (sub_ne_zero.1 hwa)).1 hw)⟩

/-- The sets `{a} ∪ {a + 1/u : g (z, u) = 0}` form an analytic multifunction. -/
theorem isAnalyticMultifunction_zeroMulti (hD : IsOpen D) (hg : DifferentiableOn ℂ g (D ×ˢ univ))
    (h0 : ∀ z ∈ D, g (z, 0) ≠ 0) : IsAnalyticMultifunction (zeroMulti g a) D := by
  have hps := isPseudoconvex_compl_graph (a := a) hD hg
  refine ⟨fun z hz => ⟨⟨a, Or.inl rfl⟩, ?_⟩, fun z₀ hz₀ U hU hKU => ?_, hps⟩
  · obtain ⟨R, -, hR⟩ := zeros_away (a := a) hD hg h0 hz
    refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset hR.self_of_nhds)
    rw [← isOpen_compl_iff]
    convert hps.1.preimage (by fun_prop : Continuous fun w : ℂ => (z, w)) using 1
    ext w
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  · obtain ⟨R, -, hR⟩ := zeros_away (a := a) hD hg h0 hz₀
    have h1 : ∀ᶠ z in 𝓝 z₀, ∀ w ∈ closedBall a R \ U, w ∉ zeroMulti g a z := by
      refine ((isCompact_closedBall a R).diff hU).eventually_forall_of_forall_eventually
        fun w hw => ?_
      have := hps.1.mem_nhds (x := (z₀, w)) ⟨hz₀, fun h => hw.2 (hKU h)⟩
      exact Filter.mem_of_superset this fun p hp => hp.2
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hR.and h1)
    refine ⟨δ, hδ, fun z _ hz w hw => by_contra fun hwU => ?_⟩
    have h3 := h2 (y := z) (by rwa [dist_eq_norm])
    exact h3.2 w ⟨h3.1 hw, hwU⟩ hw

lemma IsAnalyticMultifunction.congr {K K' : ℂ → Set ℂ} (h : IsAnalyticMultifunction K D)
    (hK : ∀ z ∈ D, K' z = K z) : IsAnalyticMultifunction K' D := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun z hz => hK z hz ▸ h1 z hz, fun z₀ hz₀ U hU hKU => ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := h2 z₀ hz₀ U hU (hK z₀ hz₀ ▸ hKU)
    exact ⟨δ, hδ, fun z hz hzz => (hK z hz).symm ▸ h z hz hzz⟩
  · convert h3 using 1
    ext p
    exact and_congr_right fun hp => by rw [hK p.1 hp]

/-- The set `K` is finite or the range of a convergent sequence, together with a point `a` that
is the limit in the second case. A sequence that is eventually `a` describes the finite sets. -/
def IsSeqWithLimit (K : Set ℂ) (a : ℂ) : Prop :=
  ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 a) ∧ K = {a} ∪ range s

lemma isSeqWithLimit_singleton (a : ℂ) : IsSeqWithLimit {a} a :=
  ⟨fun _ => a, tendsto_const_nhds, by simp⟩

/-- A set with finitely many points outside every disc about `a` is of this form. -/
lemma isSeqWithLimit_of_finite {K : Set ℂ} (ha : a ∈ K)
    (hfin : ∀ ε > 0, (K \ ball a ε).Finite) : IsSeqWithLimit K a := by
  have hcount : (K \ {a}).Countable := by
    refine Set.Countable.mono (s₂ := ⋃ n : ℕ, K \ ball a (1 / ((n : ℝ) + 1))) (fun w hw => ?_)
      (Set.countable_iUnion fun n => (hfin _ (by positivity)).countable)
    have h1 : 0 < dist w a := dist_pos.2 hw.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
    exact mem_iUnion.2 ⟨n, hw.1, fun h => absurd (mem_ball.1 h) (not_lt.2 hn.le)⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.1 hcount
  refine ⟨Function.extend f (fun w => (w : ℂ)) fun _ => a, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : (f '' {w | (w : ℂ) ∈ K \ ball a ε}).Finite :=
      ((hfin ε hε).preimage Subtype.val_injective.injOn).image f
    obtain ⟨N, hN⟩ := h1.bddAbove
    filter_upwards [eventually_gt_atTop N] with n hn
    by_cases h : ∃ w, f w = n
    · obtain ⟨w, rfl⟩ := h
      rw [hf.extend_apply]
      by_contra hd
      exact absurd (hN ⟨w, ⟨w.2.1, hd⟩, rfl⟩) (not_le.2 hn)
    · rw [Function.extend_apply' _ _ _ h, dist_self]; exact hε
  · ext w
    constructor
    · intro hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr ⟨f ⟨w, hw, hwa⟩, hf.extend_apply _ _ _⟩
    · rintro (h | ⟨n, rfl⟩)
      · rw [h]; exact ha
      · by_cases h : ∃ w, f w = n
        · obtain ⟨w, rfl⟩ := h
          rw [hf.extend_apply]; exact w.2.1
        · rwa [Function.extend_apply' _ _ _ h]

/-- The zeros of an entire function that is not identically zero are isolated. -/
lemma isolated_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ u, f u ≠ 0) (u : ℂ) :
    ∀ᶠ v in 𝓝[≠] u, f v ≠ 0 := by
  rcases (hf.analyticAt u).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨w, hw⟩ := h0
    have han : AnalyticOnNhd ℂ f univ := fun u _ => hf.analyticAt u
    exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ u) h (mem_univ w)) hw
  · exact h

/-- An entire function that is not identically zero has finitely many zeros in a disc. -/
lemma finite_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∃ u, f u ≠ 0) (R : ℝ) :
    {u | ‖u‖ ≤ R ∧ f u = 0}.Finite := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℂ) R).elim_nhds_subcover
    (fun u => {v | v ≠ u → f v ≠ 0}) fun u _ => eventually_nhdsWithin_iff.1 (isolated_zeros hf h0 u)
  refine t.finite_toSet.subset fun u hu => ?_
  obtain ⟨w, hw, huw⟩ := mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hu.1))
  by_contra h
  exact huw (fun h' => h (h' ▸ hw)) hu.2

/-- The values are finite sets or convergent sequences with their limits. -/
theorem isSeqWithLimit_zeroMulti (hD : IsOpen D) (hg : DifferentiableOn ℂ g (D ×ˢ univ))
    {z : ℂ} (hz : z ∈ D) (h0 : g (z, 0) ≠ 0) : IsSeqWithLimit (zeroMulti g a z) a := by
  refine isSeqWithLimit_of_finite (Or.inl rfl) fun ε hε => ?_
  refine ((finite_zeros (slice_differentiable hD hg hz) ⟨0, h0⟩ ε⁻¹).image
    fun u => a + u⁻¹).subset fun w hw => ?_
  have hd : ε ≤ ‖w - a‖ := by rw [← dist_eq_norm]; exact not_lt.1 hw.2
  have hwa : w ≠ a := fun h => by rw [h, sub_self, norm_zero] at hd; linarith
  refine ⟨(w - a)⁻¹, ⟨?_, (mem_zeroMulti hwa).1 hw.1⟩, by beta_reduce; rw [inv_inv, add_sub_cancel]⟩
  rw [norm_inv]
  exact inv_anti₀ hε hd

/-- The polynomial hull of a set. -/
def polyHull (K : Set ℂ) : Set ℂ :=
  {w | ∀ (p : Polynomial ℂ) (M : ℝ), (∀ z ∈ K, ‖p.eval z‖ ≤ M) → ‖p.eval w‖ ≤ M}

/-- A convergent sequence with its limit is polynomially convex. -/
theorem polyHull_eq {K : Set ℂ} (hK : IsSeqWithLimit K a) : polyHull K = K := by
  obtain ⟨s, hs, rfl⟩ := hK
  refine Subset.antisymm (fun w hw => by_contra fun hwK => ?_) fun w hw p M h => h w hw
  have hwa : w ≠ a := fun h => hwK (Or.inl h)
  have hws : ∀ n, w ≠ s n := fun n h => hwK (Or.inr ⟨n, h.symm⟩)
  set d := ‖w - a‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hwa)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs (d / 2) (half_pos hd0)
  -- the zeros at the points that are not close to the limit
  set Q : Polynomial ℂ := ∏ n ∈ Finset.range N, (Polynomial.X - Polynomial.C (s n)) with hQ
  have hQw : 0 < ‖Q.eval w‖ := by
    rw [norm_pos_iff, hQ, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun n _ => ?_
    simpa using sub_ne_zero.2 (hws n)
  have hQs : ∀ n < N, Q.eval (s n) = 0 := fun n hn => by
    rw [hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp)
  obtain ⟨C', hC'⟩ := (isCompact_closedBall a (d / 2)).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  have hC0 : 0 ≤ C' := (norm_nonneg _).trans (hC' a (mem_closedBall_self (by positivity)))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C' / ‖Q.eval w‖) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hQw] at hm
  have h1 := hw ((Polynomial.X - Polynomial.C a) ^ (m + 1) * Q) ((d / 2) ^ (m + 1) * C') fun z hz => by
    have key : z ∈ closedBall a (d / 2) →
        ‖((Polynomial.X - Polynomial.C a) ^ (m + 1) * Q).eval z‖ ≤ (d / 2) ^ (m + 1) * C' := by
      intro hz
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
        (by rw [← dist_eq_norm]; exact hz) _) (hC' z hz) (norm_nonneg _) (by positivity)
    rcases hz with hz | ⟨n, rfl⟩
    · exact key (by rw [mem_singleton_iff.1 hz]; exact mem_closedBall_self (by positivity))
    · by_cases hn : n < N
      · rw [Polynomial.eval_mul, hQs n hn, mul_zero, norm_zero]; positivity
      · exact key (hN n (not_lt.1 hn)).le
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, norm_mul, norm_pow] at h1
  rw [← hd, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  have h2 : (0 : ℝ) < d ^ (m + 1) := by positivity
  have h3 : ‖Q.eval w‖ * 2 ^ (m + 1) ≤ C' := by
    refine le_of_mul_le_mul_left ?_ h2
    linarith
  rw [pow_succ] at h3
  nlinarith [mul_pos hQw (pow_pos (two_pos : (0 : ℝ) < 2) m)]

/-- The circles about every point with arbitrarily small radius that avoid a closed polar set. -/
lemma IsPolar.exists_circle {P : Set ℂ} (hP : IsPolar P) (hcl : IsClosed P) (q : ℂ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : ∃ r, 0 < r ∧ r < r₀ ∧ Disjoint (sphere q r) P := by
  have hc : IsCompact (P ∩ closedBall q r₀) := (isCompact_closedBall q r₀).inter_left hcl
  have hs : SmallPoly (P ∩ closedBall q r₀) := fun ε hε => by
    rcases (P ∩ closedBall q r₀).eq_empty_or_nonempty with h | h
    · exact ⟨1, le_rfl, fun _ => 0, fun z hz => absurd hz (by simp [h])⟩
    · obtain ⟨N, hN, x, -, hx⟩ := exists_small_zeros hc h (hP _ inter_subset_left hc) hε
      exact ⟨N, hN, x, hx⟩
  obtain ⟨r, hr, hrr, hd⟩ := exists_radius hs q hr₀
  refine ⟨r, hr, hrr, Set.disjoint_left.2 fun z hz hzP => Set.disjoint_left.1 hd hz ⟨hzP, ?_⟩⟩
  exact closedBall_subset_closedBall hrr.le (sphere_subset_closedBall hz)

/-- The set `{0} ∪ {1 / (n + 1)}` is polar. -/
lemma isPolar_harmonic : IsPolar ({0} ∪ range fun n : ℕ => 1 / ((n : ℂ) + 1)) := by
  intro Q hQ hQc
  refine logCapacity_eq_zero_of_small hQc fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (ε⁻¹ ^ 2 + 1)
  have hk1 : ε⁻¹ ^ 2 ≤ (k : ℝ) + 1 := by linarith
  have hε' : 1 / ((k : ℝ) + 1) ≤ ε ^ 2 := by
    rw [one_div]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rwa [← inv_pow]
  -- `k + 1` zeros at `0` and `k + 1` zeros at the first points
  refine ⟨(k + 1) + (k + 1), by omega, Fin.append (fun _ => 0) fun i => 1 / ((i : ℂ) + 1),
    fun z hz => ?_⟩
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hn1 : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1)‖ = 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_div, norm_one]
    congr 1
    exact_mod_cast Complex.norm_natCast (n + 1)
  rcases hQ hz with h | ⟨n, rfl⟩
  · rw [mem_singleton_iff.1 h, norm_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]; positivity
  · by_cases hn : n < k + 1
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨n, hn⟩ : Fin (k + 1))) (by simp), mul_zero]
      positivity
    · push Not at hn
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
        (by have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
            push_cast at this; linarith)
      have h3 : ∏ i : Fin (k + 1), ‖1 / ((n : ℂ) + 1) - 1 / ((i : ℂ) + 1)‖ ≤ 1 := by
        refine (Finset.prod_le_prod₀ (g := fun _ => 1) (fun i _ => norm_nonneg _)
          fun i _ => ?_).trans (by simp)
        have e : (1 / ((n : ℂ) + 1) - 1 / ((i : ℂ) + 1)) =
            ((1 / ((n : ℝ) + 1) - 1 / ((i : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
        have h4 : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := fun m =>
          ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]⟩
        rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(h4 n).1, (h4 n).2, (h4 i).1, (h4 i).2]
      rw [hn1]
      calc _ ≤ (ε ^ 2) ^ (k + 1) * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity)
            (h2.trans hε') _) h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = ε ^ ((k + 1) + (k + 1)) := by rw [mul_one, ← pow_mul]; congr 1; ring

end VolterraValues
