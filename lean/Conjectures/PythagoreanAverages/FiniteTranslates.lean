import Conjectures.PythagoreanAverages.Converge

/-!
# Pythagorean averages: convergence for vectors with finitely many prime translates

If two vectors have finitely many distinct translates by primes, then the normalized averages of
the first against the second converge in norm.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Converges.add {U : Rep H} {G : H} {Mu : Multiplier U G} {q : Fin 3 → Quad} {c : ℕ} {f g : H}
    (hf : Converges Mu q c f) (hg : Converges Mu q c g) : Converges Mu q c (f + g) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  exact ⟨v + w, (hv.add hw).congr fun N => by rw [pairSum_add, smul_add]⟩

theorem Converges.of_approx {U : Rep H} {G : H} {Mu : Multiplier U G} {q : Fin 3 → Quad} {c : ℕ}
    {f : H} (h : ∀ ε : ℝ, 0 < ε → ∃ g r : H, f = g + r ∧ Converges Mu q c g ∧ ‖r‖ ≤ ε) :
    Converges Mu q c f := by
  have hb := Mu.bound_nonneg
  refine exists_lim_of_approx fun ε hε => ?_
  obtain ⟨g, r, rfl, ⟨v, hv⟩, hr⟩ := h (ε / (Mu.bound + 1)) (by positivity)
  refine ⟨_, v, hv, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [pairSum_add, smul_add, add_sub_cancel_left, norm_smul, norm_inv, norm_pow,
    Complex.norm_natCast, inv_mul_le_iff₀ hN']
  refine (norm_pairSum_le Mu q c r N).trans (mul_le_mul_of_nonneg_left ?_ hN'.le)
  rw [le_div_iff₀ (by positivity)] at hr
  nlinarith [norm_nonneg r]

theorem Decays.converges {U : Rep H} {G : H} {Mu : Multiplier U G} {q : Fin 3 → Quad} {c : ℕ}
    {f : H} (h : Decays Mu q c f) : Converges Mu q c f := by
  refine ⟨0, squeeze_zero_norm (fun N => le_of_eq ?_) h⟩
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]

/-- Convergence when almost all phases of the first spectral measure are near characters. -/
theorem converge_near (hFKM : FKMTheorem) {U : Rep H} {f G : H} (Mu : Multiplier U G)
    (hf : ∀ᵐ ξ ∂specMeasure U f, IsNear ξ)
    (hG : ∀ᵐ ψ ∂specMeasure U G, ψ ∉ pretSet ∨ IsNear ψ) {q : Fin 3 → Quad}
    (hq : Function.Injective q) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h1 : q 1 ≠ .add) :
    Converges Mu q c f := by
  set ν := specMeasure U f
  let ι := Σ k : {k : ℕ // k ≠ 0}, DirichletCharacter ℂ k.1
  have hcount : Countable ι := by
    have : ∀ k : {k : ℕ // k ≠ 0}, Countable (DirichletCharacter ℂ k.1) := fun k => by
      have : NeZero k.1 := ⟨k.2⟩
      infer_instance
    infer_instance
  have hne : Nonempty ι := ⟨⟨⟨1, one_ne_zero⟩, 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let S : ℕ → Set Phase := fun n => {ξ | NearChar ξ (e n).2}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_nearChar _
  let B : ℕ → Set Phase := fun n => ⋃ k ∈ range n, S k
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    Finset.measurableSet_biUnion _ fun k _ => hSm _
  have hBs : ∀ n, B (n + 1) = B n ∪ (S n \ B n) := fun n => by
    rw [Set.union_sdiff_self]
    simp only [B, Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n => by
    rw [hBs]; exact Set.subset_union_left
  have hpiece : ∀ (g : H) (i : ι), (∀ᵐ ξ ∂specMeasure U g, NearChar ξ i.2) →
      Converges Mu q c g := by
    rintro g ⟨⟨k, hk⟩, χ⟩ hg
    have : NeZero k := ⟨hk⟩
    exact converge_single hFKM Mu hg hG hq hc h1
  have hconv : ∀ n, Converges Mu q c (proj U f (hBm n)) := by
    intro n
    induction n with
    | zero =>
      have h2 : proj U f (hBm 0) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_proj_sq]; simp [B]
      rw [h2]; exact ⟨0, by simp [pairSum]⟩
    | succ n ih =>
      have h2 : proj U f (hBm (n + 1)) =
          proj U f (hBm n) + proj U f (MeasurableSet.diff (hSm n) (hBm n)) := by
        rw [← proj_union f (hBm n) (MeasurableSet.diff (hSm n) (hBm n)) Set.disjoint_sdiff_right]
        congr 1; exact hBs n
      rw [h2]
      refine ih.add (hpiece _ (e n) ?_)
      rw [specMeasure_proj]
      have h3 : ∀ᵐ ξ ∂ν.restrict (S n \ B n), ξ ∈ S n \ B n :=
        ae_restrict_mem (MeasurableSet.diff (hSm n) (hBm n))
      filter_upwards [h3] with ξ hξ
      have h4 : ξ ∈ S n := hξ.1
      exact h4
  have hU : ν (⋃ n, B n)ᶜ = 0 := by
    have h0 : ∀ᵐ ξ ∂ν, ξ ∈ ⋃ n, B n := by
      filter_upwards [hf] with ξ hnear
      obtain ⟨k, hk, χ, hχ⟩ := hnear
      obtain ⟨n, hn⟩ := he ⟨⟨k, hk.out⟩, χ⟩
      have h2 : ∀ i : ι, i = ⟨⟨k, hk.out⟩, χ⟩ → NearChar ξ i.2 := by rintro _ rfl; exact hχ
      have h3 : ξ ∈ S n := h2 _ hn
      have h4 : ξ ∈ B (n + 1) := by rw [hBs, Set.union_sdiff_self]; exact Or.inr h3
      exact Set.mem_iUnion.mpr ⟨n + 1, h4⟩
    exact mem_ae_iff.mp h0
  have hlim : Tendsto (fun n => ν.real (B n)ᶜ) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => (B n)ᶜ)
      (fun n => (hBm n).compl.nullMeasurableSet)
      (fun _ _ h => Set.compl_subset_compl.mpr (hBmono h)) ⟨0, measure_ne_top _ _⟩
    rw [← Set.compl_iUnion, hU] at h2
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  refine Converges.of_approx fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (show 0 < ε ^ 2 by positivity)).exists
  refine ⟨_, _, (proj_add_compl f (hBm n)).symm, hconv n, le_of_sq_le_sq ?_ hε.le⟩
  rw [norm_proj_sq]; exact hn

/-- Almost every phase in the spectral measure of a vector with finitely many prime translates
has finitely many values at the primes. -/
theorem ae_finite_values {U : Rep H} {f : H}
    (h : (Set.range fun p : Nat.Primes => U.op (pr p) f).Finite) :
    ∀ᵐ ξ ∂specMeasure U f, (Set.range fun p : Nat.Primes => phaseFun ξ p).Finite := by
  classical
  have hν := isSpec_specMeasure U f
  set ν := specMeasure U f
  have h1 : ∀ᵐ ξ ∂ν, ∀ y : Nat.Primes × Nat.Primes, U.op (pr y.1) f = U.op (pr y.2) f →
      phaseFun ξ y.1 = phaseFun ξ y.2 := by
    refine ae_all_iff.mpr fun y => ?_
    by_cases hy : U.op (pr y.1) f = U.op (pr y.2) f
    swap
    · exact .of_forall fun ξ h => absurd h hy
    have h2 := hν.norm_sub_sq (pr y.1) (pr y.2)
    rw [hy, sub_self, norm_zero, zero_pow two_ne_zero] at h2
    have hm : Measurable fun ξ : Phase => ‖(ξ (pr y.1) : ℂ) - ξ (pr y.2)‖ ^ 2 :=
      ((measurable_eval _).sub (measurable_eval _)).norm.pow_const 2
    have h3 := (integral_eq_zero_iff_of_nonneg (fun ξ => sq_nonneg _)
      (Integrable.of_bound (C := 4) hm.aestronglyMeasurable (.of_forall fun ξ => by
        have h4 := norm_sub_le (ξ (pr y.1) : ℂ) (ξ (pr y.2))
        rw [norm_phase, norm_phase] at h4
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg ((ξ (pr y.1) : ℂ) - ξ (pr y.2))]))).mp h2.symm
    filter_upwards [h3] with ξ h4 _
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  filter_upwards [h1] with ξ hξ
  refine Set.Finite.subset (h.image fun v => if hv : ∃ p : Nat.Primes, U.op (pr p) f = v then
    phaseFun ξ (hv.choose : Nat.Primes) else 0) ?_
  rintro _ ⟨p, rfl⟩
  have hp : ∃ p' : Nat.Primes, U.op (pr p') f = U.op (pr p) f := ⟨p, rfl⟩
  refine ⟨_, ⟨p, rfl⟩, ?_⟩
  beta_reduce
  rw [dite_eq_left hp]
  exact hξ (hp.choose, p) hp.choose_spec

/-- **Norm convergence** for vectors with finitely many prime translates. -/
theorem converges_of_finite (hFKM : FKMTheorem) {U : Rep H} {f G : H} (Mu : Multiplier U G)
    (hf : (Set.range fun p : Nat.Primes => U.op (pr p) f).Finite)
    (hG : (Set.range fun p : Nat.Primes => U.op (pr p) G).Finite) (hfC : CondC U f)
    (hGC : CondC U G) {q : Fin 3 → Quad} (hq : Function.Injective q) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) (hc2 : c ≤ 2) (h0 : q 0 ≠ .add) (h1 : q 1 ≠ .add) :
    Converges Mu q c f := by
  rw [← proj_add_compl (U := U) f measurableSet_pretSet]
  refine Converges.add (converge_near hFKM Mu ?_ ?_ hq hc h1) (Decays.converges ?_)
  · rw [specMeasure_proj]
    filter_upwards [ae_restrict_mem measurableSet_pretSet, ae_restrict_of_ae (ae_finite_values hf)]
      with ξ h2 h3
    exact nearChar_of_finite h2 h3
  · filter_upwards [ae_finite_values hG] with ψ hψ
    by_cases h2 : ψ ∈ pretSet
    · exact Or.inr (nearChar_of_finite h2 hψ)
    · exact Or.inl h2
  · refine vanishing hFKM (hfC.of_le (norm_sub_proj_le _ _)) hGC Mu ?_ hq hc hc2 h0
    rw [specMeasure_proj, Measure.restrict_apply measurableSet_pretSet, Set.inter_compl_self,
      measure_empty]

end PythagoreanAverages

end
