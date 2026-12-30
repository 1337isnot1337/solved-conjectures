import Conjectures.RandomMonomialLefschetz.FirstModel

/-!
# The conjecture of Nagel and Petrović and the exact range in the first model

Conjecture 3.9 of the source and Corollary 2 of the written proof.
-/

namespace RandomMonomialLefschetz

open Finset Filter Topology MvPolynomial HollebenSkeletonQuestions

variable {n : ℕ} {K : Type*} [Field K]

/-- The probability `1 / D^2`. -/
noncomputable def invSq (D : ℕ) : unitInterval :=
  ⟨1 / (D : ℝ) ^ 2, by positivity, by
    rcases Nat.eq_zero_or_pos D with rfl | h
    · simp
    · exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by exact_mod_cast h))⟩

theorem degree_of_mem_range_single {e D : ℕ} (h : D ≤ e) :
    ∀ m ∈ Set.range fun i : Fin n => Finsupp.single i e, D ≤ m.degree := by
  rintro _ ⟨i, rfl⟩
  rwa [Finsupp.degree_single]

/-- **Conjecture 3.9 of Nagel and Petrović.** In `n ≥ 3` variables, for `p = 1 / D^2` and the added
powers `x_i^D`, the random monomial algebra fails the weak Lefschetz property with probability
tending to `1`. -/
theorem conjecture_3_9 (K : Type*) [Field K] (hn : 3 ≤ n) :
    Tendsto (fun D => prob₁ n D (invSq D) fun B => ¬ HasWLP (monIdeal K B ⊔ purePowers n K D))
      atTop (𝓝 1) := by
  have h2 : Tendsto (fun D : ℕ => (invSq D : ℝ)) atTop (𝓝 0) := by
    simp only [invSq, one_div]
    exact (tendsto_pow_atTop two_ne_zero |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h3 : Tendsto (fun D : ℕ => (invSq D : ℝ) * (D : ℝ) ^ n) atTop atTop := by
    have h4 : Tendsto (fun D : ℕ => (D : ℝ) ^ (n - 2)) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with D hD
    have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [invSq]
    rw [one_div, inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add,
      Nat.sub_add_cancel (by omega)]
  have h := (theorem_1 K hn h2 h3 (M := fun D => Set.range fun i : Fin n => Finsupp.single i D)
    fun D => degree_of_mem_range_single le_rfl).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun D => ?_
  rw [prob₁_eq, prob₁_eq, ← Pr_not]
  simp only [purePowers_eq]

/-! ### Corollary 2 -/

theorem hasExponents_purePowers {D : ℕ} (hD : 0 < D) :
    HasExponents (purePowers n K D)
      {u | ¬ u ≤ Finsupp.equivFunOnFinite.symm fun _ => D - 1} := by
  have h : up (Set.range fun i : Fin n => Finsupp.single i D) =
      {u | ¬ u ≤ Finsupp.equivFunOnFinite.symm fun _ => D - 1} := by
    ext u
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩ hle
      have h1 : D ≤ u i := by simpa using h i
      have h2 : u i ≤ D - 1 := hle i
      omega
    · intro hu
      obtain ⟨i, hi⟩ : ∃ i, ¬ u i ≤ D - 1 := by
        by_contra hne
        push Not at hne
        exact hu hne
      exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr (by omega)⟩
  rw [purePowers_eq, ← h]
  exact hasExponents_monIdeal _

theorem purePowers_hasWLP [CharZero K] {D : ℕ} (hD : 0 < D) : HasWLP (purePowers n K D) :=
  hasWLP_of_box (hasExponents_purePowers hD)

/-- If all variables lie in the ideal, the quotient has the weak Lefschetz property. -/
theorem hasWLP_of_variables {M : Set (Fin n →₀ ℕ)} (h : ∀ i, Finsupp.single i 1 ∈ up M) :
    HasWLP (monIdeal K M) := by
  refine ⟨0, isHomogeneous_zero _ _ _, fun d => .inr ((surjective_iff _ d).mpr fun g hg =>
    ⟨0, isHomogeneous_zero _ _ _, ?_⟩)⟩
  rw [mul_zero, zero_sub]
  refine (monIdeal K M).neg_mem ((hasExponents_monIdeal M g).mpr fun u hu => ?_)
  have hd : u.degree = d + 1 := by
    by_contra h'
    exact mem_support_iff.mp hu (hg.coeff_eq_zero h')
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hne
    push Not at hne
    have h0 : u = 0 := Finsupp.ext hne
    rw [h0, map_zero] at hd
    omega
  exact up_mono (h i) (Finsupp.single_le_iff.mpr (by omega))

theorem prob_hasWLP_ge_pow {D : ℕ} (hD : 0 < D) (p : unitInterval) :
    (p : ℝ) ^ n ≤ prob₁ n D p fun B => HasWLP (monIdeal K B ⊔ purePowers n K D) := by
  classical
  let V : Finset (Fin n →₀ ℕ) := univ.image fun i => Finsupp.single i 1
  have hV : V ⊆ low n D := fun u hu => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    refine mem_low.mpr ⟨?_, by rw [Finsupp.degree_single]; exact hD⟩
    simp
  have hc : #V = n := by
    have h : Function.Injective fun i : Fin n => (Finsupp.single i 1 : Fin n →₀ ℕ) :=
      Finsupp.single_left_injective one_ne_zero
    rw [show #V = #(univ : Finset (Fin n)) from card_image_of_injective univ h, card_univ,
      Fintype.card_fin]
  have h1 := Pr_contain hV (p : ℝ)
  rw [hc] at h1
  rw [prob₁_eq, ← h1]
  refine Pr_mono p.2.1 p.2.2 fun B _ hB => ?_
  rw [purePowers_eq, monIdeal_sup]
  exact hasWLP_of_variables fun i =>
    ⟨Finsupp.single i 1, .inl (mem_coe.mpr (hB (mem_image.mpr ⟨i, mem_univ i, rfl⟩))), le_rfl⟩

theorem prob_hasWLP_ge_exp [CharZero K] {D : ℕ} (hD : 0 < D) {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) :
    Real.exp (-(2 * (2 ^ n * ((p : ℝ) * (D : ℝ) ^ n)))) ≤
      prob₁ n D p fun B => HasWLP (monIdeal K B ⊔ purePowers n K D) := by
  rw [prob₁_eq]
  have h1 : (p : ℝ) * #(low n D) ≤ 2 ^ n * ((p : ℝ) * (D : ℝ) ^ n) := by
    have h2 : (#(low n D) : ℝ) ≤ (2 * D) ^ n := by
      have h3 : D + 1 ≤ 2 * D := by omega
      exact_mod_cast (card_low_le n D).trans (Nat.pow_le_pow_left h3 n)
    calc (p : ℝ) * #(low n D) ≤ p * (2 * D) ^ n := mul_le_mul_of_nonneg_left h2 p.2.1
      _ = _ := by rw [mul_pow]; ring
  refine (Pr_avoid_ge_exp p.2.1 hp (low n D) h1).trans (Pr_mono p.2.1 p.2.2 fun B hB h => ?_)
  have : B = ∅ := eq_empty_of_forall_notMem fun x hx => h x (hB hx) hx
  rw [this, coe_empty, monIdeal, Set.image_empty, Ideal.span_empty, bot_sup_eq]
  exact purePowers_hasWLP hD

/-- **Corollary 2**, last sentence. In characteristic zero, if `p D^n → 0`, then the probability of
the weak Lefschetz property tends to `1`. -/
theorem corollary_2_limit_one (K : Type*) [Field K] [CharZero K] {l : Filter ℕ}
    (hl : l ≤ atTop) {p : ℕ → unitInterval}
    (hpD : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ n) l (𝓝 0)) :
    Tendsto (fun D => prob₁ n D (p D) fun B => HasWLP (monIdeal K B ⊔ purePowers n K D))
      l (𝓝 1) := by
  have h1 : Tendsto (fun D => Real.exp (-(2 * (2 ^ n * ((p D : ℝ) * (D : ℝ) ^ n))))) l (𝓝 1) := by
    have := (((hpD.const_mul (2 ^ n)).const_mul 2).neg).rexp
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (.of_forall fun D => prob₁_le_one _ _ _ _)
  filter_upwards [hl (eventually_gt_atTop 0), hpD.eventually (ge_mem_nhds one_half_pos)]
    with D hD hD2
  refine prob_hasWLP_ge_exp hD (le_trans ?_ hD2)
  have : (1 : ℝ) ≤ (D : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hD)
  exact le_mul_of_one_le_right (p D).2.1 this

/-- **Corollary 2.** Let `n ≥ 3` and let the field have characteristic zero. With the added powers
`x_i^D`, the probability of the weak Lefschetz property tends to `0` if and only if `p → 0` and
`p D^n → ∞`. The limit is along all integers or, for example, along an infinite set of integers. -/
theorem corollary_2 (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) {l : Filter ℕ}
    (hl : l ≤ atTop) {p : ℕ → unitInterval} :
    Tendsto (fun D => prob₁ n D (p D) fun B => HasWLP (monIdeal K B ⊔ purePowers n K D))
      l (𝓝 0) ↔
    Tendsto (fun D => (p D : ℝ)) l (𝓝 0) ∧
      Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ n) l atTop := by
  constructor
  · intro h
    have hp : Tendsto (fun D => (p D : ℝ)) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hl (eventually_gt_atTop 0),
        h.eventually (gt_mem_nhds (pow_pos hδ n))] with D hD hD2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (p D).2.1]
      by_contra hge
      push Not at hge
      exact absurd ((pow_le_pow_left₀ hδ.le hge n).trans (prob_hasWLP_ge_pow (K := K) hD (p D)))
        (not_le.mpr hD2)
    refine ⟨hp, tendsto_atTop.mpr fun A => ?_⟩
    filter_upwards [hl (eventually_gt_atTop 0), hp.eventually (ge_mem_nhds one_half_pos),
      h.eventually (gt_mem_nhds (Real.exp_pos (-(2 * (2 ^ n * A)))))] with D hD hD1 hD2
    by_contra hlt
    push Not at hlt
    refine absurd ((Real.exp_le_exp.mpr ?_).trans (prob_hasWLP_ge_exp (K := K) hD hD1))
      (not_le.mpr hD2)
    have : (2 : ℝ) ^ n * ((p D : ℝ) * (D : ℝ) ^ n) ≤ 2 ^ n * A := by gcongr
    linarith
  · rintro ⟨h1, h2⟩
    simp only [purePowers_eq]
    exact theorem_1 K hn h1 h2 fun D => degree_of_mem_range_single le_rfl

end RandomMonomialLefschetz
