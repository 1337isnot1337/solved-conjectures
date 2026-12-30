import Conjectures.RandomMonomialLefschetz.LevelCritical

/-!
# Thresholds for random level algebras

Corollary 5 and the definitions of the two threshold properties of Question 5.4 (ii).
-/

namespace RandomMonomialLefschetz

open Filter Topology Asymptotics

universe u

/-- The property that Question 5.4 (ii) asks for from below: whenever the probabilities
`p D ∈ (0, 1)` satisfy `p ≪ f`, the random level algebra has the weak Lefschetz property with
probability tending to `1`. -/
def IsLowerThreshold (K : Type*) [Field K] (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → unitInterval, (∀ D, 0 < (p D : ℝ) ∧ (p D : ℝ) < 1) →
    (fun D => (p D : ℝ)) =o[atTop] f →
      Tendsto (fun D => prob₂ n D (p D) fun B => HasWLP (levelIdeal K B)) atTop (𝓝 1)

/-- The property that Question 5.4 (ii) asks for from above: whenever the probabilities
`p D ∈ (0, 1)` satisfy `p ≫ g`, the random level algebra has the weak Lefschetz property with
probability tending to `1`. -/
def IsUpperThreshold (K : Type*) [Field K] (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → unitInterval, (∀ D, 0 < (p D : ℝ) ∧ (p D : ℝ) < 1) →
    g =o[atTop] (fun D => (p D : ℝ)) →
      Tendsto (fun D => prob₂ n D (p D) fun B => HasWLP (levelIdeal K B)) atTop (𝓝 1)

/-- **Corollary 5, part 1, first sentence.** In characteristic zero `D^(-(n-1))` is a lower
threshold. -/
theorem corollary_5_part_1 {n : ℕ} (K : Type*) [Field K] [CharZero K] (hn : 0 < n) :
    IsLowerThreshold K n fun D => ((D : ℝ) ^ (n - 1))⁻¹ := by
  intro p hp h
  refine theorem_4_part_3 K hn le_rfl (fun D => (hp D).1) ?_
  have h1 := h.tendsto_div_nhds_zero
  simpa only [div_inv_eq_mul] using h1

/-- The product of `min (f D) (a D)` and `1 / (D + 2)` as a probability. -/
theorem exists_small (f a : ℕ → ℝ) (hf : ∀ D, 0 < f D) (ha : ∀ D, 0 < a D) (ha1 : ∀ D, a D ≤ 1) :
    ∃ p : ℕ → unitInterval, (∀ D, 0 < (p D : ℝ) ∧ (p D : ℝ) < 1) ∧
      (∀ D, (p D : ℝ) ≤ f D * (1 / ((D : ℝ) + 2))) ∧ ∀ D, (p D : ℝ) ≤ a D * (1 / ((D : ℝ) + 2)) := by
  have h2 : ∀ D : ℕ, (0 : ℝ) < 1 / ((D : ℝ) + 2) := fun D => by positivity
  have h3 : ∀ D : ℕ, 1 / ((D : ℝ) + 2) < 1 := fun D => by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  have h4 : ∀ D, 0 < min (f D) (a D) * (1 / ((D : ℝ) + 2)) := fun D =>
    mul_pos (lt_min (hf D) (ha D)) (h2 D)
  have h5 : ∀ D, min (f D) (a D) * (1 / ((D : ℝ) + 2)) < 1 := fun D =>
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (ha1 D)) (h2 D).le).trans_lt
      (by rw [one_mul]; exact h3 D)
  exact ⟨fun D => ⟨min (f D) (a D) * (1 / ((D : ℝ) + 2)), (h4 D).le, (h5 D).le⟩,
    fun D => ⟨h4 D, h5 D⟩, fun D => mul_le_mul_of_nonneg_right (min_le_left _ _) (h2 D).le,
    fun D => mul_le_mul_of_nonneg_right (min_le_right _ _) (h2 D).le⟩

theorem tendsto_one_div_add_two : Tendsto (fun D : ℕ => 1 / ((D : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_div_atTop 1

/-- **Corollary 5, part 1, second sentence.** Every lower threshold with positive values is
`O(D^(-(n-1)))`. This holds over every field. -/
theorem corollary_5_part_1_optimal {n : ℕ} (K : Type u) [Field K] (hn : 3 ≤ n) {f : ℕ → ℝ}
    (hf : ∀ D, 0 < f D) (h : IsLowerThreshold K n f) :
    f =O[atTop] fun D => ((D : ℝ) ^ (n - 1))⁻¹ := by
  classical
  by_contra hO
  have hfreq : ∀ j : ℕ, ∃ᶠ D : ℕ in atTop, 2 ≤ D ∧ ((j : ℝ) + 1) * ((D : ℝ) ^ (n - 1))⁻¹ < f D := by
    intro j hev
    refine hO (IsBigO.of_bound ((j : ℝ) + 1) ?_)
    filter_upwards [hev, eventually_ge_atTop 2] with D h1 h2
    rw [Real.norm_of_nonneg (hf D).le, Real.norm_of_nonneg (by positivity)]
    exact not_lt.mp fun h3 => h1 ⟨h2, h3⟩
  obtain ⟨φ, hφ, hφ1⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨p, hp1, hp2, -⟩ := exists_small f (fun _ => 1) hf (fun _ => one_pos) fun _ => le_rfl
  have hinv : ∀ D : ℕ, 2 ≤ D → 0 < ((D : ℝ) ^ (n - 1))⁻¹ ∧ ((D : ℝ) ^ (n - 1))⁻¹ < 1 := fun D hD => by
    have : (1 : ℝ) < D := by exact_mod_cast hD
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (one_lt_pow₀ this (by omega))⟩
  let P : ℕ → unitInterval := fun D =>
    if hD : D ∈ Set.range φ ∧ 2 ≤ D then
      ⟨((D : ℝ) ^ (n - 1))⁻¹, (hinv D hD.2).1.le, (hinv D hD.2).2.le⟩ else p D
  have hP1 : ∀ D, D ∈ Set.range φ ∧ 2 ≤ D → (P D : ℝ) = ((D : ℝ) ^ (n - 1))⁻¹ := fun D hD => by
    simp only [P, dite_eq_left hD]
  have hP2 : ∀ D, ¬ (D ∈ Set.range φ ∧ 2 ≤ D) → P D = p D := fun D hD => by
    simp only [P, dite_eq_right hD]
  have hP : ∀ D, 0 < (P D : ℝ) ∧ (P D : ℝ) < 1 := fun D => by
    by_cases hD : D ∈ Set.range φ ∧ 2 ≤ D
    · rw [hP1 D hD]; exact hinv D hD.2
    · rw [hP2 D hD]; exact hp1 D
  have hPf : (fun D => (P D : ℝ)) =o[atTop] f := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
    filter_upwards [tendsto_one_div_add_two.eventually (gt_mem_nhds hε), eventually_ge_atTop (φ J)]
      with D h1 h2
    rw [Real.norm_of_nonneg (hP D).1.le, Real.norm_of_nonneg (hf D).le]
    by_cases hD : D ∈ Set.range φ ∧ 2 ≤ D
    · rw [hP1 D hD]
      obtain ⟨⟨j, rfl⟩, -⟩ := hD
      have h3 : (J : ℝ) ≤ j := by exact_mod_cast hφ.le_iff_le.mp h2
      have h4 := (hφ1 j).2
      have h5 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h6 : (1 : ℝ) / (j + 1) ≤ ε := le_trans
        (one_div_le_one_div_of_le (by positivity) (by linarith)) hJ.le
      calc _ = 1 / ((j : ℝ) + 1) * (((j : ℝ) + 1) * (((φ j : ℕ) : ℝ) ^ (n - 1))⁻¹) := by field_simp
        _ ≤ ε * f (φ j) := mul_le_mul h6 h4.le (by positivity) hε.le
    · rw [hP2 D hD, mul_comm ε]
      exact (hp2 D).trans (mul_le_mul_of_nonneg_left h1.le (hf D).le)
  have hlim := (h P hP hPf).mono_left hφ.tendsto_atTop
  have h4 := theorem_4_part_2 K hn (l := map φ atTop) hφ.tendsto_atTop one_pos (p := P) (by
    refine tendsto_map'_iff.mpr (tendsto_const_nhds.congr fun j => ?_)
    have h2 := (hφ1 j).1
    have h3 : ((φ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : φ j ≠ 0)
    rw [Function.comp_apply, hP1 _ ⟨⟨j, rfl⟩, h2⟩, inv_mul_cancel₀ (pow_ne_zero _ h3)])
  exact absurd hlim.limsup_eq h4.ne

/-- **Corollary 5, part 2.** In positive characteristic there is no lower threshold with positive
values. -/
theorem corollary_5_part_2 {n : ℕ} (K : Type*) [Field K] (hn : 3 ≤ n) (hK : ringChar K ≠ 0)
    {f : ℕ → ℝ} (hf : ∀ D, 0 < f D) : ¬ IsLowerThreshold K n f := by
  intro h
  have hr : Fact (ringChar K).Prime := ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hK⟩
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_small f (fun D => (((D : ℝ) + 1) ^ (n - 1))⁻¹) hf
    (fun D => by positivity) fun D => inv_le_one_of_one_le₀ (one_le_pow₀ (by
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      linarith))
  have hpf : (fun D => (p D : ℝ)) =o[atTop] f := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_two.eventually (gt_mem_nhds hε)] with D h1
    rw [Real.norm_of_nonneg (hp1 D).1.le, Real.norm_of_nonneg (hf D).le, mul_comm ε]
    exact (hp2 D).trans (mul_le_mul_of_nonneg_left h1.le (hf D).le)
  have hp0 : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ (n - 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun D => mul_nonneg (hp1 D).1.le (by positivity)) (fun D => ?_)
      tendsto_one_div_add_two
    have h2 : (D : ℝ) ^ (n - 1) ≤ ((D : ℝ) + 1) ^ (n - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg D) (by linarith) _
    calc (p D : ℝ) * (D : ℝ) ^ (n - 1)
        ≤ (((D : ℝ) + 1) ^ (n - 1))⁻¹ * (1 / ((D : ℝ) + 2)) * ((D : ℝ) + 1) ^ (n - 1) :=
          mul_le_mul (hp3 D) h2 (by positivity) (by positivity)
      _ = _ := by field_simp
  have h1 := charP_fails K hn (ringChar K) (fun D => (hp1 D).1) hp0
  have h2 : Tendsto (fun a : ℕ => 2 * ringChar K ^ a) atTop atTop :=
    tendsto_atTop_mono (fun a => by omega) (tendsto_pow_atTop_atTop_of_one_lt hr.out.one_lt)
  have h3 := le_of_tendsto ((h p hp1 hpf).comp h2) h1
  norm_num at h3

/-- **Corollary 5, part 3.** If some probabilities satisfy `p ≫ g`, then `g` is not an upper
threshold, over any field. -/
theorem corollary_5_part_3 {n : ℕ} (K : Type u) [Field K] (hn : 3 ≤ n) {g : ℕ → ℝ}
    (hg : ∃ p : ℕ → unitInterval, g =o[atTop] fun D => (p D : ℝ)) : ¬ IsUpperThreshold K n g := by
  intro h
  obtain ⟨p, hp⟩ := hg
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : (fun D => (p D : ℝ)) =O[atTop] fun _ : ℕ => (q : ℝ) := by
    refine IsBigO.of_bound 2 (.of_forall fun D => ?_)
    rw [Real.norm_of_nonneg (p D).2.1]
    simpa [q] using (p D).2.2
  have h2 : 0 < (q : ℝ) ∧ (q : ℝ) < 1 := by constructor <;> norm_num [q]
  obtain ⟨D, hD, hlim⟩ := theorem_4_part_1.{u} hn h2.1 h2.2
  have h3 := ((h (fun _ => q) (fun _ => h2) (hp.trans_isBigO h1)).comp hD.tendsto_atTop).limsup_eq
  have h4 := hlim K
  have h5 := Real.exp_pos (-(n : ℝ))
  simp only [Function.comp_def] at h3
  linarith

/-- For constant `p` the probability of the weak Lefschetz property does not tend to `1`. This is the
negative answer to Question 5.4 (i). -/
theorem question_5_4_i {n : ℕ} (K : Type u) [Field K] (hn : 3 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ¬ Tendsto (fun D => prob₂ n D p fun B => HasWLP (levelIdeal K B)) atTop (𝓝 1) := by
  intro h
  obtain ⟨D, hD, hlim⟩ := theorem_4_part_1.{u} hn hp0 hp1
  have h3 := (h.comp hD.tendsto_atTop).limsup_eq
  have h4 := hlim K
  have h5 := Real.exp_pos (-(n : ℝ))
  simp only [Function.comp_def] at h3
  linarith

end RandomMonomialLefschetz
