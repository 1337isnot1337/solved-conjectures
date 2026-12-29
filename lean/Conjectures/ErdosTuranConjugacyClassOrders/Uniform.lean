import Conjectures.ErdosTuranConjugacyClassOrders.Conditioning

/-!
# The conditioning estimate, final form
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

lemma scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := bc_pos
  unfold scale; positivity

lemma scale_sq {n : ℕ} (hn : 0 < n) : bc ^ 2 / scale n ^ 2 = n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have := bc_pos
  rw [scale, div_pow, Real.sq_sqrt h.le]; field_simp

lemma gaussPt_le {μ v m : ℝ} (hv : 0 < v) : gaussPt μ v m ≤ 1 / √(2 * π * v) := by
  have h : exp (-(m - μ) ^ 2 / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (m - μ)]) (by positivity)
  unfold gaussPt
  exact mul_le_of_le_one_right (by positivity) h

/-- The central mass of the total size. -/
lemma size_central {n : ℕ} (hn : 0 < n) (ht1 : scale n ≤ 1 / 1000) :
    ∀ᶠ N : ℕ in atTop, 1 / √(2 * π * varS (scale n) (Finset.Icc 1 N)) * (1 - 200 * scale n) -
      (localC + 1) * scale n ^ 2 ≤ (model (scale n)).real (sizeSet n) := by
  have ht := scale_pos hn
  set t := scale n with htdef
  filter_upwards [eventually_mean_near ht, tail_eventually ht (sq_pos_of_pos ht),
    eventually_ge_atTop n, eventually_ge_atTop ⌊2 / t⌋₊] with N h1 h2 h3 h4
  have hD := dense_Icc ht h4
  have hv := varS_ge ht ht1 hD
  have hv0 : 0 < varS t (Finset.Icc 1 N) := lt_of_lt_of_le (by positivity) hv
  have h5 := (abs_le.1 (local_estimate ht ht1 hD (n : ℤ))).1
  have h6 := sizeSet_ge ht h3
  have h7 : 1 / √(2 * π * varS t (Finset.Icc 1 N)) * (1 - 200 * t) ≤
      gaussPt (meanS t (Finset.Icc 1 N)) (varS t (Finset.Icc 1 N)) ((n : ℤ) : ℝ) := by
    unfold gaussPt
    gcongr
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [scale_sq hn] at h1
    have h8 : (((n : ℤ) : ℝ) - meanS t (Finset.Icc 1 N)) ^ 2 ≤ (5 / t) ^ 2 := by
      rw [sq_le_sq, abs_of_pos (by positivity : 0 < 5 / t), Int.cast_natCast, abs_sub_comm]
      exact h1
    have h9 : (((n : ℤ) : ℝ) - meanS t (Finset.Icc 1 N)) ^ 2 / (2 * varS t (Finset.Icc 1 N)) ≤
        200 * t := by
      calc _ ≤ (5 / t) ^ 2 / (2 * (1 / (16 * t ^ 3))) := by gcongr
        _ = _ := by field_simp; ring
    rw [neg_div]; linarith
  linarith

lemma sqrt_var_le {t v : ℝ} (ht : 0 < t) (hv0 : 0 < v) (hv : v ≤ 32 / t ^ 3) :
    t * √t ≤ 15 * (1 / √(2 * π * v)) := by
  have h1 : 0 < √(2 * π * v) := Real.sqrt_pos.2 (by positivity)
  rw [mul_one_div, le_div_iff₀ h1]
  have h2 : (t * √t * √(2 * π * v)) ^ 2 ≤ 15 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity)]
    calc t ^ 2 * t * (2 * π * v) ≤ t ^ 2 * t * (2 * π * (32 / t ^ 3)) := by gcongr
      _ = 64 * π := by field_simp; ring
      _ ≤ _ := by linarith [Real.pi_lt_d2]
  exact abs_le_of_sq_le_sq' h2 (by norm_num) |>.2

/-- The constant used in the conditioning estimate. -/
def condC : ℝ := 10 ^ 21

/-- `P(S = n)` has order at least `t^{3/2}`. -/
theorem sizeSet_lower {n : ℕ} (hn : 0 < n) (h : condC * √(scale n) ≤ 1) :
    scale n * √(scale n) / 30 ≤ (model (scale n)).real (sizeSet n) := by
  have ht := scale_pos hn
  set t := scale n with htdef
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs2 : √t * √t = t := Real.mul_self_sqrt ht.le
  unfold condC at h
  have hs3 : √t ≤ 1 / 10 ^ 21 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have ht1 : t ≤ 1 / 10 ^ 21 * √t := by nlinarith
  have ht2 : t ≤ 1 / 1000 := by nlinarith
  obtain ⟨N, h1, h2⟩ := ((size_central hn ht2).and (eventually_ge_atTop ⌊2 / t⌋₊)).exists
  have hv0 : 0 < varS t (Finset.Icc 1 N) :=
    lt_of_lt_of_le (by positivity) (varS_ge ht ht2 (dense_Icc ht h2))
  have h3 := sqrt_var_le ht hv0 (varS_le ht (by simp))
  rw [← htdef] at h1
  set g := 1 / √(2 * π * varS t (Finset.Icc 1 N)) with hg
  have hgpos : 0 < g := by positivity
  unfold localC at h1
  have h4 : t ^ 2 ≤ 1 / 10 ^ 21 * (t * √t) := by nlinarith
  have h5 : g * (200 * t) ≤ g * (1 / 1000) := by gcongr; nlinarith
  nlinarith [mul_pos ht hs]

/-- **Conditioning estimate (1)**, with a constant that does not depend on `n` or `A`: for every
finite set `A` of positive sizes and every event `E`, the multiplicities on `A` of a uniform
partition of `n` and the unconditioned geometric variables give `E` probabilities that differ
by at most a constant times `δ + √t`. -/
theorem conditioning_estimate {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (h0 : 0 ∉ A)
    (E : Set (A → ℕ)) :
    |partProb n {μ | (fun k : A => mult μ k) ∈ E} -
      (model (scale n)).real {ω | (fun k : A => ω k) ∈ E}| ≤
      condC * (delta (scale n) A + √(scale n)) := by
  have ht := scale_pos hn
  have hpe : ∀ F : Set (A → ℕ), partProb n {μ | (fun k : A => mult μ k) ∈ F} =
      (model (scale n)).real ({ω | (fun k : A => ω k) ∈ F} ∩ sizeSet n) /
        (model (scale n)).real (sizeSet n) := fun F => partProb_eq ht n {ω | (fun k : A => ω k) ∈ F}
  set t := scale n with htdef
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs2 : √t * √t = t := Real.mul_self_sqrt ht.le
  have hδ := delta_nonneg ht A
  have hSpos := sizeSet_pos ht n
  have hP1 : ∀ F : Set (A → ℕ), partProb n {μ | (fun k : A => mult μ k) ∈ F} ≤ 1 := fun F => by
    rw [hpe, div_le_one hSpos]; exact measureReal_mono Set.inter_subset_right
  have hP0 : ∀ F : Set (A → ℕ), 0 ≤ partProb n {μ | (fun k : A => mult μ k) ∈ F} := fun F => by
    rw [hpe]; positivity
  by_cases hsmall : condC * (delta t A + √t) ≤ 1
  swap
  · push Not at hsmall
    refine le_trans ?_ hsmall.le
    have h1 := measureReal_le_one (μ := model t) (s := {ω | (fun k : A => ω k) ∈ E})
    have h2 := measureReal_nonneg (μ := model t) (s := {ω | (fun k : A => ω k) ∈ E})
    rw [abs_le]; constructor <;> linarith [hP0 E, hP1 E]
  have hsmall' : condC * √t ≤ 1 := by unfold condC at *; nlinarith
  have hsmall0 := hsmall
  unfold condC at hsmall
  have hs3 : √t ≤ 1 / 10 ^ 21 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hδ3 : delta t A ≤ 1 / 1000 := by nlinarith
  have ht1 : t ≤ 1 / 10 ^ 21 * √t := by nlinarith
  have ht2 : t ≤ 1 / 1000 := by nlinarith
  obtain ⟨N, h1, h2, h3, h4⟩ := ((size_central hn ht2).and ((eventually_ge_atTop ⌊2 / t⌋₊).and
    ((eventually_ge_atTop n).and (eventually_ge_atTop (A.sup id))))).exists
  have hAN : A ⊆ Finset.Icc 1 N := fun k hk => Finset.mem_Icc.2
    ⟨Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hk), (Finset.le_sup (f := id) hk).trans h4⟩
  set I := Finset.Icc 1 N \ A with hI
  have hDI : Dense t I := dense_sdiff ht hδ3 h2
  have hvT := varS_ge ht ht2 hDI
  have hvT0 : 0 < varS t I := lt_of_lt_of_le (by positivity) hvT
  have hvadd : varS t (Finset.Icc 1 N) = varS t I + ∑ k ∈ A, varW t k := by
    rw [varS, varS, hI, Finset.sum_sdiff hAN]
  have hwA : 0 ≤ ∑ k ∈ A, varW t k := Finset.sum_nonneg fun k _ => varW_nonneg k
  have hwA2 : t ^ 3 * ∑ k ∈ A, varW t k ≤ delta t A := by
    unfold delta
    have : 0 ≤ t * ((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card : ℝ) := by positivity
    linarith
  have hvS0 : 0 < varS t (Finset.Icc 1 N) := by rw [hvadd]; linarith
  rw [← htdef] at h1
  set gS := 1 / √(2 * π * varS t (Finset.Icc 1 N)) with hgS
  set gT := 1 / √(2 * π * varS t I) with hgT
  have hgS0 : 0 < gS := by positivity
  have hgT0 : 0 < gT := by positivity
  have h5 := sqrt_var_le ht hvS0 (varS_le ht (by simp))
  rw [← hgS] at h5
  -- ratio of the two standard deviations
  have hratio : gT ≤ gS * (1 + 16 * delta t A) := by
    have e : varS t (Finset.Icc 1 N) ≤ (1 + 16 * delta t A) ^ 2 * varS t I := by
      have h6 : ∑ k ∈ A, varW t k ≤ 16 * delta t A * varS t I := by
        calc ∑ k ∈ A, varW t k = 16 * (t ^ 3 * ∑ k ∈ A, varW t k) * (1 / (16 * t ^ 3)) := by
              field_simp
          _ ≤ 16 * delta t A * varS t I := by gcongr
      rw [hvadd]; nlinarith [sq_nonneg (16 * delta t A), mul_nonneg (sq_nonneg (16 * delta t A)) hvT0.le,
        mul_nonneg hδ hvT0.le]
    have e2 : √(2 * π * varS t (Finset.Icc 1 N)) ≤ (1 + 16 * delta t A) * √(2 * π * varS t I) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Real.pi_pos]
    rw [hgS, hgT, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hM : ∀ m : ℤ, (model t).real {ω | (wsum I ω : ℤ) = m} ≤ gT + localC * t ^ 2 := fun m => by
    have h6 := (abs_le.1 (local_estimate ht ht2 hDI m)).2
    have h7 := gaussPt_le (μ := meanS t I) (m := m) hvT0
    linarith
  have ht4 : t ^ 2 ≤ √t * (15 * gS) := by
    calc t ^ 2 = √t * (t * √t) := by nlinarith
      _ ≤ _ := by gcongr
  have hMS : gT + localC * t ^ 2 ≤
      (1 + condC * (delta t A + √t)) * (model t).real (sizeSet n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1
      (by unfold condC; positivity : 0 ≤ 1 + condC * (delta t A + √t)))
    have h8 : gS * (1 - 10 ^ 19 * √t) ≤ gS * (1 - 200 * t) - (localC + 1) * t ^ 2 := by
      unfold localC
      nlinarith [mul_pos hgS0 hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h8
      (by unfold condC; positivity : 0 ≤ 1 + condC * (delta t A + √t)))
    have h9 : gT + localC * t ^ 2 ≤ gS * (1 + 16 * delta t A + 10 ^ 19 * √t) := by
      unfold localC; nlinarith [mul_pos hgS0 hs]
    refine h9.trans ?_
    rw [← mul_assoc, mul_comm _ gS, mul_assoc]
    gcongr
    unfold condC
    nlinarith [mul_nonneg hδ hs.le]
  have hsum : ∀ ω ∈ sizeSet n, wsum A ω + wsum I ω = n := by
    rintro _ ⟨μ, rfl⟩
    rw [wsum, wsum, hI, add_comm, Finset.sum_sdiff hAN]
    exact sum_mult μ h3
  have hone : ∀ F : Set (A → ℕ), partProb n {μ | (fun k : A => mult μ k) ∈ F} ≤
      (model t).real {ω | (fun k : A => ω k) ∈ F} + condC * (delta t A + √t) := by
    intro F
    have h6 := joint_le (t := t) Finset.disjoint_sdiff hM hsum F
    rw [hpe, div_le_iff₀ hSpos]
    refine h6.trans ?_
    have h7 := measureReal_le_one (μ := model t) (s := {ω | (fun k : A => ω k) ∈ F})
    have h8 := measureReal_nonneg (μ := model t) (s := {ω | (fun k : A => ω k) ∈ F})
    have h10 : 0 ≤ condC * (delta t A + √t) := by unfold condC; positivity
    calc _ ≤ (1 + condC * (delta t A + √t)) * (model t).real (sizeSet n) *
          (model t).real {ω | (fun k : A => ω k) ∈ F} := by gcongr
      _ = ((model t).real {ω | (fun k : A => ω k) ∈ F} + condC * (delta t A + √t) *
          (model t).real {ω | (fun k : A => ω k) ∈ F}) * (model t).real (sizeSet n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_of_le_one_right h10 h7) _) hSpos.le
  have hcomplP : partProb n {μ | (fun k : A => mult μ k) ∈ Eᶜ} =
      1 - partProb n {μ | (fun k : A => mult μ k) ∈ E} := by
    rw [hpe, hpe, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hSpos.ne']
    have hm : MeasurableSet {ω : ℕ → ℕ | (fun k : A => ω k) ∈ E} :=
      (show Measurable fun (ω : ℕ → ℕ) (k : A) => ω k by fun_prop) (Set.to_countable E).measurableSet
    have := measureReal_inter_add_sdiff (μ := model t) (s := sizeSet n) hm
    rw [← this, add_comm]
    congr 2
    · rw [Set.inter_comm]
    · ext ω; simp [and_comm]
  have hcomplM : (model t).real {ω | (fun k : A => ω k) ∈ Eᶜ} =
      1 - (model t).real {ω | (fun k : A => ω k) ∈ E} := by
    have hm : MeasurableSet {ω : ℕ → ℕ | (fun k : A => ω k) ∈ E} :=
      (show Measurable fun (ω : ℕ → ℕ) (k : A) => ω k by fun_prop) (Set.to_countable E).measurableSet
    rw [← probReal_compl_eq_one_sub hm]; rfl
  have h10 := hone E
  have h11 := hone Eᶜ
  rw [hcomplP, hcomplM] at h11
  rw [abs_le]
  constructor <;> linarith

end ErdosTuranConjugacyClassOrders
