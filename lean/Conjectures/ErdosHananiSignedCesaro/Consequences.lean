import Conjectures.ErdosHananiSignedCesaro.Example
import Conjectures.ErdosHananiSignedCesaro.FullRange

/-!
# The theorem of §1, Problem 4 and the 1961 signing conjecture

Consequences of `full_range`: the theorem in terms of the indices `n i` of the positive terms, its
rescaling, the negative answers to both parts of Problem 4 of Erdős and Hanani (1962), the negation
of the signing conjecture recorded by Erdős in 1961 and its equivalence with part (b) at `γ = 0`
for sequences with full support, and the identity (1).
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology Asymptotics

/-! ### The theorem in terms of the positive terms -/

/-- **Theorem of §1.**  For `0 ≤ γ < 1` there is a sequence of natural numbers with positive terms
exactly at the indices `n 0 < n 1 < …`, with `SC = 2ℤ` and `a (n i) = o (n i ^ (1 - γ))`.  At
`γ = 0` the indices are all positive integers; for `γ > 0` the gaps are `o (n i ^ γ)`. -/
theorem main_theorem (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ,
      IsLSeries 1 (fun j => (a j : ℝ)) n ∧ Tendsto n atTop atTop ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers ∧
      (fun i => (a (n i) : ℝ)) =o[atTop] (fun i => (n i : ℝ) ^ (1 - γ)) ∧
      (γ = 0 → n = Nat.succ) ∧
      (0 < γ → (fun i => (n (i + 1) : ℝ) - n i) =o[atTop] (fun i => (n i : ℝ) ^ γ)) := by
  obtain ⟨B, hSC, hsize, hfull, hgap⟩ := full_range γ h0 h1
  obtain ⟨n, hL, hn, hne, hnext, hzero⟩ :
      ∃ n : ℕ → ℕ, IsLSeries 1 B.rseq n ∧ Tendsto n atTop atTop ∧ (∀ i, B.seq (n i) ≠ 0) ∧
        (∀ i m, n i < m → B.seq m ≠ 0 → n (i + 1) ≤ m) ∧ (γ = 0 → n = Nat.succ) := by
    rcases h0.eq_or_lt with h | h
    · have hpos := hfull h.symm
      refine ⟨Nat.succ, ⟨one_pos, fun _ _ => Nat.succ_lt_succ, Nat.succ_pos, fun j => ?_,
        fun i => ?_, fun j hj => ?_⟩, tendsto_add_atTop_nat 1, fun i => hpos _ i.succ_pos,
        fun i m hm _ => hm, fun _ => rfl⟩
      · exact Nat.cast_nonneg _
      · exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (hpos _ i.succ_pos))
      · have : j = 0 := by
          by_contra h'
          exact hj ⟨j - 1, by omega⟩
        simp [this, Blocks.rseq, Blocks.seq_zero]
    · obtain ⟨n, hL, hn, hne, hnext⟩ := B.exists_support
      exact ⟨n, hL, hn, hne, hnext, fun h' => by linarith⟩
  refine ⟨B.seq, n, hL, hn, hSC, ?_, hzero, fun hγ => ?_⟩
  · refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hn.eventually (hsize ε hε)] with i hi
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  · refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hn.eventually (hgap hγ ε hε)] with i hi
    obtain ⟨j', h2, h3, h4⟩ := hi (hne i)
    have h5 : (n (i + 1) : ℝ) ≤ j' := by exact_mod_cast hnext i j' h2 h3
    have h6 : (n i : ℝ) ≤ n (i + 1) := by exact_mod_cast (hL.2.1 i.lt_succ_self).le
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h6),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    linarith

/-- **Full support** (the case `γ = 0`): positive integers `a j = o(j)` with `SC = 2ℤ`. -/
theorem full_support :
    ∃ a : ℕ → ℕ, IsLSeries 1 (fun j => (a j : ℝ)) Nat.succ ∧
      (fun j => (a j : ℝ)) =o[atTop] (fun j => (j : ℝ)) ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers := by
  obtain ⟨B, hSC, hsize, hfull, _⟩ := full_range 0 le_rfl zero_lt_one
  have hpos := hfull rfl
  refine ⟨B.seq, ⟨one_pos, fun _ _ => Nat.succ_lt_succ, Nat.succ_pos,
    fun j => Nat.cast_nonneg _, fun i => ?_, fun j hj => ?_⟩, ?_, hSC⟩
  · exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (hpos _ i.succ_pos))
  · have : j = 0 := by
      by_contra h'
      exact hj ⟨j - 1, by omega⟩
    simp [this, Blocks.seq_zero]
  · refine isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [hsize ε hε] with j hj
    rw [sub_zero, Real.rpow_one] at hj
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- The example of §2 at `γ = 9 / 16`: gaps `o (n i ^ (9 / 16))` and terms `o (n i ^ (7 / 16))`. -/
theorem short_example_isLittleO :
    ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ, IsLSeries 1 (fun j => (a j : ℝ)) n ∧
      (fun i => (n (i + 1) : ℝ) - n i) =o[atTop] (fun i => (n i : ℝ) ^ ((9 : ℝ) / 16)) ∧
      (fun i => (a (n i) : ℝ)) =o[atTop] (fun i => (n i : ℝ) ^ ((7 : ℝ) / 16)) ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers := by
  obtain ⟨a, n, hL, hn, hgap, hsize, hSC⟩ := short_example
  have hsmall : ∀ p q c : ℝ, p < q → 0 ≤ c → ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) →
      (∀ i, f i ≤ c * (n i : ℝ) ^ p) → f =o[atTop] fun i => (n i : ℝ) ^ q := by
    intro p q c hpq hc f hf0 hf
    have h1 : f =O[atTop] fun i => (n i : ℝ) ^ p := by
      refine IsBigO.of_bound c (Eventually.of_forall fun i => ?_)
      rw [Real.norm_of_nonneg (hf0 i),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact hf i
    refine h1.trans_isLittleO (IsLittleO.comp_tendsto (k := fun i => (n i : ℝ))
      (f := fun x : ℝ => x ^ p) (g := fun x : ℝ => x ^ q) ?_ (tendsto_natCast_atTop_atTop.comp hn))
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx h
      exact absurd h (Real.rpow_pos_of_pos hx _).ne'
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [neg_sub, Real.rpow_sub hx]
  refine ⟨a, n, hL, ?_, ?_, hSC⟩
  · refine hsmall (1 / 2) (9 / 16) 2 (by norm_num) zero_le_two _ (fun i => ?_) hgap
    exact sub_nonneg.mpr (by exact_mod_cast (hL.2.1 i.lt_succ_self).le)
  · refine hsmall (3 / 8) (7 / 16) 1 (by norm_num) zero_le_one _ (fun i => Nat.cast_nonneg _)
      fun i => ?_
    rw [one_mul]
    exact hsize i

/-! ### Rescaling -/

lemma cesaroMean_const_mul (c : ℝ) (a ε : ℕ → ℝ) (N : ℕ) :
    cesaroMean (fun j => c * a j) ε N = c * cesaroMean a ε N := by
  unfold cesaroMean sumPartial partialSum
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- `SC(c a) = c · SC(a)` for `c ≠ 0`. -/
lemma cesaroAttainable_const_mul {c : ℝ} (hc : c ≠ 0) (a : ℕ → ℝ) :
    cesaroAttainable (fun j => c * a j) = (fun t => c * t) '' cesaroAttainable a := by
  ext t
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨t / c, ⟨ε, hε, ?_⟩, mul_div_cancel₀ _ hc⟩
    refine (h.div_const c).congr fun N => ?_
    rw [cesaroMean_const_mul, mul_div_cancel_left₀ _ hc]
  · rintro ⟨u, ⟨ε, hε, h⟩, rfl⟩
    exact ⟨ε, hε, (h.const_mul c).congr fun N => (cesaroMean_const_mul c a ε N).symm⟩

/-- **Any lower bound.**  For `c ≥ δ > 0`, multiplying a sequence with lower bound `1` and
`SC = 2ℤ` by `c` gives lower bound `δ` and `SC = 2cℤ`, a nonempty proper subset of `ℝ`. -/
theorem rescale {a : ℕ → ℝ} {n : ℕ → ℕ} (h : IsLSeries 1 a n)
    (hSC : cesaroAttainable a = evenIntegers) {δ c : ℝ} (hδ : 0 < δ) (hc : δ ≤ c) :
    IsLSeries δ (fun j => c * a j) n ∧
      cesaroAttainable (fun j => c * a j) = Set.range (fun z : ℤ => 2 * c * z) ∧
      (cesaroAttainable (fun j => c * a j)).Nonempty ∧
      cesaroAttainable (fun j => c * a j) ≠ Set.univ := by
  have hc0 : 0 < c := hδ.trans_le hc
  obtain ⟨_, hmono, hpos, hnonneg, hlow, hzero⟩ := h
  have e : cesaroAttainable (fun j => c * a j) = Set.range (fun z : ℤ => 2 * c * z) := by
    rw [cesaroAttainable_const_mul hc0.ne', hSC, evenIntegers, ← Set.range_comp]
    congr 1
    funext z
    simp only [Function.comp_apply]
    ring
  refine ⟨⟨hδ, hmono, hpos, fun j => mul_nonneg hc0.le (hnonneg j), fun i => ?_, fun j hj => by
    simp [hzero j hj]⟩, e, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hlow i) hc0.le
    linarith
  · rw [e]; exact Set.range_nonempty _
  · rw [e]
    intro h'
    have : c ∈ Set.range (fun z : ℤ => 2 * c * z) := h' ▸ Set.mem_univ c
    obtain ⟨z, hz⟩ := this
    have h1 : (2 : ℝ) * z = 1 := by
      refine mul_left_cancel₀ hc0.ne' ?_
      linear_combination hz
    have h2 : 2 * z = 1 := by exact_mod_cast h1
    omega

/-! ### Problem 4 of Erdős and Hanani -/

lemma one_not_mem_evenIntegers : (1 : ℝ) ∉ evenIntegers := by
  rintro ⟨z, hz⟩
  change 2 * (z : ℝ) = 1 at hz
  have h : 2 * z = 1 := by exact_mod_cast hz
  omega

lemma evenIntegers_not_trivial : ¬ (evenIntegers = ∅ ∨ evenIntegers = Set.univ) := by
  rintro (h | h)
  · have : (0 : ℝ) ∈ evenIntegers := ⟨0, by simp⟩
    rwa [h] at this
  · exact one_not_mem_evenIntegers (h ▸ Set.mem_univ _)

/-- **Problem 4(a) has a negative answer for every `0 < γ < 1`.** -/
theorem problem_four_a_false (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) :
    ¬ ∀ (δ : ℝ) (a : ℕ → ℝ) (n : ℕ → ℕ), IsLSeries δ a n →
      (fun i => (n (i + 1) : ℝ) - n i) =o[atTop] (fun i => (n i : ℝ) ^ γ) →
      (fun i => a (n i)) =O[atTop] (fun i => (n i : ℝ) ^ (1 - γ)) →
      cesaroAttainable a = ∅ ∨ cesaroAttainable a = Set.univ := by
  intro h
  obtain ⟨a, n, hL, _, hSC, hsize, _, hgap⟩ := main_theorem γ h0.le h1
  exact evenIntegers_not_trivial (hSC ▸ h 1 _ n hL (hgap h0) hsize.isBigO)

/-- **Problem 4(b) has a negative answer for every `0 ≤ γ < 1`.** -/
theorem problem_four_b_false (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ¬ ∀ (δ : ℝ) (a : ℕ → ℝ) (n : ℕ → ℕ), IsLSeries δ a n →
      (fun i => (n (i + 1) : ℝ) - n i) =O[atTop] (fun i => (n i : ℝ) ^ γ) →
      (fun i => a (n i)) =o[atTop] (fun i => (n i : ℝ) ^ (1 - γ)) →
      cesaroAttainable a = ∅ ∨ cesaroAttainable a = Set.univ := by
  intro h
  obtain ⟨a, n, hL, _, hSC, hsize, hzero, hgap⟩ := main_theorem γ h0 h1
  refine evenIntegers_not_trivial (hSC ▸ h 1 _ n hL ?_ hsize)
  rcases h0.eq_or_lt with h' | h'
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun i => ?_)
    rw [hzero h'.symm, ← h']
    simp
  · exact (hgap h').isBigO

/-! ### The signing conjecture of 1961 -/

/-- The signing conjecture recorded by Erdős (1961, IV.10): if `|b n| > c > 0` and `∑ b n` has a
finite Cesàro sum, then every real number is the Cesàro sum of `∑ ε n b n` for some signs. -/
def SigningConjecture : Prop :=
  ∀ b : ℕ → ℝ, (∃ c : ℝ, 0 < c ∧ ∀ n, 0 < n → c < |b n|) →
    (∃ t : ℝ, Tendsto (cesaroMean b fun _ => 1) atTop (𝓝 t)) →
    ∀ t : ℝ, t ∈ cesaroAttainable b

/-- Part (b) of Problem 4 at `γ = 0`, restricted to sequences with full support. -/
def FullSupportPartB : Prop :=
  ∀ (δ : ℝ) (a : ℕ → ℝ), IsLSeries δ a Nat.succ →
    (fun j => a j) =o[atTop] (fun j => (j : ℝ)) →
    cesaroAttainable a = ∅ ∨ cesaroAttainable a = Set.univ

lemma cesaroMean_congr {a a' ε ε' : ℕ → ℝ} (h : ∀ j, 0 < j → ε j * a j = ε' j * a' j) :
    cesaroMean a ε = cesaroMean a' ε' := by
  funext N
  unfold cesaroMean sumPartial partialSum
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun k _ => sum_congr rfl fun j hj => h j ?_)
  exact (mem_Icc.mp hj).1

/-- Changing the signs of the terms does not change the attainable set. -/
lemma cesaroAttainable_eq_of_signs {a b σ : ℕ → ℝ} (hσ : IsSign σ) (h : ∀ j, 0 < j → b j = σ j * a j) :
    cesaroAttainable b = cesaroAttainable a := by
  have hsq : ∀ j, σ j * σ j = 1 := fun j => by rcases hσ j with h | h <;> simp [h]
  have hmul : ∀ ε, IsSign ε → IsSign fun j => ε j * σ j := by
    intro ε hε j
    rcases hε j with h | h <;> rcases hσ j with h' | h' <;> simp [h, h']
  ext t
  constructor
  · rintro ⟨ε, hε, ht⟩
    refine ⟨_, hmul ε hε, ?_⟩
    rwa [cesaroMean_congr (a' := b) (ε' := ε) fun j hj => by rw [h j hj]; ring]
  · rintro ⟨ε, hε, ht⟩
    refine ⟨_, hmul ε hε, ?_⟩
    rwa [cesaroMean_congr (a' := a) (ε' := ε) fun j hj => by
      rw [h j hj]; linear_combination (ε j * a j) * hsq j]

/-- If the Cesàro means of a series converge, then its terms are `o(n)`. -/
lemma isLittleO_of_tendsto_cesaroMean {b ε : ℕ → ℝ} {t : ℝ}
    (h : Tendsto (cesaroMean b ε) atTop (𝓝 t)) :
    (fun n => ε n * b n) =o[atTop] (fun n => (n : ℝ)) := by
  set s := partialSum b ε with hs
  set F := sumPartial b ε with hF
  have hpred : Tendsto (fun n : ℕ => n - 1) atTop atTop := tendsto_sub_atTop_nat 1
  have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self this]
  -- `F (n - 1) / n → t`
  have hF1 : Tendsto (fun n : ℕ => F (n - 1) / n) atTop (𝓝 t) := by
    have h1 := (h.comp hpred).mul hratio
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - 1 ≠ 0 by omega)
    change F (n - 1) / ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / n) = _
    rw [div_mul_div_cancel₀ h2]
  have hsn : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 0) := by
    have h1 := h.sub hF1
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change F n / n - F (n - 1) / n = s n / n
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : F (m + 1) = F m + s (m + 1) := by
      rw [hF, hs]; exact sum_Icc_succ_top (by omega) _
    rw [Nat.add_sub_cancel, this]
    ring
  have hsn1 : Tendsto (fun n : ℕ => s (n - 1) / n) atTop (𝓝 0) := by
    have h1 := (hsn.comp hpred).mul hratio
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - 1 ≠ 0 by omega)
    change s (n - 1) / ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / n) = _
    rw [div_mul_div_cancel₀ h2]
  have hdiff := hsn.sub hsn1
  rw [sub_zero] at hdiff
  refine (isLittleO_iff_tendsto' ?_).mpr (hdiff.congr' ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have : (n : ℝ) ≠ 0 := by positivity
    exact absurd h0 this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : s (m + 1) = s m + ε (m + 1) * b (m + 1) := by
      rw [hs]; exact sum_Icc_succ_top (by omega) _
    rw [Nat.add_sub_cancel, this]
    ring

/-- The signing conjecture is equivalent to part (b) at `γ = 0` for full support. -/
theorem signingConjecture_iff : SigningConjecture ↔ FullSupportPartB := by
  constructor
  · intro hC δ a hL _
    rcases Set.eq_empty_or_nonempty (cesaroAttainable a) with h | ⟨t, ε, hε, ht⟩
    · exact Or.inl h
    refine Or.inr ?_
    have hlow : ∀ n, 0 < n → δ ≤ a n := by
      intro n hn
      have := hL.2.2.2.2.1 (n - 1)
      rwa [show Nat.succ (n - 1) = n by omega] at this
    set b : ℕ → ℝ := fun j => ε j * a j with hb
    have hSC : cesaroAttainable b = cesaroAttainable a :=
      cesaroAttainable_eq_of_signs hε fun j _ => rfl
    rw [← hSC, Set.eq_univ_iff_forall]
    refine hC b ⟨δ / 2, half_pos hL.1, fun n hn => ?_⟩ ⟨t, ?_⟩
    · have h1 : |ε n| = 1 := by rcases hε n with h | h <;> simp [h]
      rw [hb, abs_mul, h1, one_mul, abs_of_nonneg (hL.2.2.2.1 n)]
      exact (half_lt_self hL.1).trans_le (hlow n hn)
    · rwa [cesaroMean_congr (a' := a) (ε' := ε) fun j _ => by rw [hb, one_mul]]
  · rintro hP b ⟨c, hc, hb⟩ ⟨t, ht⟩ u
    -- the absolute values, with `0` at index `0`
    set a : ℕ → ℝ := fun j => if j = 0 then 0 else |b j| with ha
    set σ : ℕ → ℝ := fun j => if b j < 0 then -1 else 1 with hσ
    have hσs : IsSign σ := fun j => by
      simp only [hσ]; split_ifs <;> simp
    have hba : ∀ j, 0 < j → b j = σ j * a j := by
      intro j hj
      simp only [hσ, ha]
      rw [ite_eq_right (show j ≠ 0 by omega)]
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.mp h), one_mul]
    have hSC : cesaroAttainable b = cesaroAttainable a := cesaroAttainable_eq_of_signs hσs hba
    have htmem : t ∈ cesaroAttainable a :=
      ⟨σ, hσs, by
        rwa [cesaroMean_congr (a' := b) (ε' := fun _ => 1) fun j hj => by rw [one_mul, ← hba j hj]]⟩
    have hL : IsLSeries c a Nat.succ := by
      refine ⟨hc, fun _ _ => Nat.succ_lt_succ, Nat.succ_pos, fun j => ?_, fun i => ?_,
        fun j hj => ?_⟩
      · simp only [ha]; split_ifs <;> positivity
      · simp only [ha]
        rw [ite_eq_right (Nat.succ_ne_zero i)]
        exact (hb _ i.succ_pos).le
      · have : j = 0 := by
          by_contra h'
          exact hj ⟨j - 1, by omega⟩
        simp [ha, this]
    have ho : (fun j => a j) =o[atTop] (fun j => (j : ℝ)) := by
      have h1 := (isLittleO_of_tendsto_cesaroMean ht).norm_left
      refine h1.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with j hj
      simp only [ha, one_mul, Real.norm_eq_abs]
      rw [ite_eq_right (show j ≠ 0 by omega)]
    rcases hP c a hL ho with h | h
    · rw [h] at htmem; exact absurd htmem (Set.notMem_empty _)
    · rw [hSC, h]; exact Set.mem_univ _

/-- **The signing conjecture of 1961 is false.** -/
theorem signingConjecture_false : ¬ SigningConjecture := by
  rw [signingConjecture_iff]
  intro h
  obtain ⟨a, hL, ho, hSC⟩ := full_support
  exact evenIntegers_not_trivial (hSC ▸ h 1 _ hL ho)

/-! ### Identity (1) -/

/-- The identity (1) of §1: `2 σ_{2N} - σ_N = s_N + ∑_{u < N} ε_{N+1+u} a_{N+1+u} (1 - u / N)`. -/
theorem identity_one (a ε : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    2 * cesaroMean a ε (2 * N) - cesaroMean a ε N
      = partialSum a ε N
        + ∑ u ∈ range N, ε (N + 1 + u) * a (N + 1 + u) * (1 - (u : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hs : ∀ m, partialSum a ε (N + m)
      = partialSum a ε N + ∑ u ∈ range m, ε (N + 1 + u) * a (N + 1 + u) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : partialSum a ε (N + (m + 1))
          = partialSum a ε (N + m) + ε (N + 1 + m) * a (N + 1 + m) := by
        rw [show N + 1 + m = N + m + 1 by omega]
        exact sum_Icc_succ_top (by omega) _
      rw [this, ih, sum_range_succ, add_assoc]
  have hF : ∀ m, sumPartial a ε (N + m) = sumPartial a ε N + m * partialSum a ε N
      + ∑ u ∈ range m, ε (N + 1 + u) * a (N + 1 + u) * ((m : ℝ) - u) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : sumPartial a ε (N + (m + 1))
          = sumPartial a ε (N + m) + partialSum a ε (N + (m + 1)) :=
        sum_Icc_succ_top (show 1 ≤ N + m + 1 by omega) _
      rw [this, ih, hs (m + 1)]
      have e : ∑ u ∈ range (m + 1), ε (N + 1 + u) * a (N + 1 + u) * (((m + 1 : ℕ) : ℝ) - u)
          = (∑ u ∈ range m, ε (N + 1 + u) * a (N + 1 + u) * ((m : ℝ) - u))
            + ∑ u ∈ range (m + 1), ε (N + 1 + u) * a (N + 1 + u) := by
        rw [sum_range_succ, sum_range_succ (fun u => ε (N + 1 + u) * a (N + 1 + u)), ← add_assoc,
          ← sum_add_distrib]
        congr 1
        · exact sum_congr rfl fun u _ => by push_cast; ring
        · push_cast; ring
      rw [e]
      push_cast
      ring
  unfold cesaroMean
  rw [two_mul N, hF N]
  have e : ∑ u ∈ range N, ε (N + 1 + u) * a (N + 1 + u) * (1 - (u : ℝ) / N)
      = (∑ u ∈ range N, ε (N + 1 + u) * a (N + 1 + u) * ((N : ℝ) - u)) / N := by
    rw [sum_div]
    exact sum_congr rfl fun u _ => by field_simp
  rw [e]
  push_cast
  field_simp
  ring

end ErdosHananiSignedCesaro
