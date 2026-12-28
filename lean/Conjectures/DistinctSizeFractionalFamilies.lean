import Conjectures.DistinctSizeFractionalFamilies.UpperBound
import Conjectures.DistinctSizeFractionalFamilies.LowerBound
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Closed fractional intersecting families with distinct sizes

For a rational `θ` with `0 < θ < 1`, a family of subsets of an `n`-element set is `r`-closed
`θ`-intersecting if every `q` distinct members, `2 ≤ q ≤ r`, have a common intersection of size
`θ |A|` for one of these members `A`. `maxFamily r θ n` is the largest number of members of such a
family whose members have pairwise distinct sizes.

* `maxFamily_bounds` (Theorem 1): for every `θ` there are `c, C > 0` and `n₀` such that
  `c √(n log log n) ≤ maxFamily r θ n ≤ C √(n log log n)` for all `r ≥ 3` and `n ≥ n₀`.
* `exists_family_closed_for_all`: the lower bound is attained by families that are `r`-closed for
  every `r` at once.
* `not_isBigO_sqrt` and `isLittleO_id`: the answer to Question 4.4 of Balachandran, Bhattacharya,
  Kher, Mathew and Sankarnarayanan is no, and the answer to Question 4.5 is yes, for `r ≥ 3`.
* `exceptional_card_le` (Theorem 2): a family with distinct sizes, all of whose members are
  exceptional, has at most `2 √(3 (1 - θ) n / θ) + 1` members.
-/

namespace DistinctSizeFractionalFamilies

open Filter Asymptotics

/-- For `n ≥ 16` the double logarithm is at least `1`. -/
theorem one_le_log_log {n : ℕ} (hn : 16 ≤ n) :
    Real.exp 1 ≤ Real.log n ∧ 1 ≤ Real.log (Real.log n) := by
  have h1 : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_gt_d9
  have h4 := Real.exp_one_lt_d9
  have h5 : Real.exp 1 ≤ Real.log n := by linarith
  exact ⟨h5, (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h5)).2 h5⟩

/-- **Upper bound of Theorem 1**, with one constant for all `r ≥ 3` and all `n ≥ 16`. -/
theorem upper_bound {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 3, ∀ n ≥ 16,
      (maxFamily r θ n : ℝ) ≤ C * √(n * Real.log (Real.log n)) := by
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hθ1R : (0 : ℝ) < 1 - θ := sub_pos.2 (by exact_mod_cast hθ1)
  refine ⟨√(182 / (1 - θ)) + 2 * √(3 * (1 - θ) / θ) + 2, by positivity, fun r hr n hn => ?_⟩
  obtain ⟨h1, h2⟩ := one_le_log_log hn
  have he := Real.add_one_le_exp (1 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨F, hF, hd, hc⟩ := maxFamily_attained r θ n
  have hup := upper_bound_explicit hθ hθ1 hr F hF hd
  rw [hc, Fintype.card_fin] at hup
  set l := Real.log (Real.log n) with hl
  have hpsi : psi n ≤ 44 * l := by
    have h3 : Real.log (1 + Real.log n) ≤ Real.log (Real.log n ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at h3
    push_cast at h3
    unfold psi
    linarith
  have hnl : (n : ℝ) ≤ n * l := le_mul_of_one_le_right (by linarith) h2
  have a1 : √(2 * (3 + 2 * psi n) * n / (1 - θ)) ≤ √(182 / (1 - θ)) * √(n * l) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hθ1R.le)
    nlinarith
  have a2 : √(3 * (1 - θ) * n / θ) ≤ √(3 * (1 - θ) / θ) * √(n * l) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hθR.le)
    exact mul_le_mul_of_nonneg_left hnl (by positivity)
  have a3 : 1 ≤ √(n * l) := Real.one_le_sqrt.2 (by linarith)
  linarith

/-- The lower bound of Theorem 1 is attained by families of subsets of `Fin n` with distinct sizes
that are `r`-closed `θ`-intersecting for every `r` at once. -/
theorem exists_family_closed_for_all {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ F : Finset (Finset (Fin n)),
      DistinctSizes F ∧ (∀ r, IsClosedIntersecting θ r F) ∧
      c * √(n * Real.log (Real.log n)) ≤ F.card :=
  lower_bound hθ hθ1

/-- **Theorem 1.** For every rational `θ ∈ (0, 1)` the largest size of an `r`-closed
`θ`-intersecting family with distinct sizes on `n` points has order `√(n log log n)`, with constants
that do not depend on `r ≥ 3`. -/
theorem maxFamily_bounds {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ r ≥ 3, ∀ n ≥ n₀,
      c * √(n * Real.log (Real.log n)) ≤ maxFamily r θ n ∧
      (maxFamily r θ n : ℝ) ≤ C * √(n * Real.log (Real.log n)) := by
  obtain ⟨c, hc, n₀, hl⟩ := lower_bound hθ hθ1
  obtain ⟨C, hC, hu⟩ := upper_bound hθ hθ1
  refine ⟨c, C, hc, hC, max n₀ 16, fun r hr n hn => ⟨?_, hu r hr n (le_of_max_le_right hn)⟩⟩
  obtain ⟨F, hF1, hF2, hF3⟩ := hl n (le_of_max_le_left hn)
  exact hF3.trans (by exact_mod_cast le_maxFamily (hF2 r) hF1)

/-- Theorem 1 in asymptotic notation, for fixed `r ≥ 3`. -/
theorem maxFamily_isTheta {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) {r : ℕ} (hr : 3 ≤ r) :
    (fun n : ℕ => (maxFamily r θ n : ℝ)) =Θ[atTop]
      fun n : ℕ => √(n * Real.log (Real.log n)) := by
  obtain ⟨c, C, hc, -, n₀, h⟩ := maxFamily_bounds hθ hθ1
  constructor
  · refine IsBigO.of_bound C (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (h r hr n hn).2
  · refine IsBigO.of_bound c⁻¹ (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact (h r hr n hn).1

theorem tendsto_log_log : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Answer to Question 4.4: no.** For `r ≥ 3` the maximum is not `O(√n)`. -/
theorem not_isBigO_sqrt {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) {r : ℕ} (hr : 3 ≤ r) :
    ¬ (fun n : ℕ => (maxFamily r θ n : ℝ)) =O[atTop] fun n : ℕ => √(n : ℝ) := by
  intro hO
  obtain ⟨C, hC, hb⟩ := hO.exists_pos
  obtain ⟨c, C', hc, -, n₀, h⟩ := maxFamily_bounds hθ hθ1
  obtain ⟨n, h1, h2, h3, h4⟩ := (hb.bound.and ((eventually_ge_atTop n₀).and
    ((eventually_ge_atTop 1).and (tendsto_log_log.eventually_gt_atTop ((C / c) ^ 2))))).exists
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have h5 := ((h r hr n h2).1).trans h1
  rw [Real.sqrt_mul hn.le, mul_left_comm, mul_comm C] at h5
  have h6 := le_of_mul_le_mul_left h5 (Real.sqrt_pos.2 hn)
  have h7 : C / c < √(Real.log (Real.log n)) := Real.lt_sqrt_of_sq_lt h4
  rw [div_lt_iff₀ hc] at h7
  linarith

/-- **Answer to Question 4.5: yes.** For `r ≥ 3` the maximum is `o(n)`. -/
theorem isLittleO_id {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) {r : ℕ} (hr : 3 ≤ r) :
    (fun n : ℕ => (maxFamily r θ n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
  refine (maxFamily_isTheta hθ hθ1 hr).1.trans_isLittleO (IsLittleO.of_bound fun ε hε => ?_)
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show 0 < ε ^ 2 by positivity)
  filter_upwards [hlog, eventually_ge_atTop 16] with n h1 hn
  obtain ⟨h2, h3⟩ := one_le_log_log hn
  have hl : 0 < Real.log n := (Real.exp_pos 1).trans_le h2
  simp only [Function.comp, id] at h1
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h4 : Real.log (Real.log n) ≤ Real.log n := by
    have := Real.log_le_sub_one_of_pos hl; linarith
  calc (n : ℝ) * Real.log (Real.log n) ≤ n * (ε ^ 2 * n) :=
        mul_le_mul_of_nonneg_left (h4.trans h1) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Theorem 2.** A `θ`-intersecting family on `n` points with distinct sizes, all of whose members
are exceptional, has at most `2 √(3 (1 - θ) n / θ) + 1` members. The hypothesis on exceptional
members implies the condition on pairs, and no condition on triples is needed. -/
theorem exceptional_card_le {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) (n : ℕ)
    (F : Finset (Finset (Fin n))) (hd : DistinctSizes F) (hex : ∀ A ∈ F, IsExceptional θ F A) :
    (F.card : ℝ) ≤ 2 * √(3 * (1 - θ) * n / θ) + 1 := by
  have := exceptional_family_bound hθ hθ1 F hd hex
  rwa [Fintype.card_fin] at this

section Further

/-! ### Families exceptional in the sense of the paper -/

section PaperExceptional

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The set `Tor(A)` of Definition 2.2 of the paper: the members `B` of `F` with `|B| ≥ |A|` and
`|A ∩ B| = θ |A|`. -/
def Tor (θ : ℚ) (F : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  F.filter fun B => A.card ≤ B.card ∧ ((A ∩ B).card : ℚ) = θ * A.card

/-- In a `θ`-intersecting family whose members all have `Tor(A) = ∅`, the sizes are distinct. -/
theorem distinctSizes_of_tor_eq_empty {θ : ℚ} {F : Finset (Finset α)}
    (hF : IsClosedIntersecting θ 2 F) (hT : ∀ A ∈ F, Tor θ F A = ∅) : DistinctSizes F := by
  intro A hA B hB hc
  by_contra hAB
  have h : ((A ∩ B).card : ℚ) = θ * A.card := by
    rcases hF.pair le_rfl hA hB hAB with h | h
    · exact h
    · rw [h, hc]
  have hm : B ∈ Tor θ F A := Finset.mem_filter.2 ⟨hB, hc.le, h⟩
  rw [hT A hA] at hm
  exact Finset.notMem_empty B hm

/-- In a `θ`-intersecting family, a member with `Tor(A) = ∅` is exceptional. -/
theorem isExceptional_of_tor_eq_empty {θ : ℚ} {F : Finset (Finset α)}
    (hF : IsClosedIntersecting θ 2 F) {A : Finset α} (hA : A ∈ F) (hT : Tor θ F A = ∅) :
    IsExceptional θ F A := by
  intro B hB hBA hle
  rcases hF.pair le_rfl hA hB (Ne.symm hBA) with h | h
  · have hm : B ∈ Tor θ F A := Finset.mem_filter.2 ⟨hB, hle, h⟩
    rw [hT] at hm
    exact absurd hm (Finset.notMem_empty B)
  · exact h

/-- **The belief on page 16 of the paper.** A `θ`-intersecting family all of whose members are
exceptional in the sense of the paper has at most `2 √(3 (1 - θ) n / θ) + 1` members. The sizes are
not assumed to be distinct. -/
theorem card_le_of_tor_eq_empty {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) (n : ℕ)
    (F : Finset (Finset (Fin n))) (hF : IsClosedIntersecting θ 2 F)
    (hT : ∀ A ∈ F, Tor θ F A = ∅) :
    (F.card : ℝ) ≤ 2 * √(3 * (1 - θ) * n / θ) + 1 :=
  exceptional_card_le hθ hθ1 n F (distinctSizes_of_tor_eq_empty hF hT)
    fun A hA => isExceptional_of_tor_eq_empty hF hA (hT A hA)

end PaperExceptional

end Further

end DistinctSizeFractionalFamilies
