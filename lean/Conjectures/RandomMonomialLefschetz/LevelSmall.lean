import Conjectures.RandomMonomialLefschetz.CompleteIntersection
import Conjectures.RandomMonomialLefschetz.Counting
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Level algebras with one socle monomial

Theorem 4, part 3, and the failure of the weak Lefschetz property in positive characteristic that is
used in Corollary 5, part 2.
-/

namespace RandomMonomialLefschetz

open Finset Filter Topology MvPolynomial HollebenSkeletonQuestions

/-- The event that `B` consists of one element, which lies in `S`. -/
theorem Pr_singleton {α : Type*} [DecidableEq α] {U S : Finset α} (hS : S ⊆ U) (p : ℝ) :
    Pr U p (fun B => ∃ x ∈ S, B = {x}) = #S * (p * (1 - p) ^ (#U - 1)) := by
  classical
  have h1 : Pr U p (fun B => ∃ x ∈ S, B = {x}) = ∑ x ∈ S, Pr U p (fun B => B = {x}) := by
    simp only [Pr]
    rw [← Ex_sum]
    refine Ex_congr fun B _ => ?_
    by_cases h : ∃ x ∈ S, B = {x}
    · obtain ⟨x, hx, rfl⟩ := h
      rw [ite_eq_left ⟨x, hx, rfl⟩, sum_eq_single x]
      · simp
      · intro y _ hy
        rw [ite_eq_right]
        exact fun h => hy (singleton_injective h).symm
      · exact fun h => absurd hx h
    · rw [ite_eq_right h, sum_eq_zero]
      intro x hx
      rw [ite_eq_right]
      exact fun hB => h ⟨x, hx, hB⟩
  rw [h1, sum_congr rfl (g := fun _ => p * (1 - p) ^ (#U - 1)), sum_const, nsmul_eq_mul]
  intro x hx
  have h2 := Pr_pattern (singleton_subset_iff.mpr (hS hx)) (U.erase x)
    (disjoint_singleton_left.mpr (notMem_erase x U)) p
  rw [card_singleton, pow_one, inter_eq_left.mpr (erase_subset x U),
    card_erase_of_mem (hS hx)] at h2
  rw [← h2]
  refine Pr_congr fun B hB => ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨subset_rfl, fun y hy hyx => ne_of_mem_erase hy (mem_singleton.mp hyx)⟩
  · rintro ⟨h3, h4⟩
    refine subset_antisymm (fun y hy => ?_) h3
    by_contra hne
    exact h4 y (mem_erase.mpr ⟨fun h => hne (mem_singleton.mpr h), hB hy⟩) hy

theorem mons_nonempty {n : ℕ} (hn : 0 < n) (D : ℕ) : (mons n D).Nonempty :=
  ⟨Finsupp.single ⟨0, hn⟩ D, mem_mons.mpr (Finsupp.degree_single _ _)⟩

theorem prob₂_nonneg (n D : ℕ) (p : unitInterval) (E : Set (Fin n →₀ ℕ) → Prop) :
    0 ≤ prob₂ n D p E := MeasureTheory.measureReal_nonneg

theorem prob₂_le_one (n D : ℕ) (p : unitInterval) (E : Set (Fin n →₀ ℕ) → Prop) :
    prob₂ n D p E ≤ 1 := by
  rw [prob₂_eq]
  exact div_le_one_of_le₀ (Pr_mono p.2.1 p.2.2 fun _ _ h => h.1) (Pr_nonneg p.2.1 p.2.2)

theorem Pr_nonempty_le {n : ℕ} (D : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Pr (mons n D) p (fun B => B.Nonempty) ≤ p * #(mons n D) := by
  refine (Pr_mono h0 h1 fun B hB h => ?_).trans (Pr_hit_le h1 _ (mons n D) h0)
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hB hx, hx⟩

theorem Pr_nonempty_pos {n : ℕ} (hn : 0 < n) (D : ℕ) {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) :
    0 < Pr (mons n D) p (fun B => B.Nonempty) := by
  obtain ⟨x, hx⟩ := mons_nonempty hn D
  have h2 := Pr_contain (singleton_subset_iff.mpr hx) p
  rw [card_singleton, pow_one] at h2
  refine h0.trans_le (h2.symm.le.trans (Pr_mono h0.le h1 fun B _ h => ?_))
  exact ⟨x, singleton_subset_iff.mp h⟩

theorem prob₂_add_not {n : ℕ} (hn : 0 < n) (D : ℕ) {p : unitInterval} (hp : 0 < (p : ℝ))
    (E : Set (Fin n →₀ ℕ) → Prop) :
    prob₂ n D p E + prob₂ n D p (fun B => ¬ E B) = 1 := by
  rw [prob₂_eq, prob₂_eq, ← add_div, div_eq_one_iff_eq (Pr_nonempty_pos hn D hp p.2.2).ne', Pr, Pr,
    Pr, ← Ex_add]
  refine Ex_congr fun B _ => ?_
  by_cases h1 : B.Nonempty <;> by_cases h2 : E B <;> simp [h1, h2]

/-- If an event holds whenever `B` consists of one element of `S`, then its conditional probability
is at least about the proportion of `S`. -/
theorem prob₂_ge_of_singleton {n : ℕ} (hn : 0 < n) (D : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {E : Set (Fin n →₀ ℕ) → Prop} {S : Finset (Fin n →₀ ℕ)}
    (hS : S ⊆ mons n D) (hE : ∀ b ∈ S, E {b}) :
    (#S : ℝ) / #(mons n D) * (1 - p * #(mons n D)) ≤ prob₂ n D p E := by
  classical
  have hN : (0 : ℝ) < #(mons n D) := by exact_mod_cast (mons_nonempty hn D).card_pos
  have h1 := Pr_nonempty_le (n := n) D p.2.1 p.2.2
  have h2 := Pr_nonempty_pos hn D hp p.2.2
  have h3 : #S * ((p : ℝ) * (1 - p) ^ (#(mons n D) - 1)) ≤
      Pr (mons n D) p (fun B => B.Nonempty ∧ E B) := by
    rw [← Pr_singleton hS]
    refine Pr_mono p.2.1 p.2.2 fun B _ ⟨x, hx, hB⟩ => ?_
    subst hB
    exact ⟨singleton_nonempty x, by rw [coe_singleton]; exact hE x hx⟩
  have h4 : 1 - (p : ℝ) * #(mons n D) ≤ (1 - (p : ℝ)) ^ (#(mons n D) - 1) := by
    have h5 := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith [p.2.2]) (#(mons n D) - 1)
    have h6 : ((#(mons n D) - 1 : ℕ) : ℝ) ≤ #(mons n D) := by exact_mod_cast Nat.sub_le _ _
    rw [← sub_eq_add_neg] at h5
    refine le_trans ?_ h5
    nlinarith
  rw [prob₂_eq, le_div_iff₀ h2]
  have h7 : 0 ≤ (1 - (p : ℝ)) ^ (#(mons n D) - 1) := pow_nonneg (sub_nonneg.mpr p.2.2) _
  calc (#S : ℝ) / #(mons n D) * (1 - p * #(mons n D)) * Pr (mons n D) p (fun B => B.Nonempty)
      ≤ (#S : ℝ) / #(mons n D) * (1 - (p : ℝ)) ^ (#(mons n D) - 1) * (p * #(mons n D)) := by
        gcongr
    _ = #S * ((p : ℝ) * (1 - p) ^ (#(mons n D) - 1)) := by field_simp
    _ ≤ _ := h3

theorem hasExponents_levelIdeal_singleton {n : ℕ} (K : Type*) [Field K] (b : Fin n →₀ ℕ) :
    HasExponents (levelIdeal K {b}) {u | ¬ u ≤ b} := by
  have h : nonDivisors {b} = {u | ¬ u ≤ b} := by ext u; simp [nonDivisors]
  have h1 := hasExponents_monIdeal (K := K) (nonDivisors {b})
  rwa [up_nonDivisors, h, ← h, ← levelIdeal_eq, h] at h1

/-- The number of monomials of degree `D` is of order `D^(n-1)`. -/
theorem card_mons_le {n : ℕ} (hn : 0 < n) {D : ℕ} (hD : 0 < D) :
    (#(mons n D) : ℝ) ≤ n ^ (n - 1) * (D : ℝ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [card_mons, Nat.add_sub_cancel, ← mul_pow]
  have h1 : D + m ≤ (m + 1) * D := by nlinarith
  exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h1 m)

theorem tendsto_card_mons {n : ℕ} (hn : 0 < n) {l : Filter ℕ} (hl : l ≤ atTop)
    {p : ℕ → unitInterval} (hp : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ (n - 1)) l (𝓝 0)) :
    Tendsto (fun D => (p D : ℝ) * #(mons n D)) l (𝓝 0) := by
  have h1 := hp.const_mul ((n : ℝ) ^ (n - 1))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun D => mul_nonneg (p D).2.1 (by positivity)) ?_
  filter_upwards [hl (eventually_gt_atTop 0)] with D hD
  calc (p D : ℝ) * #(mons n D) ≤ p D * (n ^ (n - 1) * (D : ℝ) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left (card_mons_le hn hD) (p D).2.1
    _ = _ := by ring

/-- **Theorem 4, part 3.** If `p D^(n-1) → 0` and the field has characteristic zero, then the random
level algebra has the weak Lefschetz property with probability tending to `1`. -/
theorem theorem_4_part_3 {n : ℕ} (K : Type*) [Field K] [CharZero K] (hn : 0 < n) {l : Filter ℕ}
    (hl : l ≤ atTop) {p : ℕ → unitInterval} (hp0 : ∀ D, 0 < (p D : ℝ))
    (hp : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ (n - 1)) l (𝓝 0)) :
    Tendsto (fun D => prob₂ n D (p D) fun B => HasWLP (levelIdeal K B)) l (𝓝 1) := by
  have h1 := (tendsto_card_mons hn hl hp).const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun D => ?_)
    fun D => prob₂_le_one _ _ _ _
  have hN : (#(mons n D) : ℝ) ≠ 0 := by exact_mod_cast (mons_nonempty hn D).card_pos.ne'
  have h2 := prob₂_ge_of_singleton hn D (hp0 D) (E := fun B => HasWLP (levelIdeal K B))
    (S := mons n D) subset_rfl fun b _ => hasWLP_of_box (hasExponents_levelIdeal_singleton K b)
  rwa [div_self hN, one_mul] at h2

/-! ### Positive characteristic -/

/-- The number of divisors of `x^b` does not fall from degree `d` to `d + 1` in the lower half of the
degrees. This uses the weak Lefschetz property over the rational numbers. -/
theorem hilb_box_le {n : ℕ} {K : Type*} [Field K] {I : Ideal (MvPolynomial (Fin n) K)}
    {b : Fin n →₀ ℕ} (hI : HasExponents I {u | ¬ u ≤ b}) {d : ℕ} (hd : 2 * d + 1 ≤ b.degree) :
    hilb I d ≤ hilb I (d + 1) := by
  have hJ : HasExponents (levelIdeal ℚ {b}) {u | ¬ u ≤ b} := hasExponents_levelIdeal_singleton ℚ b
  have h1 : ∀ d, hilb I d = hilb (levelIdeal ℚ {b}) d := fun d => by
    rw [hilb, hilb, UnexpectedParametersAcyclic.finrank_gradedPiece hI,
      UnexpectedParametersAcyclic.finrank_gradedPiece hJ]
  rw [h1, h1]
  exact hilb_le_of_injective ((injective_iff varSum_isHomogeneous d).mpr fun f hf h =>
    varSum_injective hJ hd hf h)

/-- In characteristic `r`, if `x^b` has degree `2 r^a` and all exponents are smaller than `r^a`, then
the algebra of the divisors of `x^b` does not have the weak Lefschetz property. -/
theorem not_hasWLP_of_charP {n : ℕ} {K : Type*} [Field K] (r : ℕ) [Fact r.Prime] [CharP K r]
    {b : Fin n →₀ ℕ} {a : ℕ} (hb : b.degree = 2 * r ^ a) (hlt : ∀ i, b i < r ^ a) :
    ¬ HasWLP (levelIdeal K {b}) := by
  have hI := hasExponents_levelIdeal_singleton K b
  rintro ⟨f, hf, hw⟩
  have hinj : ∀ d < r ^ a, Function.Injective (mulPow (levelIdeal K {b}) hf d 1) := fun d hd =>
    (hw d).elim id fun h => injective_of_surjective h (hilb_box_le hI (by omega))
  have hpow : f ^ r ^ a ∈ levelIdeal K {b} := by
    have : CharP (MvPolynomial (Fin n) K) r := inferInstance
    rw [linear_eq_sum hf, sum_pow_char_pow]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [mul_pow]
    refine Ideal.mul_mem_left _ _ ?_
    rw [X_pow_eq_monomial, hI.monomial_mem]
    intro h
    have h1 := h i
    rw [Finsupp.single_eq_same] at h1
    exact absurd (hlt i) (not_lt.mpr h1)
  have hdown : ∀ j ≤ r ^ a, f ^ (r ^ a - j) ∈ levelIdeal K {b} := fun j => by
    induction j with
    | zero => intro _; exact hpow
    | succ j ih =>
      intro hj
      refine (injective_iff hf _).mp (hinj (r ^ a - (j + 1)) (by omega)) _
        (by simpa using hf.pow (r ^ a - (j + 1))) ?_
      rw [← pow_succ', show r ^ a - (j + 1) + 1 = r ^ a - j by omega]
      exact ih (by omega)
  have h1 := hdown _ le_rfl
  rw [Nat.sub_self, pow_zero, ← C_1, ← monomial_zero', hI.monomial_mem] at h1
  exact h1 (zero_le)

/-- The comparison of the two binomial coefficients. -/
theorem choose_ratio (L m : ℕ) : ∀ j ≤ m,
    (L + j).choose j * (2 * L + m) ^ j ≤ (2 * L + j).choose j * (L + m) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := Nat.add_one_mul_choose_eq (L + j) j
    have h2 := Nat.add_one_mul_choose_eq (2 * L + j) j
    have h3 := ih (by omega)
    have h4 : (L + (j + 1)) * (2 * L + m) ≤ (2 * L + (j + 1)) * (L + m) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      nlinarith [Nat.zero_le (L * k)]
    refine le_of_mul_le_mul_right ?_ (by omega : 0 < j + 1)
    calc (L + (j + 1)).choose (j + 1) * (2 * L + m) ^ (j + 1) * (j + 1)
        = ((L + j + 1).choose (j + 1) * (j + 1)) * (2 * L + m) ^ (j + 1) := by
          rw [← add_assoc]; ring
      _ = ((L + j).choose j * (2 * L + m) ^ j) * ((L + (j + 1)) * (2 * L + m)) := by
          rw [← h1, pow_succ, add_assoc]; ring
      _ ≤ ((2 * L + j).choose j * (L + m) ^ j) * ((2 * L + (j + 1)) * (L + m)) :=
          Nat.mul_le_mul h3 h4
      _ = ((2 * L + j + 1).choose (j + 1) * (j + 1)) * (L + m) ^ (j + 1) := by
          rw [← h2, pow_succ, add_assoc]; ring
      _ = _ := by rw [← add_assoc]; ring

/-- The monomials of degree `2 L` with all exponents smaller than `L`. -/
noncomputable def flat (n L : ℕ) : Finset (Fin n →₀ ℕ) := (mons n (2 * L)).filter fun b => ∀ i, b i < L

theorem card_flat_ge (m L : ℕ) : (#(mons (m + 1) (2 * L)) : ℝ) ≤
    #(flat (m + 1) L) + (m + 1) * ((L + m).choose m : ℕ) := by
  classical
  have h1 : mons (m + 1) (2 * L) ⊆ flat (m + 1) L ∪
      (univ : Finset (Fin (m + 1))).biUnion fun i => (mons (m + 1) (2 * L)).filter fun b => L ≤ b i :=
    fun b hb => by
      by_cases h : ∀ i, b i < L
      · exact mem_union_left _ (mem_filter.mpr ⟨hb, h⟩)
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hb, hi⟩⟩)
  have h2 : ∀ i : Fin (m + 1), #((mons (m + 1) (2 * L)).filter fun b => L ≤ b i) ≤
      (L + m).choose m := fun i => by
    rw [← card_mons]
    refine card_le_card_of_injOn (fun b => b - Finsupp.single i L) (fun b hb => ?_)
      fun b hb b' hb' h => ?_
    · obtain ⟨h3, h4⟩ := mem_filter.mp hb
      have h5 := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h4))
      rw [map_add, Finsupp.degree_single, mem_mons.mp h3] at h5
      have h6 : (b - Finsupp.single i L).degree = L := by omega
      exact mem_coe.mpr (mem_mons.mpr h6)
    · have h5 := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (mem_filter.mp hb).2)
      have h6 := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (mem_filter.mp hb').2)
      rw [← h5, ← h6]
      exact congrArg (· + Finsupp.single i L) h
  have h3 := (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => h2 i)) _))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  exact_mod_cast h3

theorem pow_two_bound {m : ℕ} (hm : 2 ≤ m) : ((m : ℝ) + 1) * (1 / 2) ^ m ≤ 3 / 4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (0 : ℝ) < (1 / 2) ^ m := by positivity
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [pow_succ]
    nlinarith

/-- For `n ≥ 3` a fixed proportion of the monomials of degree `2 L` has all exponents smaller than
`L`, if `L` is large. -/
theorem eventually_flat {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ L : ℕ in atTop, (1 : ℝ) / 5 ≤ #(flat n L) / #(mons n (2 * L)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : Tendsto (fun L : ℕ => ((L : ℝ) + m) / (2 * L + m)) atTop (𝓝 (1 / 2)) := by
    have h2 : Tendsto (fun L : ℕ => (m : ℝ) / (L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h3 : Tendsto (fun L : ℕ => (1 + (m : ℝ) / L) / (2 + (m : ℝ) / L)) atTop
        (𝓝 ((1 + 0) / (2 + 0))) :=
      (h2.const_add 1).div (h2.const_add 2) (by norm_num)
    rw [add_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  have h2 := (h1.pow m).const_mul ((m : ℝ) + 1)
  have h3 : ((m : ℝ) + 1) * (1 / 2) ^ m < 4 / 5 :=
    (pow_two_bound (by omega)).trans_lt (by norm_num)
  filter_upwards [h2.eventually (gt_mem_nhds h3), eventually_gt_atTop 0] with L hL hL0
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hN : (0 : ℝ) < #(mons (m + 1) (2 * L)) := by
    exact_mod_cast (mons_nonempty (Nat.succ_pos m) (2 * L)).card_pos
  have h4 := card_flat_ge m L
  have h5 : (((L + m).choose m : ℕ) : ℝ) ≤
      #(mons (m + 1) (2 * L)) * (((L : ℝ) + m) / (2 * L + m)) ^ m := by
    rw [card_mons, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact_mod_cast choose_ratio L m m le_rfl
  rw [le_div_iff₀ hN]
  have h6 : ((m : ℝ) + 1) * (((L + m).choose m : ℕ) : ℝ) ≤ 4 / 5 * #(mons (m + 1) (2 * L)) := by
    calc _ ≤ ((m : ℝ) + 1) * (#(mons (m + 1) (2 * L)) * (((L : ℝ) + m) / (2 * L + m)) ^ m) := by
          gcongr
      _ = (((m : ℝ) + 1) * (((L : ℝ) + m) / (2 * L + m)) ^ m) * #(mons (m + 1) (2 * L)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- In characteristic `r > 0`, if `p D^(n-1) → 0`, then along the degrees `D = 2 r^a` the random
level algebra fails the weak Lefschetz property with probability bounded below. -/
theorem charP_fails {n : ℕ} (K : Type*) [Field K] (hn : 3 ≤ n) (r : ℕ) [Fact r.Prime] [CharP K r]
    {p : ℕ → unitInterval} (hp0 : ∀ D, 0 < (p D : ℝ))
    (hp : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ (n - 1)) atTop (𝓝 0)) :
    ∀ᶠ a : ℕ in atTop, prob₂ n (2 * r ^ a) (p (2 * r ^ a)) (fun B => HasWLP (levelIdeal K B)) ≤
      9 / 10 := by
  have hr : 1 < r := (Fact.out : r.Prime).one_lt
  have h1 : Tendsto (fun a : ℕ => r ^ a) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  have h2 : Tendsto (fun a : ℕ => 2 * r ^ a) atTop atTop :=
    tendsto_atTop_mono (fun a => by omega) h1
  have h3 := (tendsto_card_mons (by omega) le_rfl hp).comp h2
  filter_upwards [h1.eventually (eventually_flat hn),
    h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with a ha1 ha2
  simp only [Function.comp_apply] at ha2
  have h4 := prob₂_ge_of_singleton (by omega : 0 < n) (2 * r ^ a) (hp0 (2 * r ^ a))
    (E := fun B => ¬ HasWLP (levelIdeal K B)) (S := flat n (r ^ a)) (filter_subset _ _)
    fun b hb => by
      obtain ⟨h5, h6⟩ := mem_filter.mp hb
      exact not_hasWLP_of_charP r (mem_mons.mp h5) h6
  have h5 : (1 : ℝ) / 10 ≤ prob₂ n (2 * r ^ a) (p (2 * r ^ a))
      (fun B => ¬ HasWLP (levelIdeal K B)) := by
    refine le_trans ?_ h4
    calc (1 : ℝ) / 10 = 1 / 5 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul ha1 (by linarith) (by norm_num) (by positivity)
  have h6 : prob₂ n (2 * r ^ a) (p (2 * r ^ a)) (fun B => HasWLP (levelIdeal K B)) +
      prob₂ n (2 * r ^ a) (p (2 * r ^ a)) (fun B => ¬ HasWLP (levelIdeal K B)) = 1 :=
    prob₂_add_not (by omega) _ (hp0 _) _
  linarith

end RandomMonomialLefschetz
