import Conjectures.WeaklyDisjointOperators.Shifts
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Zorn

/-!
# Two questions of Li, Liao and Ruan on weakly disjoint operators

J. Li, Q. Liao and Y. Ruan, *Weak disjointness of hypercyclic operators* (arXiv:2512.08519v2), ask:

* Question 3.16: is each mildly mixing operator `Δ*_ip`-transitive? The answer is no, already on
  `c₀(ℕ₀)` and on every `ℓ^p(ℕ₀)`, `1 ≤ p < ∞` (`question_3_16_czero`, `question_3_16_lp`,
  `question_3_16_negative`).
* Question 4.9: is there a family `𝓕` such that an operator is `𝓕`-transitive if and only if it is
  weakly disjoint from all `𝓕`-transitive operators? The answer is yes: every maximal
  shift-invariant filter is such a family (`fTransitive_iff_weaklyDisjoint`,
  `question_4_9_affirmative`).

The facts about hypercyclic operators that the written proof uses are proved here as well: Birkhoff's
transitivity theorem (`hypercyclic_iff`), Ansari's theorem (`ansari`), the sufficiency part of the
Blow up/Collapse criterion (`weaklyMixing_of_blowup_collapse`) and the filter property of the return
sets of a weakly mixing operator (`exists_returnSet_subset_inter`).
-/

open Set Topology
open scoped ENNReal ZeroAtInfty

namespace WeaklyDisjointOperators

/-! ## Theorem 1 -/

/-- `A` contains an infinite arithmetic progression `r + m ℕ₀`, `m ≥ 1`. -/
def ContainsProgression (A : Set ℕ) : Prop := ∃ r m : ℕ, 0 < m ∧ ∀ k : ℕ, r + m * k ∈ A

/-- **Lemma 2**: if every return set of `T` contains an infinite arithmetic progression, then `T` is
mildly mixing. -/
theorem mildlyMixing_of_progressions.{v, w, u} {𝕜 : Type w} [RCLike 𝕜] {X : Type u}
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [SeparableFrechetSpace 𝕜 X] (T : X →L[𝕜] X)
    (h : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ContainsProgression (returnSet T U V)) : MildlyMixing.{v} T := by
  intro Y _ _ _ hY S hS
  rw [weaklyDisjoint_iff]
  intro U V U' V' hU hUn hV hVn hU' hUn' hV' hVn'
  obtain ⟨r, m, hm, hr⟩ := h U V hU hUn hV hVn
  have hSm : Hypercyclic (S ^ m) := by
    have := hY.isUniformAddGroup
    have := hY.continuousSMul
    have := hY.t2Space
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, ansari hY.infiniteDimensional S hx hm.ne'⟩
  obtain ⟨k, hk⟩ := (hypercyclic_iff (S ^ m)).1 hSm U' ((S ^ r) ⁻¹' V') hU' hUn'
    (hV'.preimage (S ^ r).continuous) (exists_pow_mem hS r hV' hVn')
  refine ⟨r + m * k, hr k, ?_⟩
  obtain ⟨u, hu, hu'⟩ := mem_returnSet.1 hk
  refine mem_returnSet.2 ⟨u, hu, ?_⟩
  rw [pow_add, pow_mul, mul_apply_eq_comp]
  exact hu'

/-- The closing remark of the written proof: if every return set of `T` contains an infinite
arithmetic progression, then so does every return set of every power `T ^ p`, `p ≥ 1`. -/
theorem progressions_pow {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SeparableFrechetSpace 𝕜 X] (T : X →L[𝕜] X)
    (h : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ContainsProgression (returnSet T U V)) {p : ℕ} (hp : 0 < p) (U V : Set X) (hU : IsOpen U)
    (hUn : U.Nonempty) (hV : IsOpen V) (hVn : V.Nonempty) :
    ContainsProgression (returnSet (T ^ p) U V) := by
  have hT : Hypercyclic T := (hypercyclic_iff T).2 fun A B hA hAn hB hBn => by
    obtain ⟨r, m, -, hr⟩ := h A B hA hAn hB hBn
    exact ⟨_, hr 0⟩
  have hwm : WeaklyDisjoint T T := mildlyMixing_of_progressions T h X T hT
  have key : ∀ q : ℕ, ∃ A B : Set X, IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
      ∀ n ∈ returnSet T A B, ∀ j < q, n + j ∈ returnSet T U V := by
    intro q
    induction q with
    | zero => exact ⟨U, V, hU, hUn, hV, hVn, fun n _ j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ q ih =>
      obtain ⟨A, B, hA, hAn, hB, hBn, hAB⟩ := ih
      obtain ⟨A', B', hA', hAn', hB', hBn', hs⟩ := exists_returnSet_subset_inter hwm hA hAn hB hBn
        hU hUn (hV.preimage (T ^ q).continuous) (exists_pow_mem hT q hV hVn)
      refine ⟨A', B', hA', hAn', hB', hBn', fun n hn j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hAB n (hs hn).1 j hj
      · obtain ⟨x, hx, hx'⟩ := mem_returnSet.1 (hs hn).2
        refine mem_returnSet.2 ⟨x, hx, ?_⟩
        rw [add_comm, pow_add, mul_apply_eq_comp]
        exact hx'
  obtain ⟨A, B, hA, hAn, hB, hBn, hAB⟩ := key p
  obtain ⟨r, m, hm, hr⟩ := h A B hA hAn hB hBn
  obtain ⟨j, hj, q, hq⟩ : ∃ j < p, p ∣ r + j := by
    rcases Nat.eq_zero_or_pos (r % p) with h0 | h0
    · exact ⟨0, hp, Nat.dvd_of_mod_eq_zero h0⟩
    · refine ⟨p - r % p, by omega, r / p + 1, ?_⟩
      have h1 := Nat.div_add_mod r p
      have h2 := Nat.mod_lt r hp
      rw [mul_add, mul_one]
      omega
  refine ⟨q, m, hm, fun k => ?_⟩
  obtain ⟨x, hx, hx'⟩ := mem_returnSet.1 (hAB _ (hr (p * k)) j hj)
  refine mem_returnSet.2 ⟨x, hx, ?_⟩
  rw [← pow_mul, show p * (q + m * k) = r + m * (p * k) + j by
    rw [mul_add, ← hq]; ring]
  exact hx'

/-- `D = {∑_{i ≥ 1} ε_i 4^i : ε_i ∈ {-1, 0, 1}, almost all 0}`. The index `i` of `ε` stands for the
exponent `i + 1`. -/
def digitSet : Set ℤ :=
  {z | ∃ ε : ℕ →₀ ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) ∧ z = ε.sum fun i a => a * 4 ^ (i + 1)}

/-- `P` is the set of all finite sums of distinct elements of `{4^i : i ≥ 1}`. -/
def powerSums : Set ℕ := {n | ∃ s : Finset ℕ, n = ∑ i ∈ s, 4 ^ (i + 1)}

theorem zero_mem_digitSet : (0 : ℤ) ∈ digitSet := ⟨0, fun _ => Or.inr (Or.inl rfl), by simp⟩

theorem isIPSet_powerSums : IsIPSet powerSums := by
  refine ⟨fun i => 4 ^ (i + 1), ?_, fun s _ => ⟨s, rfl⟩⟩
  have : {i : ℕ | 4 ^ (i + 1) ≠ 0} = univ := by
    ext i; simp
  rw [this]
  exact infinite_univ

/-- All differences of elements of `P` lie in `D`. -/
theorem differences_powerSums_subset {k : ℕ} (hk : k ∈ differences powerSums) :
    (k : ℤ) ∈ digitSet := by
  obtain ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, -, hk⟩ := hk
  classical
  let f : ℕ → ℤ := fun i => (if i ∈ s then 1 else 0) - (if i ∈ t then 1 else 0)
  refine ⟨Finsupp.onFinset (s ∪ t) f ?_, ?_, ?_⟩
  · intro i hi
    by_contra h
    rw [Finset.mem_union, not_or] at h
    exact hi (by simp [f, h.1, h.2])
  · intro i
    simp only [Finsupp.onFinset_apply, f]
    split_ifs <;> simp
  · rw [Finsupp.onFinset_sum _ fun i => zero_mul _, hk]
    simp only [f, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left,
      Finset.inter_eq_right.2 Finset.subset_union_right]
    push_cast
    rfl

/-- Modulo `4^i` every element of `D` is congruent to a number of absolute value at most
`4^i / 3`. -/
theorem exists_near_multiple {z : ℤ} (hz : z ∈ digitSet) (i : ℕ) :
    ∃ q : ℤ, 3 * |z - 4 ^ i * q| ≤ 4 ^ i := by
  obtain ⟨ε, hε, rfl⟩ := hz
  have hsmall : ∀ i : ℕ, 3 * |∑ j ∈ Finset.range i, ε j * 4 ^ (j + 1)| ≤ 4 ^ (i + 1) - 4 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have h1 : |ε i * 4 ^ (i + 1)| ≤ 4 ^ (i + 1) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4 ^ (i + 1))]
        have : |ε i| ≤ 1 := by rcases hε i with h | h | h <;> simp [h]
        exact mul_le_of_le_one_left (by positivity) this
      have h2 := abs_add_le (∑ j ∈ Finset.range i, ε j * 4 ^ (j + 1)) (ε i * 4 ^ (i + 1))
      rw [pow_succ 4 (i + 1)]
      linarith
  cases i with
  | zero => exact ⟨ε.sum fun i a => a * 4 ^ (i + 1), by simp⟩
  | succ i =>
    obtain ⟨N, hN⟩ : ∃ N, ε.support ⊆ Finset.range N := ε.support.exists_nat_subset_range
    have hsum : (ε.sum fun i a => a * 4 ^ (i + 1)) =
        ∑ j ∈ Finset.range (i + N), ε j * 4 ^ (j + 1) :=
      Finsupp.sum_of_support_subset _
        (hN.trans (Finset.range_subset_range.2 (Nat.le_add_left N i))) _ fun _ _ => zero_mul _
    refine ⟨∑ j ∈ Finset.range N, ε (i + j) * 4 ^ j, ?_⟩
    rw [hsum, Finset.sum_range_add]
    have : ∑ j ∈ Finset.range N, ε (i + j) * 4 ^ (i + j + 1) =
        4 ^ (i + 1) * ∑ j ∈ Finset.range N, ε (i + j) * 4 ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, add_sub_cancel_right]
    linarith [hsmall i]

/-- For every `k` there is a residue class modulo a power of `4` whose distance from `D` is at
least `k`. The class is `2 · 4^i` modulo `4^(i+1)`. -/
theorem exists_progression_far (k : ℕ) :
    ContainsProgression {n : ℕ | (k : ℝ) ≤ distTo digitSet n} := by
  obtain ⟨i, hi⟩ : ∃ i, 3 * k < 4 ^ i :=
    ⟨3 * k, Nat.lt_pow_self (by norm_num)⟩
  refine ⟨2 * 4 ^ i, 4 ^ (i + 1), by positivity, fun l => ?_⟩
  refine (Metric.le_infDist ⟨0, zero_mem_digitSet⟩).2 fun z hz => ?_
  obtain ⟨q, hq⟩ := exists_near_multiple hz (i + 1)
  rw [Int.dist_eq]
  have hi' : (3 * k : ℤ) < 4 ^ i := by exact_mod_cast hi
  suffices h : (k : ℤ) ≤ |((2 * 4 ^ i + 4 ^ (i + 1) * l : ℕ) : ℤ) - z| by exact_mod_cast h
  push_cast
  -- `2·4^i + 4^(i+1) l - 4^(i+1) q` is an odd multiple of `2·4^i`
  have hodd : (2 * 4 ^ i : ℤ) ≤ |2 * 4 ^ i + 4 ^ (i + 1) * l - 4 ^ (i + 1) * q| := by
    rw [show (2 * 4 ^ i + 4 ^ (i + 1) * l - 4 ^ (i + 1) * q : ℤ) =
      2 * 4 ^ i * (1 + 2 * (l - q)) by ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * 4 ^ i)]
    refine le_mul_of_one_le_right (by positivity) (Int.one_le_abs ?_)
    omega
  have htri := abs_sub_abs_le_abs_sub (2 * 4 ^ i + 4 ^ (i + 1) * l - 4 ^ (i + 1) * q : ℤ)
    (z - 4 ^ (i + 1) * q)
  rw [sub_sub_sub_cancel_right] at htri
  have hq' := hq.trans_eq (pow_succ (4 : ℤ) i)
  linarith

section TheoremOne

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem ShiftModel.progressions {T : X →L[𝕜] X} (M : ShiftModel 𝕜 digitSet T) (U V : Set X)
    (hU : IsOpen U) (hUn : U.Nonempty) (hV : IsOpen V) (hVn : V.Nonempty) :
    ContainsProgression (returnSet T U V) := by
  obtain ⟨k, hk⟩ := M.exists_le_distTo_subset zero_mem_digitSet hU hUn hV hVn
  obtain ⟨r, m, hm, hr⟩ := exists_progression_far k
  exact ⟨r, m, hm, fun l => hk (hr l)⟩

theorem ShiftModel.mildlyMixing.{v, w, u} {𝕜 : Type w} [RCLike 𝕜] {X : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {T : X →L[𝕜] X} (M : ShiftModel 𝕜 digitSet T) :
    MildlyMixing.{v} T := by
  have := M.separableFrechetSpace
  exact mildlyMixing_of_progressions T M.progressions

theorem ShiftModel.not_fTransitive {T : X →L[𝕜] X} (M : ShiftModel 𝕜 digitSet T) :
    ¬ FTransitive (dual DeltaIP) T := by
  intro h
  obtain ⟨hU, hUn, hV, hVn⟩ := M.isOpen_nonempty_of_lemma_one
  obtain ⟨n, hn, hn'⟩ := h _ _ hU hUn hV hVn _ ⟨powerSums, isIPSet_powerSums, rfl⟩
  exact M.notMem_of_mem_returnSet zero_mem_digitSet hn (differences_powerSums_subset hn')

end TheoremOne

/-- **Theorem 1 on `c₀(ℕ₀)`**: the weighted backward shift `T_D` is mildly mixing and not
`Δ*_ip`-transitive. -/
theorem question_3_16_czero.{v, w} (𝕜 : Type w) [RCLike 𝕜] :
    SeparableFrechetSpace 𝕜 C₀(ℕ, 𝕜) ∧ MildlyMixing.{v} (shiftCzero 𝕜 digitSet) ∧
      ¬ FTransitive (dual DeltaIP) (shiftCzero 𝕜 digitSet) :=
  ⟨(shiftModelCzero 𝕜 digitSet).separableFrechetSpace, (shiftModelCzero 𝕜 digitSet).mildlyMixing,
    (shiftModelCzero 𝕜 digitSet).not_fTransitive⟩

/-- **Theorem 1 on `ℓ^p(ℕ₀)`**, `1 ≤ p < ∞`: the weighted backward shift `T_D` is mildly mixing and
not `Δ*_ip`-transitive. -/
theorem question_3_16_lp.{v, w} (𝕜 : Type w) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    SeparableFrechetSpace 𝕜 (lp (fun _ : ℕ => 𝕜) p) ∧ MildlyMixing.{v} (shiftLp 𝕜 p hp digitSet) ∧
      ¬ FTransitive (dual DeltaIP) (shiftLp 𝕜 p hp digitSet) :=
  ⟨(shiftModelLp 𝕜 p hp digitSet).separableFrechetSpace,
    (shiftModelLp 𝕜 p hp digitSet).mildlyMixing, (shiftModelLp 𝕜 p hp digitSet).not_fTransitive⟩

/-- **Question 3.16 has a negative answer**, for `𝕜 = ℝ` and for `𝕜 = ℂ`: not every mildly mixing
operator is `Δ*_ip`-transitive. -/
theorem question_3_16_negative.{v} (𝕜 : Type) [RCLike 𝕜] :
    ¬ ∀ (X : Type) [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [SeparableFrechetSpace 𝕜 X]
      (T : X →L[𝕜] X), MildlyMixing.{v} T → FTransitive (dual DeltaIP) T := by
  intro h
  obtain ⟨h1, h2, h3⟩ := question_3_16_czero.{v} 𝕜
  exact h3 (h C₀(ℕ, 𝕜) _ h2)

/-! ## Theorem 2 -/

/-- A maximal element among the proper shift-invariant filters on `ℕ₀`. In Mathlib's order `𝓖 ≤ 𝓕`
means that `𝓖` has more members than `𝓕`. -/
structure IsMaximalShiftInvariantFilter (𝓕 : Filter ℕ) : Prop where
  neBot : 𝓕.NeBot
  shiftInvariant : ShiftInvariant 𝓕.sets
  maximal : ∀ 𝓖 : Filter ℕ, 𝓖.NeBot → ShiftInvariant 𝓖.sets → 𝓕.sets ⊆ 𝓖.sets → 𝓖.sets ⊆ 𝓕.sets

theorem isFamily_sets (𝓕 : Filter ℕ) [h : 𝓕.NeBot] : IsFamily 𝓕.sets where
  nonempty := ⟨univ, Filter.univ_mem⟩
  empty_notMem := Filter.empty_notMem 𝓕
  mono := fun _ hA _ hAB => Filter.mem_of_superset hA hAB

/-- A proper shift-invariant filter contains all cofinite sets. -/
theorem cofinite_subset {𝓕 : Filter ℕ} (h : ShiftInvariant 𝓕.sets) {A : Set ℕ} (hA : Aᶜ.Finite) :
    A ∈ 𝓕 := by
  obtain ⟨N, hN⟩ := hA.bddAbove
  refine Filter.mem_of_superset (h univ Filter.univ_mem (N + 1 : ℕ)) ?_
  rintro n ⟨m, -, hm⟩
  by_contra hn
  have := hN hn
  omega

/-- There are maximal shift-invariant filters. -/
theorem exists_isMaximalShiftInvariantFilter : ∃ 𝓕, IsMaximalShiftInvariantFilter 𝓕 := by
  let S : Set (Filter ℕ)ᵒᵈ :=
    {𝓕 | (OrderDual.ofDual 𝓕).NeBot ∧ ShiftInvariant (OrderDual.ofDual 𝓕).sets}
  have htop : OrderDual.toDual (Filter.atTop : Filter ℕ) ∈ S := by
    refine ⟨Filter.atTop_neBot, fun F hF i => ?_⟩
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hF
    refine Filter.mem_atTop_sets.2 ⟨N + i.natAbs, fun n hn => ⟨(n - i).toNat, hN _ ?_, ?_⟩⟩ <;> omega
  obtain ⟨𝓕, -, h𝓕, hmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    let c' : Set (Filter ℕ) := OrderDual.ofDual '' c
    have hdir : DirectedOn (· ≥ ·) c' := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases hc.total ha hb with h | h
      · exact ⟨_, ⟨b, hb, rfl⟩, h, le_rfl⟩
      · exact ⟨_, ⟨a, ha, rfl⟩, le_rfl, h⟩
    have hne : c'.Nonempty := ⟨_, y, hy, rfl⟩
    have hmem : ∀ F, F ∈ sInf c' ↔ ∃ a ∈ c', F ∈ a := fun F => by
      rw [sInf_eq_iInf, Filter.mem_biInf_of_directed (f := fun a : Filter ℕ => a) hdir hne]
    refine ⟨OrderDual.toDual (sInf c'), ⟨?_, ?_⟩, fun a ha => sInf_le (a := OrderDual.ofDual a) ⟨a, ha, rfl⟩⟩
    · refine Filter.sInf_neBot_of_directed' hne hdir ?_
      rintro ⟨a, ha, h⟩
      exact (hcS ha).1.ne h
    · intro F hF i
      obtain ⟨_, ⟨a, ha, rfl⟩, hFa⟩ := (hmem F).1 hF
      exact (hmem _).2 ⟨_, ⟨a, ha, rfl⟩, (hcS ha).2 F hFa i⟩) _ htop
  exact ⟨OrderDual.ofDual 𝓕, h𝓕.1, h𝓕.2, fun 𝓖 h1 h2 h3 => hmax (y := OrderDual.toDual 𝓖) ⟨h1, h2⟩ h3⟩

/-- The set `{n : [n-k, n+k] ⊆ F}`. -/
def core (F : Set ℕ) (k : ℕ) : Set ℕ := {n | ∀ j : ℤ, |j| ≤ k → ∃ a ∈ F, (a : ℤ) = n + j}

theorem core_mem {𝓕 : Filter ℕ} (h : ShiftInvariant 𝓕.sets) {F : Set ℕ} (hF : F ∈ 𝓕) (k : ℕ) :
    core F k ∈ 𝓕 := by
  have h1 : (⋂ j ∈ Finset.Icc (-(k : ℤ)) k, shift F (-j)) ∈ 𝓕 :=
    (Filter.biInter_finset_mem _).2 fun j _ => h F hF (-j)
  refine Filter.mem_of_superset h1 fun n hn j hj => ?_
  obtain ⟨a, ha, h2⟩ := mem_iInter₂.1 hn j (Finset.mem_Icc.2 (abs_le.1 hj))
  exact ⟨a, ha, by omega⟩

section TheoremTwo

variable {𝓕 : Filter ℕ}

/-- For `F` in a shift-invariant filter with `0 ∉ F`, the shift attached to `ℤ \ F` is transitive
with respect to the filter. -/
theorem ShiftModel.fTransitive {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (h𝓕 : ShiftInvariant 𝓕.sets) {F : Set ℕ} (hF : F ∈ 𝓕) (h0 : 0 ∉ F)
    {T : X →L[𝕜] X} (M : ShiftModel 𝕜 {z | ¬ ∃ a ∈ F, (a : ℤ) = z} T) : FTransitive 𝓕.sets T := by
  have h0' : (0 : ℤ) ∈ {z : ℤ | ¬ ∃ a ∈ F, (a : ℤ) = z} := by
    rintro ⟨a, ha, h⟩
    exact h0 (Int.ofNat_eq_zero.1 h ▸ ha)
  intro U V hU hUn hV hVn
  obtain ⟨k, hk⟩ := M.exists_le_distTo_subset h0' hU hUn hV hVn
  refine Filter.mem_of_superset (core_mem h𝓕 hF k) fun n hn => hk ?_
  have hne : ({z | ¬ ∃ a ∈ F, (a : ℤ) = z} : Set ℤ).Nonempty := ⟨0, h0'⟩
  refine (Metric.le_infDist hne).2 fun z hz => ?_
  by_contra hlt
  rw [not_le, Int.dist_eq] at hlt
  have hlt' : |(n : ℤ) - z| < k := by exact_mod_cast hlt
  rw [abs_sub_comm] at hlt'
  obtain ⟨a, ha, h⟩ := hn (z - n) hlt'.le
  exact hz ⟨a, ha, by omega⟩

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [hX : SeparableFrechetSpace 𝕜 X]

/-- **Step 1**: if `T` is weakly disjoint from all `𝓕`-transitive operators, then its return sets are
in `𝓕*`. -/
theorem returnSet_mem_dual.{v, u} {𝕜 : Type} [RCLike 𝕜] {X : Type u} [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [SeparableFrechetSpace 𝕜 X] (h𝓕 : ShiftInvariant 𝓕.sets) (T : X →L[𝕜] X)
    (hT : ∀ (Y : Type v) [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [SeparableFrechetSpace 𝕜 Y]
      (S : Y →L[𝕜] Y), FTransitive 𝓕.sets S → WeaklyDisjoint T S) :
    FTransitive (dual 𝓕.sets) T := by
  intro U V hU hUn hV hVn F hF
  have hF' : F \ {0} ∈ 𝓕 := by
    have h1 : ({0} : Set ℕ)ᶜ ∈ 𝓕 :=
      cofinite_subset h𝓕 (by rw [compl_compl]; exact finite_singleton 0)
    exact Filter.inter_mem hF h1
  obtain ⟨S, ⟨M⟩⟩ := (shiftModelCzero 𝕜 {z | ¬ ∃ a ∈ F \ {0}, (a : ℤ) = z}).exists_ulift.{0, v, 0}
  have h0 : (0 : ℤ) ∈ {z : ℤ | ¬ ∃ a ∈ F \ {0}, (a : ℤ) = z} := by simp
  have := M.separableFrechetSpace
  obtain ⟨hU₀, hUn₀, hV₀, hVn₀⟩ := M.isOpen_nonempty_of_lemma_one
  obtain ⟨n, hn, hn'⟩ := (weaklyDisjoint_iff T S).1
    (hT _ S (M.fTransitive h𝓕 hF' (by simp))) U V _ _ hU hUn hV hVn hU₀ hUn₀ hV₀ hVn₀
  refine ⟨n, hn, ?_⟩
  have := M.notMem_of_mem_returnSet h0 hn'
  simp only [mem_ofPred_eq, not_not] at this
  obtain ⟨a, ha, han⟩ := this
  rw [← Int.ofNat_inj.1 han]
  exact ha.1

/-- **Step 2**: an operator whose return sets are in the dual of a maximal shift-invariant filter is
weakly mixing. -/
theorem weaklyMixing_of_dual (h𝓕 : IsMaximalShiftInvariantFilter 𝓕) (T : X →L[𝕜] X)
    (hT : FTransitive (dual 𝓕.sets) T) : WeaklyDisjoint T T := by
  refine weaklyMixing_of_blowup_collapse T fun U V W hU hUn hV hVn hW h0 => ?_
  set A : Set ℕ := (returnSet T W V)ᶜ with hA
  by_cases hcase : ∀ F ∈ 𝓕, ∀ k, (F ∩ core A k).Nonempty
  · exfalso
    let 𝓖 : Filter ℕ :=
      { sets := {S | ∃ F ∈ 𝓕, ∃ k, F ∩ core A k ⊆ S}
        univ_sets := ⟨univ, Filter.univ_mem, 0, subset_univ _⟩
        sets_of_superset := fun ⟨F, hF, k, h⟩ hs => ⟨F, hF, k, h.trans hs⟩
        inter_sets := by
          rintro S S' ⟨F, hF, k, h⟩ ⟨F', hF', k', h'⟩
          refine ⟨F ∩ F', Filter.inter_mem hF hF', max k k', ?_⟩
          rintro n ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h ⟨h1, fun j hj => h3 j (hj.trans (by exact_mod_cast le_max_left k k'))⟩,
            h' ⟨h2, fun j hj => h3 j (hj.trans (by exact_mod_cast le_max_right k k'))⟩⟩ }
    have hG1 : 𝓖.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have : (∅ : Set ℕ) ∈ 𝓖 := hbot ▸ Filter.mem_bot
      obtain ⟨F, hF, k, h⟩ := this
      exact (hcase F hF k).ne_empty (subset_empty_iff.1 h)
    have hG2 : ShiftInvariant 𝓖.sets := by
      rintro S ⟨F, hF, k, h⟩ i
      refine ⟨shift F i, h𝓕.shiftInvariant F hF i, k + i.natAbs, ?_⟩
      rintro n ⟨⟨m, hm, hnm⟩, h3⟩
      refine ⟨m, h ⟨hm, fun j hj => ?_⟩, hnm⟩
      obtain ⟨a, ha, h4⟩ := h3 (j - i) (by push_cast; exact (abs_sub j i).trans (by gcongr))
      exact ⟨a, ha, by omega⟩
    have hAG : A ∈ 𝓖 := by
      refine ⟨univ, Filter.univ_mem, 0, ?_⟩
      rintro n ⟨-, h⟩
      obtain ⟨a, ha, h1⟩ := h 0 (by simp)
      rwa [show n = a by omega]
    have hAF : A ∈ 𝓕 := h𝓕.maximal 𝓖 hG1 hG2
      (fun F hF => ⟨F, hF, 0, inter_subset_left⟩) hAG
    obtain ⟨n, h1, h2⟩ := hT W V hW ⟨0, h0⟩ hV hVn A hAF
    exact h2 h1
  · push Not at hcase
    obtain ⟨F, hF, k, hk⟩ := hcase
    let W' : Set X := ⋂ j ∈ Finset.range (2 * k + 1), (T ^ j) ⁻¹' W
    have hW' : IsOpen W' := isOpen_biInter_finset fun j _ => hW.preimage (T ^ j).continuous
    have h0' : (0 : X) ∈ W' := mem_iInter₂.2 fun j _ => by simpa only [mem_preimage, map_zero] using h0
    obtain ⟨n, h1, m, hm, hnm⟩ := hT U W' hU hUn hW' ⟨0, h0'⟩ _ (h𝓕.shiftInvariant F hF (-k))
    have hmc : m ∉ core A k := fun h => (hk ▸ (⟨hm, h⟩ : m ∈ F ∩ core A k) : m ∈ (∅ : Set ℕ))
    simp only [core, mem_ofPred_eq, not_forall] at hmc
    obtain ⟨j, hj, hmc⟩ := hmc
    rw [abs_le] at hj
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = k + j := ⟨(k + j).toNat, by omega⟩
    refine ⟨n + l, ?_, ?_⟩
    · obtain ⟨u, hu, hu'⟩ := mem_returnSet.1 h1
      refine mem_returnSet.2 ⟨u, hu, ?_⟩
      have := mem_iInter₂.1 hu' l (Finset.mem_range.2 (by omega))
      rw [add_comm, pow_add, mul_apply_eq_comp]
      exact this
    · by_contra hnot
      exact hmc ⟨n + l, hnot, by push_cast; omega⟩

/-- **Step 3**: a weakly mixing operator whose return sets are in the dual of a maximal
shift-invariant filter `𝓕` is `𝓕`-transitive. -/
theorem fTransitive_of_dual (h𝓕 : IsMaximalShiftInvariantFilter 𝓕) (T : X →L[𝕜] X)
    (hT : FTransitive (dual 𝓕.sets) T) (hwm : WeaklyDisjoint T T) : FTransitive 𝓕.sets T := by
  have hhc : Hypercyclic T := (hypercyclic_iff T).2 fun U V hU hUn hV hVn => by
    obtain ⟨n, hn, -⟩ := hT U V hU hUn hV hVn univ Filter.univ_mem
    exact ⟨n, hn⟩
  let 𝓖 : Filter ℕ :=
    { sets := {S | ∃ F ∈ 𝓕, ∃ U V : Set X, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
        F ∩ returnSet T U V ⊆ S}
      univ_sets := by
        have := SeparableFrechetSpace.nontrivial 𝕜 X
        exact ⟨univ, Filter.univ_mem, univ, univ, isOpen_univ, univ_nonempty, isOpen_univ,
          univ_nonempty, subset_univ _⟩
      sets_of_superset := fun ⟨F, hF, U, V, h1, h2, h3, h4, h⟩ hs =>
        ⟨F, hF, U, V, h1, h2, h3, h4, h.trans hs⟩
      inter_sets := by
        rintro S S' ⟨F, hF, U, V, h1, h2, h3, h4, h⟩ ⟨F', hF', U', V', h1', h2', h3', h4', h'⟩
        obtain ⟨A, B, hA, hAn, hB, hBn, hs⟩ :=
          exists_returnSet_subset_inter hwm h1 h2 h3 h4 h1' h2' h3' h4'
        exact ⟨F ∩ F', Filter.inter_mem hF hF', A, B, hA, hAn, hB, hBn, fun n hn =>
          ⟨h ⟨hn.1.1, (hs hn.2).1⟩, h' ⟨hn.1.2, (hs hn.2).2⟩⟩⟩ }
  have hG1 : 𝓖.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have : (∅ : Set ℕ) ∈ 𝓖 := hbot ▸ Filter.mem_bot
    obtain ⟨F, hF, U, V, h1, h2, h3, h4, h⟩ := this
    obtain ⟨n, hn, hn'⟩ := hT U V h1 h2 h3 h4 F hF
    exact h ⟨hn', hn⟩
  have hG2 : ShiftInvariant 𝓖.sets := by
    rintro S ⟨F, hF, U, V, h1, h2, h3, h4, h⟩ i
    rcases le_total 0 i with hi | hi
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      refine ⟨shift F a, h𝓕.shiftInvariant F hF a, (T ^ a) ⁻¹' U, V, h1.preimage (T ^ a).continuous,
        exists_pow_mem hhc a h1 h2, h3, h4, ?_⟩
      rintro n ⟨⟨m, hm, hnm⟩, hn⟩
      obtain ⟨x, hx, hx'⟩ := mem_returnSet.1 hn
      refine ⟨m, h ⟨hm, mem_returnSet.2 ⟨_, hx, ?_⟩⟩, hnm⟩
      rw [← mul_apply_eq_comp, ← pow_add, show m + a = n by omega]
      exact hx'
    · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hi)
      refine ⟨shift F i, h𝓕.shiftInvariant F hF i, U, (T ^ a) ⁻¹' V, h1, h2,
        h3.preimage (T ^ a).continuous, exists_pow_mem hhc a h3 h4, ?_⟩
      rintro n ⟨⟨m, hm, hnm⟩, hn⟩
      obtain ⟨x, hx, hx'⟩ := mem_returnSet.1 hn
      refine ⟨m, h ⟨hm, mem_returnSet.2 ⟨x, hx, ?_⟩⟩, hnm⟩
      rw [show m = a + n by omega, pow_add, mul_apply_eq_comp]
      exact hx'
  have hG3 : 𝓕.sets ⊆ 𝓖.sets := fun F hF => by
    have := SeparableFrechetSpace.nontrivial 𝕜 X
    exact ⟨F, hF, univ, univ, isOpen_univ, univ_nonempty, isOpen_univ, univ_nonempty,
      inter_subset_left⟩
  intro U V hU hUn hV hVn
  exact h𝓕.maximal 𝓖 hG1 hG2 hG3
    ⟨univ, Filter.univ_mem, U, V, hU, hUn, hV, hVn, inter_subset_right⟩

/-- **Theorem 2**: let `𝓕` be a maximal shift-invariant filter. An operator is `𝓕`-transitive if and
only if it is weakly disjoint from all `𝓕`-transitive operators. -/
theorem fTransitive_iff_weaklyDisjoint.{v, u} {𝕜 : Type} [RCLike 𝕜] {X : Type u} [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [SeparableFrechetSpace 𝕜 X]
    (h𝓕 : IsMaximalShiftInvariantFilter 𝓕) (T : X →L[𝕜] X) :
    FTransitive 𝓕.sets T ↔
      ∀ (Y : Type v) [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [SeparableFrechetSpace 𝕜 Y]
        (S : Y →L[𝕜] Y), FTransitive 𝓕.sets S → WeaklyDisjoint T S := by
  constructor
  · intro hT Y _ _ _ _ S hS
    rw [weaklyDisjoint_iff]
    intro U V U' V' hU hUn hV hVn hU' hUn' hV' hVn'
    have := h𝓕.neBot
    exact Filter.nonempty_of_mem
      (Filter.inter_mem (hT U V hU hUn hV hVn) (hS U' V' hU' hUn' hV' hVn'))
  · intro hT
    have hd := returnSet_mem_dual.{v} h𝓕.shiftInvariant T hT
    exact fTransitive_of_dual h𝓕 T hd (weaklyMixing_of_dual h𝓕 T hd)

end TheoremTwo

/-- **Question 4.9 has an affirmative answer**: there is a family `𝓕` such that, over `ℝ` and over
`ℂ`, an operator is `𝓕`-transitive if and only if it is weakly disjoint from all `𝓕`-transitive
operators. -/
theorem question_4_9_affirmative.{u, v} : ∃ 𝓕 : Set (Set ℕ), IsFamily 𝓕 ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
      [SeparableFrechetSpace 𝕜 X] (T : X →L[𝕜] X), FTransitive 𝓕 T ↔
        ∀ (Y : Type v) [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [SeparableFrechetSpace 𝕜 Y]
          (S : Y →L[𝕜] Y), FTransitive 𝓕 S → WeaklyDisjoint T S := by
  obtain ⟨𝓕, h𝓕⟩ := exists_isMaximalShiftInvariantFilter
  have := h𝓕.neBot
  exact ⟨𝓕.sets, isFamily_sets 𝓕, fun 𝕜 _ X _ _ _ _ T => fTransitive_iff_weaklyDisjoint.{v} h𝓕 T⟩

/-- If every return set of `T` contains an infinite arithmetic progression, then every power
`T ^ p`, `p ≥ 1`, is mildly mixing. -/
theorem mildlyMixing_pow_of_progressions.{v, w, u} {𝕜 : Type w} [RCLike 𝕜] {X : Type u}
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [SeparableFrechetSpace 𝕜 X] (T : X →L[𝕜] X)
    (h : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ContainsProgression (returnSet T U V)) {p : ℕ} (hp : 0 < p) : MildlyMixing.{v} (T ^ p) :=
  mildlyMixing_of_progressions (T ^ p) (progressions_pow T h hp)

/-- The operator of Theorem 1 on `c₀(ℕ₀)` does not decide Question 3.22: all its powers are mildly
mixing. -/
theorem mildlyMixing_shiftCzero_pow.{v, w} (𝕜 : Type w) [RCLike 𝕜] {p : ℕ} (hp : 0 < p) :
    MildlyMixing.{v} (shiftCzero 𝕜 digitSet ^ p) := by
  have := (shiftModelCzero 𝕜 digitSet).separableFrechetSpace
  exact mildlyMixing_pow_of_progressions _ (shiftModelCzero 𝕜 digitSet).progressions hp

/-- The operator of Theorem 1 on `ℓ^q(ℕ₀)`, `1 ≤ q < ∞`, does not decide Question 3.22: all its
powers are mildly mixing. -/
theorem mildlyMixing_shiftLp_pow.{v, w} (𝕜 : Type w) [RCLike 𝕜] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {p : ℕ} (hp : 0 < p) : MildlyMixing.{v} (shiftLp 𝕜 q hq digitSet ^ p) := by
  have := (shiftModelLp 𝕜 q hq digitSet).separableFrechetSpace
  exact mildlyMixing_pow_of_progressions _ (shiftModelLp 𝕜 q hq digitSet).progressions hp

end WeaklyDisjointOperators
