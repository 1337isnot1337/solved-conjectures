import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.OneCrossSetPairs.System
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Finset.Sum

/-!
# The growth rate of 1-cross intersecting set pair systems is below e

A 1-cross intersecting set pair system consists of pairs `(A i, B i)` of finite sets with
`A i ∩ B i = ∅` and `|A i ∩ B j| = 1` for `i ≠ j`. Let `maxSize a b` be the largest number of
pairs with `|A i| ≤ a` and `|B i| ≤ b`.

Main results:

* `exists_rate`: there is an absolute `ε > 0` such that every system has at most
  `exp ((1 - ε) * √(a * b))` pairs, for all `a` and `b`;
* `maxSize_le_const_mul_exp`, `maxSize_le_exp`: the bounds for `maxSize`, with and without a
  constant factor;
* `exists_limit`: `maxSize n n ^ (1 / n)` converges, and its limit lies in
  `[√5, exp (1 - ε)]`;
* `limit_lt_e`: the limit is at most `e - ε` for some `ε > 0`. This answers Problem 6 of King,
  Van Magnan and Palmer.
-/

namespace OneCrossSetPairs

open Finset Filter Topology

/-- There is a system of `m` pairs with set sizes at most `a` and `b`. The ground set is `ℕ`;
`hasSystem_of` shows that this is no restriction. -/
def HasSystem (m a b : ℕ) : Prop := ∃ A B : Fin m → Finset ℕ, OneCross a b A B

/-- The largest size `m(a, b, 1)` of a 1-cross intersecting set pair system. -/
noncomputable def maxSize (a b : ℕ) : ℕ := sSup {m | HasSystem m a b}

/-- A system over any index type and any ground set can be moved to `ℕ`. -/
theorem hasSystem_of {ι α : Type*} [Fintype ι] [DecidableEq α] {a b : ℕ}
    {A B : ι → Finset α} (h : OneCross a b A B) : HasSystem (Fintype.card ι) a b := by
  let U : Finset α := univ.biUnion A ∪ univ.biUnion B
  have hA : ∀ i, A i ⊆ U := fun i =>
    (Finset.subset_biUnion_of_mem A (mem_univ i)).trans subset_union_left
  have hB : ∀ i, B i ⊆ U := fun i =>
    (Finset.subset_biUnion_of_mem B (mem_univ i)).trans subset_union_right
  let φ : α → ℕ := fun x => if hx : x ∈ U then U.equivFin ⟨x, hx⟩ else 0
  have hφ : Set.InjOn φ U := by
    intro x hx y hy hxy
    have hx' : x ∈ U := hx
    have hy' : y ∈ U := hy
    simp only [φ, hx', hy', dite_true] at hxy
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext hxy))
  let e := (Fintype.equivFin ι).symm
  have hinter : ∀ i j, ((A i).image φ ∩ (B j).image φ).card = (A i ∩ B j).card := by
    intro i j
    rw [← Finset.image_inter_of_injOn _ _ (hφ.mono (by
      intro x hx
      rcases hx with hx | hx
      · exact hA i hx
      · exact hB j hx))]
    exact Finset.card_image_of_injOn (hφ.mono fun x hx => hA i (Finset.mem_inter.1 hx).1)
  refine ⟨fun k => (A (e k)).image φ, fun k => (B (e k)).image φ, ?_, ?_, ?_, ?_⟩
  · exact fun k => Finset.card_image_le.trans (h.card_left _)
  · exact fun k => Finset.card_image_le.trans (h.card_right _)
  · intro k
    rw [hinter, h.self]
  · intro k l hkl
    rw [hinter, h.cross _ _ (e.injective.ne hkl)]

/-- The product construction of Füredi, Gyárfás and Király. -/
theorem HasSystem.mul {m m' a a' b b' : ℕ} (h : HasSystem m a b) (h' : HasSystem m' a' b') :
    HasSystem (m * m') (a + a') (b + b') := by
  obtain ⟨A, B, h⟩ := h
  obtain ⟨A', B', h'⟩ := h'
  let P : Fin m × Fin m' → Finset (ℕ ⊕ (Fin m × ℕ)) :=
    fun p => (A p.1).disjSum ({p.1} ×ˢ A' p.2)
  let Q : Fin m × Fin m' → Finset (ℕ ⊕ (Fin m × ℕ)) :=
    fun p => (B p.1).disjSum ({p.1} ×ˢ B' p.2)
  have hinter : ∀ p q, (P p ∩ Q q).card =
      (A p.1 ∩ B q.1).card + (({p.1} ∩ {q.1} : Finset (Fin m)) ×ˢ (A' p.2 ∩ B' q.2)).card := by
    intro p q
    rw [← Finset.card_disjSum]
    congr 1
    ext x
    rcases x with x | x <;>
      simp only [P, Q, mem_inter, inl_mem_disjSum, inr_mem_disjSum, mem_product]
    tauto
  have hsys : OneCross (a + a') (b + b') P Q := by
    refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p q hpq => ?_⟩
    · simp only [P, Finset.card_disjSum, Finset.card_product, Finset.card_singleton, one_mul]
      exact add_le_add (h.card_left _) (h'.card_left _)
    · simp only [Q, Finset.card_disjSum, Finset.card_product, Finset.card_singleton, one_mul]
      exact add_le_add (h.card_right _) (h'.card_right _)
    · rw [hinter, Finset.card_product, h.self, h'.self]
      simp
    · rw [hinter, Finset.card_product]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
        rw [h1, h.self, h'.cross _ _ h2]
        simp
      · rw [h.cross _ _ h1, Finset.singleton_inter_of_notMem (by simpa using h1)]
        simp
  have := hasSystem_of hsys
  simpa using this

lemma HasSystem.pow {m a b : ℕ} (h : HasSystem m a b) (k : ℕ) :
    HasSystem (m ^ k) (k * a) (k * b) := by
  induction k with
  | zero =>
    exact ⟨fun _ => ∅, fun _ => ∅, by simp, by simp, by simp, fun i j hij =>
      absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul h

/-- The bound with a constant factor. The constants do not depend on `a`, `b` or the system. -/
theorem exists_rate_const : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ m a b : ℕ,
    HasSystem m a b → (m : ℝ) ≤ C * Real.exp ((1 - ε) * √((a : ℝ) * b)) := by
  obtain ⟨c, hc, K, hK, h⟩ := log_bound
  have hc1 : 0 < 1 + c := by linarith
  refine ⟨c / (1 + c), by positivity, (div_lt_one hc1).2 (by linarith), Real.exp (K / (1 + c)),
    Real.exp_pos _, ?_⟩
  rintro m a b ⟨A, B, hAB⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero]; positivity
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h1 := h (Fin m) ℕ a b A B hAB
  rw [Fintype.card_fin] at h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_add, ← Real.log_le_iff_le_exp hm0]
  have e : K / (1 + c) + (1 - c / (1 + c)) * √((a : ℝ) * b) =
      (K + √((a : ℝ) * b)) / (1 + c) := by
    field_simp
    ring
  rw [e, le_div_iff₀ hc1]
  linarith

/-- If `x ^ k ≤ C * y ^ k` for all `k`, then `x ≤ y`. -/
lemma le_of_pow_le_mul_pow {x y C : ℝ} (hy : 0 < y)
    (h : ∀ k : ℕ, x ^ k ≤ C * y ^ k) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  have h1 : 1 < x / y := (one_lt_div hy).2 hxy
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  exact absurd (h k) (not_le.2 hk)

/-- The bound without a constant factor, for systems of `m` pairs. It holds with every `ε` for
which the bound with a constant factor holds, because powers of systems are systems. -/
theorem exists_rate_numbers : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ m a b : ℕ, HasSystem m a b →
    (m : ℝ) ≤ Real.exp ((1 - ε) * √((a : ℝ) * b)) := by
  obtain ⟨ε, h0, h1, C, -, hC⟩ := exists_rate_const
  refine ⟨ε, h0, h1, fun m a b h => ?_⟩
  refine le_of_pow_le_mul_pow (C := C) (Real.exp_pos _) fun k => ?_
  have h2 := hC _ _ _ (h.pow k)
  have h3 : √(((k * a : ℕ) : ℝ) * ((k * b : ℕ) : ℝ)) = k * √((a : ℝ) * b) := by
    push_cast
    rw [show (k : ℝ) * a * (k * b) = (k : ℝ) ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]
  rw [h3] at h2
  rw [← Real.exp_nat_mul]
  push_cast at h2
  convert h2 using 3
  ring

/-- **Main theorem.** There is an absolute `ε > 0` such that every 1-cross intersecting set pair
system with set sizes at most `a` and `b` has at most `exp ((1 - ε) * √(a * b))` pairs. The index
set is any finite type and the ground set is any type. -/
theorem exists_rate : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ (ι : Type*) (α : Type*) [Fintype ι]
    [DecidableEq α] (a b : ℕ) (A B : ι → Finset α), OneCross a b A B →
    (Fintype.card ι : ℝ) ≤ Real.exp ((1 - ε) * √((a : ℝ) * b)) := by
  obtain ⟨ε, h0, h1, h⟩ := exists_rate_numbers
  exact ⟨ε, h0, h1, fun ι α _ _ a b A B hAB => h _ _ _ (hasSystem_of hAB)⟩

lemma bddAbove_sizes (a b : ℕ) : BddAbove {m | HasSystem m a b} := by
  obtain ⟨ε, -, -, h⟩ := exists_rate_numbers
  exact ⟨⌊Real.exp ((1 - ε) * √((a : ℝ) * b))⌋₊, fun m hm => Nat.le_floor (h m a b hm)⟩

lemma hasSystem_one (a b : ℕ) : HasSystem 1 a b :=
  ⟨fun _ => ∅, fun _ => ∅, by simp, by simp, by simp, fun i j hij =>
    absurd (Subsingleton.elim i j) hij⟩

/-- The maximum is attained. -/
theorem maxSize_isGreatest (a b : ℕ) : IsGreatest {m | HasSystem m a b} (maxSize a b) :=
  ⟨Nat.sSup_mem ⟨1, hasSystem_one a b⟩ (bddAbove_sizes a b),
    fun _ hm => le_csSup (bddAbove_sizes a b) hm⟩

lemma one_le_maxSize (a b : ℕ) : 1 ≤ maxSize a b :=
  (maxSize_isGreatest a b).2 (hasSystem_one a b)

/-- `m(a + a', b + b', 1) ≥ m(a, b, 1) * m(a', b', 1)`. -/
theorem maxSize_mul_le (a a' b b' : ℕ) :
    maxSize a b * maxSize a' b' ≤ maxSize (a + a') (b + b') :=
  (maxSize_isGreatest _ _).2 ((maxSize_isGreatest a b).1.mul (maxSize_isGreatest a' b').1)

/-- Theorem 1 of the written proof, the bound with a constant. -/
theorem maxSize_le_const_mul_exp : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ a b : ℕ,
    (maxSize a b : ℝ) ≤ C * Real.exp ((1 - ε) * √((a : ℝ) * b)) := by
  obtain ⟨ε, h0, -, C, -, h⟩ := exists_rate_const
  exact ⟨ε, h0, C, fun a b => h _ a b (maxSize_isGreatest a b).1⟩

/-- Corollary 5 of the written proof, the bound without a constant. -/
theorem maxSize_le_exp : ∃ ε : ℝ, 0 < ε ∧ ∀ a b : ℕ,
    (maxSize a b : ℝ) ≤ Real.exp ((1 - ε) * √((a : ℝ) * b)) := by
  obtain ⟨ε, h0, -, h⟩ := exists_rate_numbers
  exact ⟨ε, h0, fun a b => h _ a b (maxSize_isGreatest a b).1⟩

/-- Five pairs of sets of size `2`, from the edges of a pentagon. -/
lemma hasSystem_five : HasSystem 5 2 2 := by
  have h : OneCross 2 2 (fun i : Fin 5 => ({i, i + 1} : Finset (Fin 5)))
      (fun i : Fin 5 => ({i + 2, i + 4} : Finset (Fin 5))) := by
    constructor <;> decide
  simpa using hasSystem_of h

/-- The sequence `m(n, n, 1) ^ (1 / n)` converges. -/
theorem tendsto_growth : ∃ L : ℝ,
    Tendsto (fun n : ℕ => (maxSize n n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) := by
  have hpos : ∀ n, (0 : ℝ) < maxSize n n := fun n => by exact_mod_cast one_le_maxSize n n
  let u : ℕ → ℝ := fun n => -Real.log (maxSize n n)
  have hsub : Subadditive u := by
    intro m n
    have h1 : ((maxSize m m : ℝ) * maxSize n n) ≤ maxSize (m + n) (m + n) := by
      exact_mod_cast maxSize_mul_le m n m n
    have h2 := Real.log_le_log (mul_pos (hpos m) (hpos n)) h1
    rw [Real.log_mul (hpos m).ne' (hpos n).ne'] at h2
    simp only [u]
    linarith
  obtain ⟨ε, h0, h⟩ := maxSize_le_exp
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := (Real.log_le_iff_le_exp (hpos n)).2 (h n n)
      rw [Real.sqrt_mul_self hn0.le] at h1
      change -1 ≤ -Real.log (maxSize n n) / n
      rw [le_div_iff₀ hn0]
      nlinarith
  refine ⟨Real.exp (-hsub.lim), ?_⟩
  have h1 := (Real.continuous_exp.tendsto _).comp (hsub.tendsto_lim hbdd).neg
  refine h1.congr fun n => ?_
  rw [Real.rpow_def_of_pos (hpos n)]
  simp only [Function.comp, u]
  congr 1
  ring

/-- The limit of `m(n, n, 1) ^ (1 / n)` exists and lies between `√5` and `exp (1 - ε)`. -/
theorem exists_limit : ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℝ,
    Tendsto (fun n : ℕ => (maxSize n n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      √5 ≤ L ∧ L ≤ Real.exp (1 - ε) ∧ L < Real.exp 1 := by
  obtain ⟨L, hL⟩ := tendsto_growth
  obtain ⟨ε, h0, h⟩ := maxSize_le_exp
  have hup : L ≤ Real.exp (1 - ε) := by
    refine le_of_tendsto hL ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h n n
    rw [Real.sqrt_mul_self hn0.le] at h1
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    field_simp
  refine ⟨ε, h0, L, hL, ?_, hup, hup.trans_lt (Real.exp_lt_exp.2 (by linarith))⟩
  have hsub : Tendsto (fun k : ℕ => k * 2) atTop atTop :=
    tendsto_id.atTop_mul_const' (by norm_num)
  refine ge_of_tendsto (hL.comp hsub) ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (5 : ℝ) ^ k ≤ maxSize (k * 2) (k * 2) := by
    exact_mod_cast (maxSize_isGreatest _ _).2 (hasSystem_five.pow k)
  have h2 : √5 = ((5 : ℝ) ^ k) ^ (1 / ((k * 2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
  rw [h2]
  exact Real.rpow_le_rpow (by positivity) h1 (by positivity)

/-- The answer to Problem 6 of King, Van Magnan and Palmer. -/
theorem limit_lt_e : ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℝ,
    Tendsto (fun n : ℕ => (maxSize n n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      L ≤ Real.exp 1 - ε := by
  obtain ⟨-, -, L, hL, -, -, hlt⟩ := exists_limit
  exact ⟨Real.exp 1 - L, by linarith, L, hL, by linarith⟩

/-- Corollary 5 with the `ε` of Theorem 1: the constant can be removed without changing `ε`. -/
theorem maxSize_le_exp_of_const {ε C : ℝ}
    (h : ∀ a b : ℕ, (maxSize a b : ℝ) ≤ C * Real.exp ((1 - ε) * √((a : ℝ) * b))) (a b : ℕ) :
    (maxSize a b : ℝ) ≤ Real.exp ((1 - ε) * √((a : ℝ) * b)) := by
  refine le_of_pow_le_mul_pow (C := C) (Real.exp_pos _) fun k => ?_
  have h1 : ((maxSize a b : ℝ)) ^ k ≤ maxSize (k * a) (k * b) := by
    exact_mod_cast (maxSize_isGreatest _ _).2 ((maxSize_isGreatest a b).1.pow k)
  have h2 := h (k * a) (k * b)
  have h3 : √(((k * a : ℕ) : ℝ) * ((k * b : ℕ) : ℝ)) = k * √((a : ℝ) * b) := by
    push_cast
    rw [show (k : ℝ) * a * (k * b) = (k : ℝ) ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k)]
  rw [h3] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- Every growth limit is at most `exp (1 - ε)` for each `ε` that is valid in Theorem 1. -/
theorem limit_le_of_const {ε C L : ℝ}
    (h : ∀ a b : ℕ, (maxSize a b : ℝ) ≤ C * Real.exp ((1 - ε) * √((a : ℝ) * b)))
    (hL : Tendsto (fun n : ℕ => (maxSize n n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) :
    L ≤ Real.exp (1 - ε) := by
  refine le_of_tendsto hL ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := maxSize_le_exp_of_const h n n
  rw [Real.sqrt_mul_self hn0.le] at h1
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_mul]
  congr 1
  field_simp

/-- The bound of King, Van Magnan and Palmer. -/
theorem maxSize_le_exp_sqrt (a b : ℕ) : (maxSize a b : ℝ) ≤ Real.exp √((a : ℝ) * b) := by
  obtain ⟨ε, h0, h⟩ := maxSize_le_exp
  refine (h a b).trans (Real.exp_le_exp.2 ?_)
  nlinarith [Real.sqrt_nonneg ((a : ℝ) * b)]

/-- If all first sets are empty, there is at most one pair. -/
theorem maxSize_zero_left (b : ℕ) : maxSize 0 b = 1 := by
  refine le_antisymm ?_ (one_le_maxSize 0 b)
  have h := maxSize_le_exp_sqrt 0 b
  simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, Real.exp_zero] at h
  exact_mod_cast h

/-- Two pairs of singletons are the largest system with set sizes at most `1`. -/
theorem maxSize_one_one : maxSize 1 1 = 2 := by
  apply le_antisymm
  · have h := maxSize_le_exp_sqrt 1 1
    have h3 : (maxSize 1 1 : ℝ) < 3 := by
      refine h.trans_lt ?_
      simp only [Nat.cast_one, mul_one, Real.sqrt_one]
      linarith [Real.exp_one_lt_d9]
    have : maxSize 1 1 < 3 := by exact_mod_cast h3
    omega
  · refine (maxSize_isGreatest 1 1).2 ⟨fun i => {i.val}, fun i => {1 - i.val}, ?_⟩
    constructor <;> decide

end OneCrossSetPairs
