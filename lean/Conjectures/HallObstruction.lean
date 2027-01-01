/-
The Hall obstruction to a signed permanent lower bound, after
`results/real-van-der-waerden-radius/hall-bound.md`.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HallObstruction

open Finset Matrix

variable {n : ℕ}

/-- Every row and every column sums to one. Entries may be negative. -/
structure LineSumsOne (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  row : ∀ i, ∑ j, A i j = 1
  col : ∀ j, ∑ i, A i j = 1

/-- The squared Frobenius distance to the matrix with every entry `1 / n`. -/
noncomputable def distSq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - 1 / n) ^ 2

/-- The nonzero entries contain no permutation. -/
def Obstructed (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ i, A i (σ i) = 0

/-- The square of the sharp distance: `1 + n / (a b)` with `a + b = n - 1` balanced. -/
noncomputable def radiusSq (n : ℕ) : ℝ :=
  1 + n / (((n - 1) / 2 : ℕ) * (n - 1 - (n - 1) / 2 : ℕ) : ℝ)

theorem radiusSq_odd {k : ℕ} (hk : 1 ≤ k) :
    radiusSq (2 * k + 1) = (((2 * k + 1 : ℕ) + 1 : ℝ) / ((2 * k + 1 : ℕ) - 1)) ^ 2 := by
  have e : (2 * k + 1 - 1) / 2 = k := by omega
  have e' : 2 * k + 1 - 1 - k = k := by omega
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [radiusSq, e, e']
  push_cast
  rw [show (2 : ℝ) * k + 1 - 1 = 2 * k by ring]
  field_simp
  ring

theorem radiusSq_even {k : ℕ} (hk : 2 ≤ k) :
    radiusSq (2 * k) = ((2 * k : ℕ) + 2 : ℝ) / ((2 * k : ℕ) - 2) := by
  have e : (2 * k - 1) / 2 = k - 1 := by omega
  have e' : 2 * k - 1 - (k - 1) = k := by omega
  have kr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (k : ℝ) - 1 ≠ 0 := by
    intro h
    linarith
  have k2 : (2 : ℝ) * k - 2 ≠ 0 := by
    intro h
    linarith
  rw [radiusSq, e, e', Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  field_simp
  ring

theorem sum_sq_ge {ι : Type*} (S : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : c = ∑ i ∈ S, f i)
    (h : 0 < S.card) : c ^ 2 / S.card ≤ ∑ i ∈ S, f i ^ 2 := by
  have : (0 : ℝ) < S.card := by exact_mod_cast h
  rw [div_le_iff₀ this, hc, mul_comm]
  exact sq_sum_le_card_mul_sum_sq

/-- A rectangle of `a` rows and `b` columns with total `c` has at least `c ^ 2 / (a b)` as its
sum of squares. -/
theorem block_ge (f : Fin n → Fin n → ℝ) (R C : Finset (Fin n)) {c : ℝ}
    (hc : c = ∑ i ∈ R, ∑ j ∈ C, f i j) (hR : 0 < R.card) (hC : 0 < C.card) :
    c ^ 2 / (R.card * C.card) ≤ ∑ i ∈ R, ∑ j ∈ C, f i j ^ 2 := by
  have := sum_sq_ge (R ×ˢ C) (fun p => f p.1 p.2) (c := c) (by rw [sum_product]; exact hc)
    (by rw [card_product]; exact Nat.mul_pos hR hC)
  rwa [card_product, sum_product, Nat.cast_mul] at this

/-- A product with a fixed sum is largest when the factors are balanced. -/
theorem mul_le_balanced {x y u v : ℕ} (sum : x + y = u + v) (near : v = u ∨ v = u + 1) :
    x * y ≤ u * v := by
  zify at sum ⊢
  have e : (y : ℤ) = u + v - x := by omega
  rcases near with h | h
  · rw [e, h]
    nlinarith [sq_nonneg ((x : ℤ) - u)]
  · have : 0 ≤ ((x : ℤ) - u) * ((x : ℤ) - u - 1) := by
      rcases le_or_gt (x : ℤ) u with c | c
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    rw [e, h]
    push_cast
    nlinarith

/-- **The distance bound.** An obstructed matrix with unit line sums is at least as far from
the constant matrix as the sharp radius. -/
theorem radiusSq_le_distSq (n3 : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : LineSumsOne A)
    (ob : Obstructed A) : radiusSq n ≤ distSq A := by
  classical
  -- Hall's theorem gives `p` rows with fewer than `p` neighbouring columns
  obtain ⟨R, Q, hQ, zero⟩ : ∃ R Q : Finset (Fin n), Q.card < R.card ∧
      ∀ i ∈ R, ∀ j ∉ Q, A i j = 0 := by
    by_contra no
    have hall : ∀ s : Finset (Fin n),
        s.card ≤ (s.biUnion fun i => univ.filter fun j => A i j ≠ 0).card := by
      intro s
      by_contra c
      refine no ⟨s, _, not_le.1 c, fun i hi j hj => ?_⟩
      by_contra ne
      exact hj (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, ne⟩⟩)
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
    obtain ⟨i, hi⟩ := ob (Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj))
    exact (mem_filter.1 (hf i)).2 hi
  set p := R.card with hp
  set q := Q.card with hq
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have inner : ∀ i ∈ R, ∑ j ∈ Q, A i j = 1 := by
    intro i hi
    rw [← hA.row i]
    exact sum_subset (subset_univ _) fun j _ hj => zero i hi j hj
  have q1 : 1 ≤ q := by
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < R.card)
    refine card_pos.2 (nonempty_iff_ne_empty.2 fun e => ?_)
    have := inner i hi
    rw [e, sum_empty] at this
    exact zero_ne_one this
  have qn : q < n := by
    have := card_le_univ R
    rw [Fintype.card_fin] at this
    omega
  have Qc : (Qᶜ).card = n - q := by rw [card_compl, Fintype.card_fin]
  have pn : p < n := by
    have le := card_le_univ R
    rw [Fintype.card_fin] at le
    refine lt_of_le_of_ne le fun e => ?_
    have all : R = univ := eq_univ_of_card _ (by rw [Fintype.card_fin, ← hp, e])
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < (Qᶜ).card)
    have := hA.col j
    rw [sum_eq_zero fun i _ => zero i (all ▸ mem_univ i) j (mem_compl.1 hj)] at this
    exact zero_ne_one this
  have Rc : (Rᶜ).card = n - p := by rw [card_compl, Fintype.card_fin]
  -- the totals of the four blocks
  have split : ∀ (S : Finset (Fin n)) (f : Fin n → ℝ), ∑ i ∈ S, f i + ∑ i ∈ Sᶜ, f i = ∑ i, f i :=
    fun S f => sum_add_sum_compl S f
  set X : Fin n → Fin n → ℝ := fun i j => A i j - 1 / n with hX
  have total : ∀ (S T : Finset (Fin n)),
      ∑ i ∈ S, ∑ j ∈ T, X i j = (∑ i ∈ S, ∑ j ∈ T, A i j) - S.card * T.card / n := by
    intro S T
    simp only [hX, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have a11 : ∑ i ∈ R, ∑ j ∈ Q, A i j = p := by
    rw [sum_congr rfl inner, sum_const, nsmul_eq_mul, mul_one]
  have a12 : ∑ i ∈ R, ∑ j ∈ Qᶜ, A i j = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => zero i hi j (mem_compl.1 hj)
  have a22 : ∑ i ∈ Rᶜ, ∑ j ∈ Qᶜ, A i j = (n - q : ℝ) := by
    have all : ∑ i, ∑ j ∈ Qᶜ, A i j = (n - q : ℝ) := by
      refine Finset.sum_comm.trans ?_
      rw [sum_congr rfl fun j _ => hA.col j, sum_const, Qc, nsmul_eq_mul, mul_one,
        Nat.cast_sub qn.le]
    rw [← split R, a12, zero_add] at all
    exact all
  have a21 : ∑ i ∈ Rᶜ, ∑ j ∈ Q, A i j = (q - p : ℝ) := by
    have all : ∑ i ∈ Rᶜ, ∑ j, A i j = (n - p : ℝ) := by
      rw [sum_congr rfl fun i _ => hA.row i, sum_const, Rc, nsmul_eq_mul, mul_one,
        Nat.cast_sub pn.le]
    rw [sum_congr rfl fun i _ => (split Q (A i)).symm, sum_add_distrib, a22] at all
    linarith
  have Qpos : 0 < (Qᶜ).card := by omega
  have Rpos : 0 < (Rᶜ).card := by omega
  have b11 := block_ge X R Q (total R Q).symm (by omega) (by omega)
  have b12 := block_ge X R Qᶜ (total R Qᶜ).symm (by omega) Qpos
  have b21 := block_ge X Rᶜ Q (total Rᶜ Q).symm Rpos (by omega)
  have b22 := block_ge X Rᶜ Qᶜ (total Rᶜ Qᶜ).symm Rpos Qpos
  rw [a11, ← hp, ← hq] at b11
  rw [a12, ← hp, Qc] at b12
  rw [a21, Rc, ← hq] at b21
  rw [a22, Rc, Qc] at b22
  have whole : distSq A = (∑ i ∈ R, ∑ j ∈ Q, X i j ^ 2) + (∑ i ∈ R, ∑ j ∈ Qᶜ, X i j ^ 2)
      + (∑ i ∈ Rᶜ, ∑ j ∈ Q, X i j ^ 2) + ∑ i ∈ Rᶜ, ∑ j ∈ Qᶜ, X i j ^ 2 := by
    have cols : ∀ i, ∑ j, X i j ^ 2 = ∑ j ∈ Q, X i j ^ 2 + ∑ j ∈ Qᶜ, X i j ^ 2 :=
      fun i => (split Q _).symm
    change ∑ i, ∑ j, X i j ^ 2 = _
    rw [← split R, sum_congr rfl fun i _ => cols i, sum_congr rfl fun i _ => cols i,
      sum_add_distrib, sum_add_distrib]
    ring
  have pr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have qr : (1 : ℝ) ≤ q := by exact_mod_cast q1
  have pnr : (p : ℝ) + 1 ≤ n := by exact_mod_cast pn
  have qpr : (q : ℝ) + 1 ≤ p := by exact_mod_cast hQ
  have np : (n : ℝ) - p ≠ 0 := by
    intro h
    linarith
  have nq : (n : ℝ) - q ≠ 0 := by
    intro h
    linarith
  have qne : (q : ℝ) ≠ 0 := by
    intro h
    linarith
  rw [Nat.cast_sub qn.le] at b12 b22
  rw [Nat.cast_sub pn.le] at b21 b22
  have sum : (p : ℝ) * (n - q) / (q * (n - p)) ≤ distSq A := by
    have e : (p : ℝ) * (n - q) / (q * (n - p))
        = ((p : ℝ) - p * q / n) ^ 2 / (p * q)
          + ((0 : ℝ) - p * (n - q : ℝ) / n) ^ 2 / (p * (n - q))
          + ((q : ℝ) - p - (n - p : ℝ) * q / n) ^ 2 / ((n - p) * q)
          + ((n : ℝ) - q - (n - p) * (n - q) / n) ^ 2 / ((n - p) * (n - q)) := by
      have nne := nr.ne'
      have pne := pr.ne'
      field_simp
      ring
    rw [e, whole]
    exact add_le_add (add_le_add (add_le_add b11 b12) b21) b22
  refine le_trans ?_ sum
  -- the smallest value takes `q = p - 1` and the two factors balanced
  set u := (n - 1) / 2 with hu
  set v := n - 1 - u with hv
  have u1 : 1 ≤ u := by omega
  have v1 : 1 ≤ v := by omega
  have prod : (p - 1) * (n - p) ≤ u * v :=
    mul_le_balanced (by omega) (by omega)
  have prodr : ((p : ℝ) - 1) * (n - p) ≤ u * v := by
    have : (((p - 1) * (n - p) : ℕ) : ℝ) ≤ ((u * v : ℕ) : ℝ) := by exact_mod_cast prod
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pred (by omega : 0 < p), Nat.cast_sub pn.le] at this
  have p1 : (0 : ℝ) < p - 1 := by linarith
  have npp : (0 : ℝ) < n - p := by linarith
  have step : 1 + (n : ℝ) / ((p - 1) * (n - p)) ≤ (p : ℝ) * (n - q) / (q * (n - p)) := by
    have e : 1 + (n : ℝ) / ((p - 1) * (n - p)) = (p : ℝ) * (n - p + 1) / ((p - 1) * (n - p)) := by
      have := p1.ne'
      field_simp
      ring
    rw [e, div_le_div_iff₀ (mul_pos p1 npp) (mul_pos (by linarith) npp)]
    have key : ((n : ℝ) - p + 1) * q ≤ (n - q) * (p - 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p - 1 - q) (by linarith : (0 : ℝ) ≤ n)]
    have := mul_le_mul_of_nonneg_left key (mul_pos pr npp).le
    linear_combination this
  refine le_trans ?_ step
  rw [radiusSq, ← hu, ← hv]
  gcongr

/-- The extremal block matrix: `a` is the number of marked columns. -/
noncomputable def blockMatrix (n a : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i.val < a + 1 then (if j.val < a then 1 / a else 0)
  else (if j.val < a then -(1 / (a * (n - 1 - a : ℕ))) else 1 / (n - 1 - a : ℕ))

theorem sum_ite_lt {k m : ℕ} (h : m ≤ k) (x y : ℝ) :
    ∑ j : Fin k, (if j.val < m then x else y) = m * x + (k - m : ℕ) * y := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < m then x else y]
  rw [← sum_range_add_sum_Ico _ h]
  rw [sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj),
    sum_congr rfl fun j hj => ite_eq_right (not_lt.2 (mem_Ico.1 hj).1),
    sum_const, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul]

/-- **Sharpness.** Some obstructed matrix with unit line sums is at exactly the radius. -/
theorem exists_obstructed (n3 : 3 ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℝ,
    LineSumsOne A ∧ Obstructed A ∧ distSq A = radiusSq n := by
  set a := (n - 1) / 2 with ha
  set b := n - 1 - a with hb
  have a1 : 1 ≤ a := by omega
  have b1 : 1 ≤ b := by omega
  have nab : n = a + b + 1 := by omega
  have ar : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have br : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have nr : (n : ℝ) = a + b + 1 := by exact_mod_cast nab
  have nne : (a : ℝ) + b + 1 ≠ 0 := nr ▸ Nat.cast_ne_zero.2 (by omega)
  have na : n - a = b + 1 := by omega
  have na1 : n - (a + 1) = b := by omega
  have e : ∀ i j : Fin n, blockMatrix n a i j
      = if i.val < a + 1 then (if j.val < a then 1 / (a : ℝ) else 0)
        else (if j.val < a then -(1 / ((a : ℝ) * b)) else 1 / (b : ℝ)) := fun _ _ => rfl
  refine ⟨blockMatrix n a, ⟨fun i => ?_, fun j => ?_⟩, fun σ => ?_, ?_⟩
  · simp only [e]
    split_ifs with h
    · rw [sum_ite_lt (by omega)]
      field_simp
      ring
    · rw [sum_ite_lt (by omega), na]
      push_cast
      field_simp
      ring
  · simp only [e]
    by_cases h : j.val < a
    · simp only [ite_eq_left h]
      rw [sum_ite_lt (by omega), na1]
      push_cast
      field_simp
      ring
    · simp only [ite_eq_right h]
      rw [sum_ite_lt (by omega), na1]
      push_cast
      field_simp
      ring
  · -- the first `a + 1` rows have only `a` columns
    by_contra no
    push Not at no
    have maps : ∀ i ∈ (univ.filter fun i : Fin n => i.val < a + 1),
        σ i ∈ univ.filter fun j : Fin n => j.val < a := by
      intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra c
      exact no i (by rw [e, ite_eq_left hi.2, ite_eq_right c])
    have card : ∀ m ≤ n, (univ.filter fun i : Fin n => i.val < m).card = m := by
      intro m hm
      have : (univ.filter fun i : Fin n => i.val < m)
          = (univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨x, h⟩ => h ▸ x.isLt⟩
      rw [this, card_map, card_univ, Fintype.card_fin]
    have := card_le_card_of_injOn σ maps σ.injective.injOn
    rw [card _ (by omega), card _ (by omega)] at this
    omega
  · have row : ∀ i : Fin n, ∑ j, (blockMatrix n a i j - 1 / n) ^ 2
        = if i.val < a + 1 then a * (1 / (a : ℝ) - 1 / n) ^ 2 + (b + 1) * (0 - 1 / (n : ℝ)) ^ 2
          else a * (-(1 / ((a : ℝ) * b)) - 1 / n) ^ 2 + (b + 1) * (1 / (b : ℝ) - 1 / n) ^ 2 := by
      intro i
      simp only [e]
      split_ifs with h
      all_goals
        simp only [apply_ite fun x : ℝ => (x - 1 / (n : ℝ)) ^ 2]
        rw [sum_ite_lt (by omega), na]
        push_cast
        rfl
    rw [distSq, sum_congr rfl fun i _ => row i, sum_ite_lt (by omega), na1, radiusSq, ← ha,
      ← hb, nr]
    push_cast
    field_simp
    ring

/-- The permanent at the constant matrix. -/
noncomputable def centre (n : ℕ) : ℝ := n.factorial / (n : ℝ) ^ n

/-- **The radius obstruction.** Strictly inside the sharp distance there is a matrix with unit
line sums whose permanent is below that of the constant matrix. -/
theorem exists_small_permanent (n3 : 3 ≤ n) : ∃ A : Matrix (Fin n) (Fin n) ℝ,
    LineSumsOne A ∧ distSq A < radiusSq n ∧ A.permanent < centre n := by
  obtain ⟨B, hB, ob, dist⟩ := exists_obstructed n3
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have cpos : 0 < centre n := by
    unfold centre
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  have rpos : 0 < radiusSq n := by
    unfold radiusSq
    positivity
  -- move a little towards the constant matrix
  set M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h => Matrix.of fun i j =>
    (1 - h) * B i j + h * (1 / n) with hM
  have per0 : (M 0).permanent = 0 := by
    have : M 0 = B := by
      ext i j
      simp [hM]
    rw [this, Matrix.permanent]
    refine sum_eq_zero fun σ _ => ?_
    obtain ⟨i, hi⟩ := ob σ⁻¹
    refine prod_eq_zero (mem_univ (σ⁻¹ i)) ?_
    have : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    rw [this]
    exact hi
  have cont : Continuous fun h => (M h).permanent := by
    unfold Matrix.permanent
    refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => ?_
    simp only [hM, Matrix.of_apply]
    fun_prop
  have near : ∀ᶠ h in nhds (0 : ℝ), (M h).permanent < centre n :=
    cont.continuousAt.eventually_lt_const (by
      change (M 0).permanent < _
      rw [per0]
      exact cpos)
  obtain ⟨ε, ε0, small⟩ := Metric.eventually_nhds_iff.1 near
  set h := min (ε / 2) (1 / 2) with hh
  have h0 : 0 < h := lt_min (by linarith) (by norm_num)
  have h1 : h ≤ 1 / 2 := min_le_right _ _
  have line : ∀ f : Fin n → ℝ, ∑ j, f j = 1 → ∑ j, ((1 - h) * f j + h * (1 / n)) = 1 := by
    intro f hf
    rw [sum_add_distrib, ← mul_sum, hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := nr.ne'
    field_simp
    ring
  refine ⟨M h, ⟨fun i => line _ (hB.row i), fun j => line (fun i => B i j) (hB.col j)⟩, ?_,
    small ?_⟩
  · have : distSq (M h) = (1 - h) ^ 2 * distSq B := by
      rw [distSq, distSq, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [hM, Matrix.of_apply]
      ring
    rw [this, dist]
    refine mul_lt_of_lt_one_left rpos ?_
    nlinarith
  · rw [Real.dist_eq, sub_zero, abs_of_pos h0]
    exact (min_le_left _ _).trans_lt (by linarith)

/-- Any radius within which the lower bound holds for every matrix is smaller than the sharp
obstruction distance. -/
theorem radius_lt (n3 : 3 ≤ n) {r : ℝ}
    (h : ∀ A : Matrix (Fin n) (Fin n) ℝ, LineSumsOne A → distSq A ≤ r ^ 2 →
      centre n ≤ A.permanent) : r ^ 2 < radiusSq n := by
  obtain ⟨A, hA, dist, per⟩ := exists_small_permanent n3
  by_contra c
  exact absurd (h A hA (dist.le.trans (not_lt.1 c))) (not_le.2 per)

end HallObstruction
