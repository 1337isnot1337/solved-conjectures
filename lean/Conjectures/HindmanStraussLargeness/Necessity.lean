import Conjectures.HindmanStraussLargeness.Rotation
import Conjectures.HindmanStraussLargeness.Quasi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Real.Irrational

/-!
# Dependent rows do not preserve strong centrality

A negative entry or a zero row is excluded by a thick set of inputs with a nonpositive output. For
distinct nonzero rows with nonnegative entries and a relation with integer coefficients, intervals
around the outputs of one fixed input, on widely separated scales, select the side of an irrational
rotation according to the sign of the coefficient of the row. On a thick set of inputs the relation
then forces an integer strictly between zero and one.
-/

open Finset Filter Matrix
open scoped Topology

namespace HindmanStraussLargeness

open HindmanStraussDensityJ (mem_add toZ mem_solPNat_iff)
open EssentialCrMatrixPreimages (im im_apply solPNat)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-! ### Thick sets -/

/-- The ultrafilters containing a thick set include a minimal left ideal. -/
theorem exists_ideal_of_thick {S : Type*} [AddCommSemigroup S] {P : Set S}
    (h : ∀ F : Finset S, ∃ s, ∀ f ∈ F, f + s ∈ P) :
    ∃ L : Set (Ultrafilter S), IsMinimalLeftIdeal L ∧ ∀ p ∈ L, P ∈ p := by
  classical
  let 𝓕 : Filter S := ⨅ F : Finset S, 𝓟 {s | ∀ f ∈ F, f + s ∈ P}
  have h1 : 𝓕.NeBot := by
    have : Nonempty S := ⟨(h ∅).choose⟩
    refine iInf_neBot_of_directed (fun F H => ⟨F ∪ H, ?_, ?_⟩) fun F => ?_
    · exact principal_mono.2 fun x hx f hf => hx f (mem_union_left _ hf)
    · exact principal_mono.2 fun x hx f hf => hx f (mem_union_right _ hf)
    · exact principal_neBot_iff.2 (h F)
  obtain ⟨L, hLv, hL⟩ := (isLeftIdeal_range (Ultrafilter.of 𝓕)).exists_minimal
    Ultrafilter.continuous_add_left
  refine ⟨L, hL, fun p hp => ?_⟩
  obtain ⟨u, rfl⟩ := hLv hp
  refine mem_add.2 (mem_of_superset univ_mem fun f _ => ?_)
  exact mem_of_superset (Ultrafilter.of_le 𝓕 (mem_iInf_of_mem {f} (mem_principal_self _)))
    fun s hs => hs f (mem_singleton_self f)

/-! ### Intervals on separated scales -/

section Selector

variable {ι : Type}

/-- The positive integers in the intervals `R ^ k (t i - ε, t i + ε)` with `k ≥ 1` and `i ∈ I`. -/
def selector (t : ι → ℝ) (ε : ℝ) (R : ℕ) (I : Set ι) : Set ℕ+ :=
  {n | ∃ k : ℕ, 1 ≤ k ∧ ∃ i ∈ I, |((n : ℕ) : ℝ) - R ^ k * t i| < R ^ k * ε}

/-- The end points of the intervals before scaling. -/
def ends (t : ι → ℝ) (ε : ℝ) (e : ι × Bool) : ℝ := if e.2 then t e.1 + ε else t e.1 - ε

/-- The conditions on the scales: the end points are positive and distinct ones have distance at
least `η`, and the scales are separated by the factor `R`. -/
structure Scale (t : ι → ℝ) (ε : ℝ) (R : ℕ) (η B : ℝ) : Prop where
  eps : 0 < ε
  eta : 0 < η
  eta_le : η ≤ 1
  pos : ∀ e, 0 < ends t ε e
  le : ∀ e, ends t ε e ≤ B
  sep : ∀ i j, i ≠ j → 2 * ε ≤ |t i - t j|
  dist : ∀ e e', ends t ε e ≠ ends t ε e' → η ≤ |ends t ε e - ends t ε e'|
  scale : ∀ e e', 1 ≤ R * ends t ε e - ends t ε e'
  one_le : 1 ≤ R

theorem exists_scale [Finite ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) (hinj : Function.Injective t) :
    ∃ ε R η B, Scale t ε R η B := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ i, ε < t i) ∧
      ∀ i j, i ≠ j → 2 * ε ≤ |t i - t j| := by
    refine eventually_mem_nhdsWithin.and ((eventually_all.2 fun i => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    · exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht i))
    · by_cases h : i = j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have h2 : 0 < |t i - t j| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 (hinj.ne h)))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with ε hε _
        have : ε < |t i - t j| / 2 := hε
        linarith
  obtain ⟨ε, hε, h2, h3⟩ := h1.exists
  have hpos : ∀ e, 0 < ends t ε e := fun e => by
    have := h2 e.1
    unfold ends; split_ifs <;> linarith
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℕ, 1 ≤ R ∧ ∀ e e', 1 ≤ R * ends t ε e - ends t ε e' := by
    refine ((eventually_ge_atTop 1).and
      (eventually_all.2 fun e => eventually_all.2 fun e' => ?_)).exists
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (hpos e)
    filter_upwards [this.eventually_ge_atTop (1 + ends t ε e')] with R hR
    linarith
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ e e', ends t ε e ≠ ends t ε e' →
      η ≤ |ends t ε e - ends t ε e'| := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ 1 ∧ ∀ e e', ends t ε e ≠ ends t ε e' →
        η ≤ |ends t ε e - ends t ε e'| := by
      refine eventually_mem_nhdsWithin.and
        (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos))
        (eventually_all.2 fun e => eventually_all.2 fun e' => ?_))
      by_cases h : ends t ε e = ends t ε e'
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iic_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))] with η hη _ using hη
    exact this.exists
  obtain ⟨B, hB⟩ := (Set.finite_range (ends t ε)).bddAbove
  exact ⟨ε, R, η, B, hε, hη, hη1, hpos, fun e => hB ⟨e, rfl⟩, h3, hη2, hR, hR1⟩

variable {t : ι → ℝ} {ε η B : ℝ} {R : ℕ}

theorem Scale.pow_pos (h : Scale t ε R η B) (k : ℕ) : (0 : ℝ) < R ^ k :=
  _root_.pow_pos (by exact_mod_cast h.one_le) k

/-- End points on a larger scale lie far above those on a smaller one. -/
theorem Scale.pow_lt (h : Scale t ε R η B) {k k' : ℕ} (hk : k < k') (e e' : ι × Bool) :
    (R : ℝ) ^ k ≤ R ^ k' * ends t ε e' - R ^ k * ends t ε e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 : (1 : ℝ) ≤ R ^ m := one_le_pow₀ (by exact_mod_cast h.one_le)
  have h2 := h.scale e' e
  have h3 : (0 : ℝ) ≤ R * ends t ε e' := mul_nonneg (Nat.cast_nonneg _) (h.pos e').le
  have h4 : R * ends t ε e' ≤ R ^ m * (R * ends t ε e') := le_mul_of_one_le_left h3 h1
  calc (R : ℝ) ^ k = R ^ k * 1 := (mul_one _).symm
    _ ≤ R ^ k * (R ^ m * (R * ends t ε e') - ends t ε e) :=
      mul_le_mul_of_nonneg_left (by linarith) (h.pow_pos k).le
    _ = _ := by ring

/-- A change of the selector gives an end point between the two integers. -/
theorem exists_end {I : Set ι} {a n : ℕ+} (hn : n ∈ change (selector t ε R I) a) :
    ∃ (k : ℕ) (e : ι × Bool), ((n : ℕ) : ℝ) ≤ R ^ k * ends t ε e ∧
      R ^ k * ends t ε e ≤ (a : ℕ) + (n : ℕ) := by
  have ha : (0 : ℝ) < (a : ℕ) := Nat.cast_pos.2 a.pos
  have hcast : (((a + n : ℕ+) : ℕ) : ℝ) = (a : ℕ) + (n : ℕ) := by push_cast; rfl
  by_cases h : n ∈ selector t ε R I
  · have h' : a + n ∉ selector t ε R I := fun h' => hn ⟨fun _ => h', fun _ => h⟩
    obtain ⟨k, hk, i, hi, h1⟩ := h
    have h2 : ¬ |(((a + n : ℕ+) : ℕ) : ℝ) - R ^ k * t i| < R ^ k * ε :=
      fun h2 => h' ⟨k, hk, i, hi, h2⟩
    rw [abs_lt] at h1
    rw [abs_lt, not_and_or, hcast] at h2
    refine ⟨k, (i, true), ?_, ?_⟩
    · simp only [ends, ite_true, mul_add]; linarith
    · simp only [ends, ite_true, mul_add]
      rcases h2 with h2 | h2 <;> linarith
  · have h' : a + n ∈ selector t ε R I := by
      by_contra h'
      exact hn ⟨fun h1 => absurd h1 h, fun h1 => absurd h1 h'⟩
    obtain ⟨k, hk, i, hi, h1⟩ := h'
    have h2 : ¬ |((n : ℕ) : ℝ) - R ^ k * t i| < R ^ k * ε := fun h2 => h ⟨k, hk, i, hi, h2⟩
    rw [abs_lt, hcast] at h1
    rw [abs_lt, not_and_or] at h2
    refine ⟨k, (i, false), ?_, ?_⟩
    · simp only [ends, Bool.false_eq_true, ite_false, mul_sub]
      rcases h2 with h2 | h2 <;> linarith
    · simp only [ends, Bool.false_eq_true, ite_false, mul_sub]; linarith

theorem Scale.sparse (h : Scale t ε R η B) (I : Set ι) : SparseChanges (selector t ε R I) := by
  intro a
  refine ⟨a, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((((δ : ℕ) : ℝ) + (a : ℕ)) / η * B)
  refine ⟨N.succPNat, fun n hn h1 h2 => ?_⟩
  obtain ⟨k, e, h3, h4⟩ := exists_end h1
  obtain ⟨k', e', h5, h6⟩ := exists_end h2
  have hcast : (((δ + n : ℕ+) : ℕ) : ℝ) = (δ : ℕ) + (n : ℕ) := by push_cast; rfl
  rw [hcast] at h5 h6
  have hδ' : ((a : ℕ) : ℝ) < (δ : ℕ) := Nat.cast_lt.2 hδ
  have hk : (R : ℝ) ^ k * η ≤ (δ : ℕ) + (a : ℕ) := by
    have hp := h.pow_pos k
    rcases lt_trichotomy k k' with hkk | rfl | hkk
    · have := h.pow_lt hkk e e'
      have h7 : (R : ℝ) ^ k * η ≤ R ^ k := mul_le_of_le_one_right hp.le h.eta_le
      linarith
    · have hne : ends t ε e' ≠ ends t ε e := fun h7 => by rw [h7] at h5; linarith
      have h7 : 0 < ends t ε e' - ends t ε e := by
        refine pos_of_mul_pos_right (a := (R : ℝ) ^ k) ?_ hp.le
        rw [mul_sub]; linarith
      have h8 := h.dist _ _ hne
      rw [abs_of_pos h7] at h8
      have := mul_le_mul_of_nonneg_left h8 hp.le
      rw [mul_sub] at this
      linarith
    · have := h.pow_lt hkk e' e
      have := h.pow_pos k'
      linarith
  have h7 : ((n : ℕ) : ℝ) ≤ (((δ : ℕ) : ℝ) + (a : ℕ)) / η * B := by
    refine h3.trans ((mul_le_mul_of_nonneg_left (h.le e) (h.pow_pos k).le).trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ h.eta).2 hk) ((h.pos e).le.trans (h.le e))
  have h8 : ((N : ℕ) : ℝ) < (n : ℕ) := by
    have : N.succ ≤ (n : ℕ) := hn
    exact_mod_cast this
  linarith

/-- On its own scale each output determines its interval. -/
theorem Scale.unique (h : Scale t ε R η B) {k k' : ℕ} {i i' : ι} {y : ℝ}
    (h1 : |y - R ^ k * t i| < R ^ k * ε) (h2 : |y - R ^ k' * t i'| < R ^ k' * ε) : i = i' := by
  rw [abs_lt] at h1 h2
  rcases lt_trichotomy k k' with hk | rfl | hk
  · have h3 := h.pow_lt hk (i, true) (i', false)
    have := h.pow_pos k
    simp only [ends, ite_true, Bool.false_eq_true, ite_false, mul_add, mul_sub] at h3
    linarith
  · by_contra hne
    have hp := h.pow_pos k
    have h3 := mul_le_mul_of_nonneg_left (h.sep i i' hne) hp.le
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at h3
    have h4 : |(R : ℝ) ^ k * (t i - t i')| < R ^ k * (2 * ε) := by
      rw [abs_lt, mul_sub]; constructor <;> linarith
    linarith
  · have h3 := h.pow_lt hk (i', true) (i, false)
    have := h.pow_pos k'
    simp only [ends, ite_true, Bool.false_eq_true, ite_false, mul_add, mul_sub] at h3
    linarith

end Selector

/-! ### The three obstructions -/

variable {ι κ : Type} [Fintype κ]

omit [Fintype κ] in
/-- The inputs `f + m` for a scaled vector. -/
theorem toZ_smul_add (f m : κ → ℕ+) (N : ℕ+) :
    toZ (f + fun j => N * m j) = toZ f + (N : ℕ) • toZ m := funext fun j => by
  simp [toZ_apply]

theorem nonempty_of_strong {A : Matrix ι κ ℚ}
    (h : ∀ C : Set ℕ+, IsStronglyCentral C → IsStronglyCentral (solPNat A C)) :
    ∀ P : Set (κ → ℕ+), (∀ F : Finset (κ → ℕ+), ∃ s, ∀ f ∈ F, f + s ∈ P) →
      (P ∩ solPNat A Set.univ).Nonempty := by
  intro P hP
  obtain ⟨L, hL, hLP⟩ := exists_ideal_of_thick hP
  obtain ⟨q, hq, -, h1⟩ := h Set.univ (fun M hM => by
    obtain ⟨e, he, hee⟩ := hM.exists_idempotent Ultrafilter.continuous_add_left
    exact ⟨e, he, hee, univ_mem⟩) L hL
  exact q.nonempty_of_mem (inter_mem (hLP q hq) h1)

/-- Preservation of strong centrality forces nonnegative entries. -/
theorem nonneg_of_strong {A : Matrix ι κ ℚ}
    (h : ∀ C : Set ℕ+, IsStronglyCentral C → IsStronglyCentral (solPNat A C)) (i : ι) (j : κ) :
    0 ≤ A i j := by
  classical
  by_contra! hneg
  obtain ⟨x, hx, hx'⟩ := nonempty_of_strong h {x | im A (toZ x) i < 0} fun F => by
    -- one large coordinate
    let v : ℕ → κ → ℕ+ := fun k j' => if j' = j then k.succPNat else 1
    have hv : ∀ k, im A (toZ (v k)) i = im A (toZ (1 : κ → ℕ+)) i + k * A i j := fun k => by
      have h1 : toZ (v k) = toZ (1 : κ → ℕ+) + k • Pi.single j (1 : ℤ) := funext fun j' => by
        by_cases hj : j' = j
        · subst hj; simp [toZ_apply, v, add_comm]
        · simp [toZ_apply, v, hj]
      rw [h1, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
        im_apply A (Pi.single _ _)]
      congr 2
      simp [mulVec, dotProduct, Pi.single_apply]
    have h2 : ∀ᶠ k : ℕ in atTop, ∀ f ∈ F, im A (toZ (f + v k)) i < 0 := by
      refine (eventually_all_finset F).2 fun f _ => ?_
      obtain ⟨K, hK⟩ := exists_nat_gt
        ((im A (toZ f) i + im A (toZ (1 : κ → ℕ+)) i) / -A i j)
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [div_lt_iff₀ (neg_pos.2 hneg)] at hK
      have h3 : (K : ℚ) * -A i j ≤ k * -A i j :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (neg_pos.2 hneg).le
      rw [toZ_add, map_add, Pi.add_apply, hv]
      linarith
    obtain ⟨k, hk⟩ := h2.exists
    exact ⟨v k, hk⟩
  obtain ⟨c, -, hc⟩ := mem_solPNat_iff.1 hx' i
  have h1 : im A (toZ x) i < 0 := hx
  rw [hc] at h1
  exact absurd h1 (not_lt.2 (Nat.cast_nonneg _))

/-- Preservation of strong centrality excludes zero rows. -/
theorem row_ne_zero_of_strong {A : Matrix ι κ ℚ}
    (h : ∀ C : Set ℕ+, IsStronglyCentral C → IsStronglyCentral (solPNat A C)) (i : ι) :
    A i ≠ 0 := by
  intro h0
  obtain ⟨x, -, hx⟩ := nonempty_of_strong h Set.univ fun F => ⟨1, fun _ _ => trivial⟩
  obtain ⟨c, -, hc⟩ := mem_solPNat_iff.1 hx i
  rw [im_apply, mulVec, h0, zero_dotProduct] at hc
  exact c.ne_zero (by exact_mod_cast hc.symm)

/-- Distinct rows take distinct values at some vector of positive integers. -/
theorem exists_separating [Finite ι] {A : Matrix ι κ ℚ} (hA : Function.Injective A) :
    ∃ m : κ → ℕ+, Function.Injective fun i => im A (toZ m) i := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin κ
  let F : ι → Polynomial ℚ := fun i => ∑ j, Polynomial.monomial (e j : ℕ) (A i j)
  have hF : Function.Injective F := fun i i' h => hA (funext fun j => by
    have h1 : ∀ i, (F i).coeff (e j) = A i j := fun i => by
      simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [sum_eq_single j]
      · simp
      · intro j' _ hj'
        exact ite_eq_right fun h2 => hj' (e.injective (Fin.ext h2))
      · simp
    rw [← h1 i, ← h1 i', h])
  let Q : Polynomial ℚ := Polynomial.X * ∏ p ∈ univ.offDiag, (F p.1 - F p.2)
  have hQ : Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (prod_ne_zero_iff.2 fun p hp =>
    sub_ne_zero.2 (hF.ne (mem_offDiag.1 hp).2.2))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Q.eval (N : ℚ) ≠ 0 := by
    by_contra! hcon
    refine hQ (Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_))
    rintro _ ⟨N, rfl⟩
    exact hcon N
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hN
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => hN (by simp [h])
  refine ⟨fun j => ⟨N ^ (e j : ℕ), pow_pos hN0 _⟩, fun i i' h => ?_⟩
  by_contra hne
  have h1 : ∀ i, (F i).eval (N : ℚ) =
      im A (toZ fun j => (⟨N ^ (e j : ℕ), pow_pos hN0 _⟩ : ℕ+)) i := fun i => by
    simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_monomial, im_apply, mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    change _ = A i j * (((N ^ (e j : ℕ) : ℕ) : ℤ) : ℚ)
    push_cast
    rfl
  refine prod_ne_zero_iff.1 (right_ne_zero_of_mul hN) (i, i')
    (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hne⟩) ?_
  rw [Polynomial.eval_sub, h1, h1]
  exact sub_eq_zero.2 h

/-- **Distinct dependent rows.** If distinct nonzero rows with nonnegative entries satisfy a relation
with integer coefficients that are not all zero, then the preimage of some strongly central set is
not strongly central. -/
theorem exists_failure [Fintype ι] {A : Matrix ι κ ℚ} (hinj : Function.Injective A)
    (h0 : ∀ i j, 0 ≤ A i j) (hne : ∀ i, A i ≠ 0) {b : ι → ℤ} (hb : b ≠ 0)
    (hrel : ∀ j, ∑ i, (b i : ℚ) * A i j = 0) :
    ∃ C : Set ℕ+, IsStronglyCentral C ∧ ¬ IsStronglyCentral (solPNat A C) := by
  obtain ⟨m, hm⟩ := exists_separating hinj
  let lin : ι → (κ → ℕ+) → ℝ := fun i x => ((im A (toZ x) i : ℚ) : ℝ)
  have hadd : ∀ i x y, lin i (x + y) = lin i x + lin i y := fun i x y => by
    simp only [lin, toZ_add, map_add, Pi.add_apply, Rat.cast_add]
  let t : ι → ℝ := fun i => lin i m
  have ht : ∀ i, 0 < t i := fun i => by
    refine Rat.cast_pos.2 ?_
    rw [im_apply, mulVec, dotProduct]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hne i)
    have hmj : ∀ j, (0 : ℚ) < (toZ m j : ℤ) := fun j => by
      rw [toZ_apply]; exact_mod_cast (m j).pos
    exact sum_pos' (fun j _ => mul_nonneg (h0 i j) (hmj j).le)
      ⟨j, mem_univ _, mul_pos (lt_of_le_of_ne (h0 i j) (Ne.symm hj)) (hmj j)⟩
  have hti : Function.Injective t := fun i i' h => hm (Rat.cast_injective h)
  obtain ⟨ε, R, η, B, hS⟩ := exists_scale ht hti
  let H := selector t ε R {i | 0 < b i}
  have hθ := irrational_sqrt_two
  set θ : ℝ := √2
  refine ⟨signed θ H, isStronglyCentral_signed hθ (hS.sparse _), fun hcon => ?_⟩
  -- the inputs with outputs in the intervals of one scale
  let P : Set (κ → ℕ+) := {x | ∃ k : ℕ, 1 ≤ k ∧ ∀ i, |lin i x - R ^ k * t i| < R ^ k * ε}
  obtain ⟨L, hL, hLP⟩ := exists_ideal_of_thick (P := P) fun F => by
    have hR2 : 2 ≤ R := by
      obtain ⟨i, -⟩ := Function.ne_iff.1 hb
      have h1 := hS.scale (i, true) (i, true)
      by_contra hlt
      have h2 : R = 1 := by have := hS.one_le; omega
      rw [h2] at h1
      norm_num at h1
    have h1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ ∀ f ∈ F, ∀ i, |lin i f| < R ^ k * ε := by
      refine (eventually_ge_atTop 1).and ((eventually_all_finset F).2 fun f _ =>
        eventually_all.2 fun i => ?_)
      have := (tendsto_pow_atTop_atTop_of_one_lt (r := (R : ℝ))
        (by exact_mod_cast hR2)).atTop_mul_const hS.eps
      exact this.eventually_gt_atTop _
    obtain ⟨k, hk, h2⟩ := h1.exists
    obtain ⟨T, hT⟩ : ∃ T : ℕ+, (T : ℕ) = R ^ k := ⟨⟨R ^ k, Nat.pow_pos hS.one_le⟩, rfl⟩
    refine ⟨fun j => T * m j, fun f hf => ⟨k, hk, fun i => ?_⟩⟩
    have h3 : lin i (f + fun j => T * m j) = lin i f + R ^ k * t i := by
      simp only [lin, t]
      rw [toZ_smul_add, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, hT]
      push_cast
      rfl
    rw [h3, add_sub_cancel_right]
    exact h2 f hf i
  obtain ⟨q, hqL, hq, hqC⟩ := hcon L hL
  have hsum0 : 0 ≤ ∑ i, |(b i : ℝ)| := sum_nonneg fun i _ => abs_nonneg _
  set δ : ℝ := 1 / (1 + ∑ i, |(b i : ℝ)|) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hb
  have hδ1 : δ ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ |(b i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    have := single_le_sum (f := fun i => |(b i : ℝ)|) (fun i _ => abs_nonneg _) (mem_univ i₀)
    linarith
  have hnull : (⋂ i, {x | ∃ k : ℤ, |θ * lin i x - k| < δ}) ∈ q := iInter_mem.2 fun i =>
    null_of_idempotent hq (φ := fun x => θ * lin i x)
      (fun x y => by rw [hadd]; ring) δ hδ0
  obtain ⟨x, ⟨⟨k, hk, hxP⟩, hxC⟩, hxn⟩ :=
    q.nonempty_of_mem (inter_mem (inter_mem (hLP q hqL) hqC) hnull)
  choose y hy using fun i => Set.mem_iInter.1 hxn i
  choose c hc hcx using mem_solPNat_iff.1 hxC
  have hlin : ∀ i, lin i x = (c i : ℕ) := fun i => by simp only [lin, hcx i, Rat.cast_natCast]
  -- the sign of the return is the sign of the coefficient
  have key : ∀ (i : ι) (s : ℤ), (s = 1 ∨ s = -1) → c i ∈ sideSet θ s →
      0 < s * (θ * lin i x - y i) := by
    rintro i s hs ⟨n, h1, h2⟩
    have h3 := hy i
    rw [hlin] at h3 ⊢
    have h4 : |((n - y i : ℤ) : ℝ)| < 1 := by
      have h5 : |(s : ℝ) * (θ * (c i : ℕ) - n)| = |θ * (c i : ℕ) - n| := by
        rw [abs_mul]; rcases hs with rfl | rfl <;> simp
      rw [abs_of_pos h1] at h5
      rw [h5] at h2
      rw [abs_lt] at h2 h3 ⊢
      push_cast
      constructor <;> linarith
    have h5 : n = y i := by
      have : |n - y i| < 1 := by exact_mod_cast h4
      rw [Int.abs_lt_one_iff] at this
      omega
    rwa [← h5]
  have hpos : ∀ i, b i ≠ 0 → 0 < (b i : ℝ) * (θ * lin i x - y i) := by
    intro i hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · have hH : c i ∉ H := by
        rintro ⟨k', -, i', hi', h1⟩
        have h2 := hxP i
        rw [hlin] at h2
        have h3 := hS.unique h2 h1
        subst h3
        exact absurd hi' (not_lt.2 hi.le)
      have h1 : c i ∈ sideSet θ (-1) := by
        rcases hc i with h1 | h1
        exacts [absurd h1.1 hH, h1.2]
      have h2 := key i (-1) (Or.inr rfl) h1
      push_cast at h2
      have h3 : (b i : ℝ) < 0 := Int.cast_lt_zero.2 hi
      nlinarith
    · have hH : c i ∈ H := ⟨k, hk, i, hi, by rw [← hlin]; exact hxP i⟩
      have h1 : c i ∈ sideSet θ 1 := by
        rcases hc i with h1 | h1
        exacts [h1.2, absurd hH h1.1]
      have h2 := key i 1 (Or.inl rfl) h1
      push_cast at h2
      exact mul_pos (Int.cast_pos.2 hi) (by linarith)
  have hlo : 0 < ∑ i, (b i : ℝ) * (θ * lin i x - y i) := by
    refine sum_pos' (fun i _ => ?_) ⟨i₀, mem_univ _, hpos i₀ hi₀⟩
    by_cases hi : b i = 0
    · rw [hi]; simp
    · exact (hpos i hi).le
  have hhi : ∑ i, (b i : ℝ) * (θ * lin i x - y i) < 1 := by
    calc ∑ i, (b i : ℝ) * (θ * lin i x - y i) ≤ ∑ i, |(b i : ℝ)| * δ := by
          refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hy i).le (abs_nonneg _)
      _ = (∑ i, |(b i : ℝ)|) / (1 + ∑ i, |(b i : ℝ)|) := by rw [← sum_mul, hδ, mul_one_div]
      _ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hzero : ∑ i, (b i : ℝ) * lin i x = 0 := by
    have h1 : ∑ i, (b i : ℚ) * im A (toZ x) i = 0 := by
      simp only [im_apply, mulVec, dotProduct, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      simp only [← mul_assoc]
      rw [← sum_mul, hrel, zero_mul]
    have h2 := congrArg (Rat.cast : ℚ → ℝ) h1
    push_cast at h2
    exact h2
  have hint : ∑ i, (b i : ℝ) * (θ * lin i x - y i) = ((-∑ i, b i * y i : ℤ) : ℝ) := by
    have h1 : ∀ i, (b i : ℝ) * (θ * lin i x - y i) = θ * (b i * lin i x) - b i * y i :=
      fun i => by ring
    simp only [h1]
    rw [sum_sub_distrib, ← mul_sum, hzero]
    push_cast
    ring
  rw [hint] at hlo hhi
  have h1 : 0 < -∑ i, b i * y i := by exact_mod_cast hlo
  have h2 : -∑ i, b i * y i < 1 := by exact_mod_cast hhi
  omega

end HindmanStraussLargeness
