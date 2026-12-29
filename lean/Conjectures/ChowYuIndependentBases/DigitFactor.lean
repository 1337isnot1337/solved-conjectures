import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chow–Yu in independent bases: the digit factor (`FOURIER.md` §1)

A digit law in dimension `d` is a finite set `D ⊆ ℤ^d` of digits with positive weights of total
mass one whose (real) affine span is all of `ℝ^d`.  Its digit factor is
`g(y) = |∑_{a ∈ D} w_a e(a · y)|`.  This file proves the facts of `FOURIER.md` §1 about `g`:

* `DigitLaw.exists_det_lattice`: there is an integer `m ≥ 1` (the absolute determinant of `d`
  linearly independent digit differences) such that every `y` with `(a - b) · y ∈ ℤ` for all
  digits `a, b` satisfies `m y ∈ ℤ^d` (the adjugate formula);
* `DigitLaw.factor_le_one` and `DigitLaw.factor_eq_one`: `g(y) ≤ 1`, and `g(y) = 1` forces
  all phases to agree, hence `m y ∈ ℤ^d`;
* `DigitLaw.factor_gap`: by compactness on the torus, for every `δ > 0` there is `λ > 0` with
  `g(y) ≤ e^{-λ}` whenever some coordinate of `m y` has distance at least `δ` from `ℤ`
  (in `FOURIER.md`, `δ = q^{-2}`);
* `dist_int_of_mark`: if the first two base-`q` digits after the point of `N / q^J` are
  neither `00` nor `(q-1)(q-1)`, then `N / q^J` has distance at least `q^{-2}` from every
  integer (the step "Its distance to an integer is at least `q^{-2}`" in the proof of (1)).
-/

namespace ChowYuIndependentBases

open Complex Real Matrix

/-- `e(t) = exp(2π i t)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * π * I * t)

/-- The dot product of an integer vector with a real vector. -/
def dotR {d : ℕ} (a : Fin d → ℤ) (y : Fin d → ℝ) : ℝ := ∑ i, (a i : ℝ) * y i

/-- The real point of an integer vector. -/
def castVec {d : ℕ} (a : Fin d → ℤ) : Fin d → ℝ := fun i => (a i : ℝ)

/-- A digit law: finitely many integer digits with positive weights of total mass one whose
affine span is `ℝ^d`.  (In `FOURIER.md` the digits also lie in `{0, …, q-1}^d`; the results
here do not need that, so they hold in this greater generality.) -/
structure DigitLaw (d : ℕ) where
  /-- The digit set. -/
  D : Finset (Fin d → ℤ)
  /-- The weights. -/
  w : (Fin d → ℤ) → ℝ
  w_pos : ∀ a ∈ D, 0 < w a
  w_sum : ∑ a ∈ D, w a = 1
  spans : affineSpan ℝ (castVec '' (D : Set (Fin d → ℤ))) = ⊤

namespace DigitLaw

variable {d : ℕ} (L : DigitLaw d)

/-- The digit factor `g(y) = |∑_a w_a e(a · y)|`. -/
noncomputable def factor (y : Fin d → ℝ) : ℝ := ‖∑ a ∈ L.D, (L.w a : ℂ) * eC (dotR a y)‖

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_add_int (t : ℝ) (n : ℤ) : eC (t + n) = eC t := by
  unfold eC
  rw [show (2 * π * I * ((t + n : ℝ) : ℂ)) = 2 * π * I * t + n * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eC_sub (s t : ℝ) : eC s = eC t * eC (s - t) := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem factor_le_one (y : Fin d → ℝ) : L.factor y ≤ 1 := by
  unfold factor
  calc ‖∑ a ∈ L.D, (L.w a : ℂ) * eC (dotR a y)‖
      ≤ ∑ a ∈ L.D, ‖(L.w a : ℂ) * eC (dotR a y)‖ := norm_sum_le _ _
    _ = ∑ a ∈ L.D, L.w a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (L.w_pos a ha).le]
    _ = 1 := L.w_sum

/-- Equality in `g(y) ≤ 1` forces all phases `e(a · y)` to agree. -/
theorem phases_eq_of_factor_eq_one {y : Fin d → ℝ} (h : L.factor y = 1) :
    ∀ a ∈ L.D, ∀ b ∈ L.D, eC (dotR a y) = eC (dotR b y) := by
  set s : ℂ := ∑ a ∈ L.D, (L.w a : ℂ) * eC (dotR a y) with hs
  have hs1 : ‖s‖ = 1 := h
  -- each `Re (conj s * z_a) ≤ 1`, and their weighted mean equals `1`
  have hre : ∀ a, (starRingEnd ℂ s * eC (dotR a y)).re ≤ 1 := by
    intro a
    calc (starRingEnd ℂ s * eC (dotR a y)).re ≤ ‖starRingEnd ℂ s * eC (dotR a y)‖ :=
          Complex.re_le_norm _
      _ = 1 := by rw [norm_mul, Complex.norm_conj, hs1, norm_eC, one_mul]
  have hmean : ∑ a ∈ L.D, L.w a * (starRingEnd ℂ s * eC (dotR a y)).re = 1 := by
    have : (starRingEnd ℂ s * s).re = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs1]; simp
    rw [← this, hs, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show starRingEnd ℂ s * ((L.w a : ℂ) * eC (dotR a y)) =
      (L.w a : ℂ) * (starRingEnd ℂ s * eC (dotR a y)) by ring, Complex.re_ofReal_mul]
  have hzero : ∑ a ∈ L.D, L.w a * (1 - (starRingEnd ℂ s * eC (dotR a y)).re) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, L.w_sum, hmean, sub_self]
  have heach : ∀ a ∈ L.D, (starRingEnd ℂ s * eC (dotR a y)).re = 1 := by
    intro a ha
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb =>
      mul_nonneg (L.w_pos b hb).le (sub_nonneg.mpr (hre b)))).mp hzero a ha
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (L.w_pos a ha).ne'
    · linarith
  -- a unit complex number with real part one is one
  have hone : ∀ a ∈ L.D, starRingEnd ℂ s * eC (dotR a y) = 1 := by
    intro a ha
    set z := starRingEnd ℂ s * eC (dotR a y) with hz
    have hn : ‖z‖ = 1 := by rw [hz, norm_mul, Complex.norm_conj, hs1, norm_eC, one_mul]
    have hsq : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn]; norm_num
    have hre1 := heach a ha
    rw [← hz] at hre1
    have him : z.im = 0 := by
      rw [hre1] at hsq
      nlinarith
    apply Complex.ext <;> simp [hre1, him]
  intro a ha b hb
  have h1 := hone a ha
  have h2 := hone b hb
  have hs0 : starRingEnd ℂ s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hs0 (h1.trans h2.symm)

/-- If all phases agree then every digit difference pairs integrally with `y`. -/
lemma dot_sub_int_of_phases {y : Fin d → ℝ} (a b : Fin d → ℤ)
    (h : eC (dotR a y) = eC (dotR b y)) : ∃ n : ℤ, dotR (a - b) y = n := by
  have hab : dotR (a - b) y = dotR a y - dotR b y := by
    unfold dotR
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have h1 : eC (dotR a y - dotR b y) = 1 := by
    have := eC_sub (dotR a y) (dotR b y)
    rw [h] at this
    have hne : eC (dotR b y) ≠ 0 := Complex.exp_ne_zero _
    have := (mul_eq_left₀ hne).mp this.symm
    exact this
  unfold eC at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨n, ?_⟩
  rw [hab]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (((dotR a y - dotR b y : ℝ)) : ℂ) = n := by
    apply mul_left_cancel₀ hpi
    rw [hn]; ring
  exact_mod_cast this

/-- The lattice lemma of `FOURIER.md` §1: there are `d` digit differences forming an integer
matrix `A` with nonzero determinant; then `(det A) y ∈ ℤ^d` whenever `A y ∈ ℤ^d`. -/
theorem exists_det_lattice :
    ∃ m : ℕ, 0 < m ∧ ∀ y : Fin d → ℝ,
      (∀ a ∈ L.D, ∀ b ∈ L.D, ∃ n : ℤ, dotR (a - b) y = n) →
        ∀ i, ∃ z : ℤ, (m : ℝ) * y i = z := by
  classical
  set S : Set (Fin d → ℝ) := castVec '' (L.D : Set (Fin d → ℤ)) with hS
  have hvs : vectorSpan ℝ S = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (Fin d → ℝ) (Fin d → ℝ) L.spans
  rw [vectorSpan_def] at hvs
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ (S -ᵥ S)
  have hbfin : b.Finite := hbli.setFinite
  have : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = d := by
    have h1 := finrank_span_eq_card hbli
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hbspan, hvs, finrank_top,
      Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ((e i : b) : Fin d → ℝ) ∈ S -ᵥ S := fun i => hbS (e i).2
  choose u hu v hv huv using fun i => Set.mem_vsub.mp (hmem i)
  choose a ha hau using fun i => (Set.mem_image _ _ _).mp (hu i)
  choose c hc hcv using fun i => (Set.mem_image _ _ _).mp (hv i)
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => a i j - c i j
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i => ((e i : b) : Fin d → ℝ)
  have hAV : A.map (Int.castRingHom ℝ) = V := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, A, V, eq_intCast, Int.cast_sub]
    rw [← huv i, ← hau i, ← hcv i]
    simp [castVec]
  have hVli : LinearIndependent ℝ V.row := by
    have : V.row = (fun i => ((e i : b) : Fin d → ℝ)) := rfl
    rw [this]
    exact hbli.comp _ e.injective
  have hVdet : V.det ≠ 0 := by
    have := (Matrix.linearIndependent_row_iff_isUnit).mp hVli
    exact ((Matrix.isUnit_iff_isUnit_det V).mp this).ne_zero
  have hAdet : A.det ≠ 0 := by
    intro h0
    apply hVdet
    have := RingHom.map_det (Int.castRingHom ℝ) A
    rw [h0, map_zero] at this
    rw [← hAV]; exact this.symm
  refine ⟨A.det.natAbs, Int.natAbs_pos.mpr hAdet, fun y hy i => ?_⟩
  -- the integer vector `A y`
  have hAy : ∀ k, ∃ n : ℤ, (V *ᵥ y) k = n := by
    intro k
    obtain ⟨n, hn⟩ := hy (a k) (ha k) (c k) (hc k)
    refine ⟨n, ?_⟩
    rw [← hn, ← hAV]
    simp [Matrix.mulVec, dotProduct, dotR, A, Matrix.map_apply]
  choose n hn using hAy
  have hadj : (Matrix.adjugate V * V) = V.det • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.adjugate_mul V
  have hy' : V.det • y = (Matrix.adjugate V) *ᵥ (V *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hadjA : Matrix.adjugate V = (Matrix.adjugate A).map (Int.castRingHom ℝ) := by
    rw [← hAV]; exact (RingHom.map_adjugate (Int.castRingHom ℝ) A).symm
  have hdetA : V.det = (A.det : ℝ) := by
    rw [← hAV]; exact (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have hcoord : V.det * y i = ∑ k, ((Matrix.adjugate A) i k : ℝ) * n k := by
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, hadjA, show V *ᵥ y = fun k => (n k : ℝ) from funext hn]
    simp [Matrix.mulVec, dotProduct]
  rcases Int.natAbs_eq A.det with h | h
  · refine ⟨∑ k, (Matrix.adjugate A) i k * n k, ?_⟩
    rw [show ((A.det.natAbs : ℕ) : ℝ) = (A.det : ℝ) by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact abs_of_nonneg (by
        rw [h]; exact_mod_cast Nat.zero_le _)]
    rw [← hdetA, hcoord]; push_cast; rfl
  · refine ⟨-∑ k, (Matrix.adjugate A) i k * n k, ?_⟩
    have hneg : (A.det : ℝ) < 0 := by
      have : A.det < 0 := by
        rw [h]; exact neg_neg_of_pos (by exact_mod_cast Int.natAbs_pos.mpr hAdet)
      exact_mod_cast this
    rw [show ((A.det.natAbs : ℕ) : ℝ) = -(A.det : ℝ) by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact abs_of_neg hneg]
    rw [← hdetA, neg_mul, hcoord]; push_cast; rfl

/-- `FOURIER.md` §1: with `m` from `exists_det_lattice`, `g(y) = 1` implies `m y ∈ ℤ^d`. -/
theorem factor_eq_one :
    ∃ m : ℕ, 0 < m ∧ ∀ y : Fin d → ℝ, L.factor y = 1 → ∀ i, ∃ z : ℤ, (m : ℝ) * y i = z := by
  obtain ⟨m, hm, hlat⟩ := L.exists_det_lattice
  refine ⟨m, hm, fun y hy => hlat y fun a ha b hb => ?_⟩
  exact dot_sub_int_of_phases a b (L.phases_eq_of_factor_eq_one hy a ha b hb)

lemma continuous_factor : Continuous L.factor := by
  unfold factor eC dotR
  fun_prop

lemma factor_add_int (y : Fin d → ℝ) (k : Fin d → ℤ) :
    L.factor (y + castVec k) = L.factor y := by
  unfold factor
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have : dotR a (y + castVec k) = dotR a y + ((∑ i, a i * k i : ℤ) : ℝ) := by
    unfold dotR castVec
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  rw [this, eC_add_int]

/-- The compactness step of `FOURIER.md` §1: there are `m ≥ 1` and, for every `δ > 0`, a
`λ > 0` with `g(y) ≤ e^{-λ}` whenever some coordinate of `m y` has distance at least `δ`
from the integers.  (`FOURIER.md` uses `δ = q^{-2}`.) -/
theorem factor_gap :
    ∃ m : ℕ, 0 < m ∧ (∀ y : Fin d → ℝ, L.factor y = 1 → ∀ i, ∃ z : ℤ, (m : ℝ) * y i = z) ∧
      ∀ δ : ℝ, 0 < δ → ∃ lam : ℝ, 0 < lam ∧ ∀ y : Fin d → ℝ,
        (∃ i, ∀ z : ℤ, δ ≤ |(m : ℝ) * y i - z|) → L.factor y ≤ Real.exp (-lam) := by
  obtain ⟨m, hm, hone⟩ := L.factor_eq_one
  refine ⟨m, hm, hone, fun δ hδ => ?_⟩
  set K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩
    ⋃ i, ⋂ z : ℤ, {y | δ ≤ |(m : ℝ) * y i - z|} with hK
  have hKc : IsCompact K := by
    apply (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    refine isClosed_iUnion_of_finite fun i => isClosed_iInter fun z => ?_
    exact isClosed_le continuous_const (by fun_prop)
  -- the maximum of `g` on `K` is `< 1`
  have hlt : ∀ y ∈ K, L.factor y < 1 := by
    intro y hy
    rcases lt_or_eq_of_le (L.factor_le_one y) with h | h
    · exact h
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy.2
      obtain ⟨z, hz⟩ := hone y h i
      have := Set.mem_iInter.mp hi z
      simp only [Set.mem_ofPred_eq, hz, sub_self, abs_zero] at this
      linarith
  obtain ⟨M, hM1, hMK⟩ : ∃ M : ℝ, M < 1 ∧ ∀ y ∈ K, L.factor y ≤ M := by
    rcases K.eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, by norm_num, by simp [h0]⟩
    · obtain ⟨y0, hy0, hmax⟩ := hKc.exists_isMaxOn hne L.continuous_factor.continuousOn
      exact ⟨L.factor y0, hlt y0 hy0, fun y hy => hmax hy⟩
  set M' := max M (1 / 2) with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM'1 : M' < 1 := max_lt hM1 (by norm_num)
  refine ⟨-Real.log M', by
    have := Real.log_neg hM'pos hM'1; linarith, fun y ⟨i, hi⟩ => ?_⟩
  rw [neg_neg, Real.exp_log hM'pos]
  -- reduce `y` to the unit cube
  set y' : Fin d → ℝ := fun j => Int.fract (y j) with hy'
  have hyy' : y = y' + castVec (fun j => ⌊y j⌋) := by
    ext j; simp only [hy', castVec, Pi.add_apply]; exact (Int.fract_add_floor (y j)).symm
  have hy'K : y' ∈ K := by
    refine ⟨fun j _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iInter.mpr fun z => ?_⟩
    have := hi (z + m * ⌊y i⌋)
    simp only [Set.mem_ofPred_eq, hy', Int.fract]
    push_cast at this
    convert this using 2
    ring
  rw [hyy', L.factor_add_int]
  exact (hMK y' hy'K).trans (le_max_left _ _)

end DigitLaw

/-- Base-`q` digit of `N` at position `k` counted from zero on the right. -/
def digitAt (q N k : ℕ) : ℕ := N / q ^ k % q

/-- The step in the proof of (1) of `FOURIER.md`: if the first two base-`q` digits after the
point of `N / q^J` (`J ≥ 2`) are neither both `0` nor both `q - 1`, the distance from
`N / q^J` to every integer is at least `q^{-2}`. -/
theorem dist_int_of_mark {q N J : ℕ} (hq : 2 ≤ q) (hJ : 2 ≤ J)
    (h0 : ¬ (digitAt q N (J - 1) = 0 ∧ digitAt q N (J - 2) = 0))
    (h1 : ¬ (digitAt q N (J - 1) = q - 1 ∧ digitAt q N (J - 2) = q - 1)) (z : ℤ) :
    (1 : ℝ) / (q : ℝ) ^ 2 ≤ |(N : ℝ) / (q : ℝ) ^ J - z| := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hJ
  simp only [show 2 + J - 1 = J + 1 by omega, show 2 + J - 2 = J by omega] at h0 h1
  have hq0 : 0 < q := by omega
  set Q := q ^ J with hQ
  have hQ0 : 0 < Q := pow_pos hq0 J
  set a := digitAt q N (J + 1) with ha
  set b := digitAt q N J with hb
  have hal : a < q := Nat.mod_lt _ hq0
  have hbl : b < q := Nat.mod_lt _ hq0
  -- the two digits form `t = (N / Q) % q^2 = a q + b`
  set t := N / Q % (q * q) with ht
  have htd : t = a * q + b := by
    have e1 : t % q = b := by rw [ht, Nat.mod_mul_right_mod, hb]; rfl
    have e2 : t / q = a := by
      rw [ht, Nat.mod_mul_right_div_self, ha]
      unfold digitAt
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.mod_add_div t q
    rw [e1, e2] at this
    linarith [Nat.mul_comm q a]
  -- integer bounds `1 ≤ t ≤ q^2 - 2`
  have ht1 : (1 : ℤ) ≤ t := by
    rw [htd]; push_cast
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := fun hb0 => h0 ⟨ha0, hb0⟩
      have : (1 : ℤ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb0
      have : (0 : ℤ) ≤ (a : ℤ) * q := by positivity
      linarith
    · have : (1 : ℤ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0
      have : (2 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
  have ht2 : (t : ℤ) + 2 ≤ q * q := by
    rw [htd]; push_cast
    have hqz : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have hal' : (a : ℤ) ≤ q - 1 := by have : (a : ℤ) < q := by exact_mod_cast hal
                                      linarith
    have hbl' : (b : ℤ) ≤ q - 1 := by have : (b : ℤ) < q := by exact_mod_cast hbl
                                      linarith
    by_cases haq : a = q - 1
    · have hbq : b ≠ q - 1 := fun hbq => h1 ⟨haq, hbq⟩
      have : (b : ℤ) ≤ q - 2 := by
        have : (b : ℤ) ≠ q - 1 := by
          intro h; apply hbq; omega
        omega
      have : (a : ℤ) = q - 1 := by omega
      nlinarith
    · have : (a : ℤ) ≤ q - 2 := by
        have : (a : ℤ) ≠ q - 1 := by
          intro h; apply haq; omega
        omega
      nlinarith
  -- the fractional part of `N / q^{J+2}` is `F / q^{J+2}` with `F = N % q^{J+2}`
  set F := N % (Q * (q * q)) with hF
  have hFt : F / Q = t := by rw [hF, ht, Nat.mod_mul_right_div_self]
  have hF1 : t * Q ≤ F := by rw [← hFt]; exact Nat.div_mul_le_self F Q
  have hF2 : F < t * Q + Q := by rw [← hFt]; exact Nat.lt_div_mul_add hQ0
  have hN : N = F + Q * (q * q) * (N / (Q * (q * q))) := (Nat.mod_add_div N _).symm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hden : (0 : ℝ) < Q * (q * q) := by positivity
  have hpow : (q : ℝ) ^ (2 + J) = (Q : ℝ) * (q * q) := by rw [hQ]; push_cast; ring
  set K : ℕ := N / (Q * (q * q)) with hK
  have hval : (N : ℝ) / (q : ℝ) ^ (2 + J) - z =
      (F : ℝ) / (Q * (q * q)) - (((z - (K : ℤ)) : ℤ) : ℝ) := by
    rw [hpow]
    have : (N : ℝ) = F + Q * (q * q) * K := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hN
      push_cast at this ⊢
      exact this
    rw [this]
    push_cast
    field_simp
    ring
  rw [hval]
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht2R : (t : ℝ) + 2 ≤ q * q := by exact_mod_cast ht2
  have hF1R : (t : ℝ) * Q ≤ F := by exact_mod_cast hF1
  have hF2R : (F : ℝ) < t * Q + Q := by exact_mod_cast hF2
  have hlow : 1 / (q : ℝ) ^ 2 ≤ (F : ℝ) / (Q * (q * q)) := by
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith
  have hhigh : (F : ℝ) / (Q * (q * q)) ≤ 1 - 1 / (q : ℝ) ^ 2 := by
    rw [div_le_iff₀ hden]
    have : (1 - 1 / (q : ℝ) ^ 2) * (Q * (q * q)) = Q * (q * q) - Q := by
      field_simp
    rw [this]
    nlinarith
  have hpos : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
  set w : ℤ := z - (K : ℤ)
  rcases le_or_gt w 0 with hw | hw
  · have : (w : ℝ) ≤ 0 := by exact_mod_cast hw
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    rw [abs_of_neg (by linarith)]
    linarith

end ChowYuIndependentBases
