import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A rank-one correction

Lemma 3 of the written proof: a symmetric rational matrix that can be made integral at every prime
by an orthogonal change of basis over the `p`-adic numbers can be made integral by one rational
orthogonal change of basis and the subtraction of one symmetric matrix of rank at most one.
The main theorems of this development use a different argument and do not depend on this file.
-/

namespace BukhGraphMultiplicity

open Matrix Finset

/-! ### Weak approximation -/

/-- A `p`-adic number is approximated by fractions with a power of `p` as denominator. -/
theorem exists_near (p : ℕ) [Fact p.Prime] (s : ℚ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℤ) (j : ℕ), ‖(m : ℚ_[p]) / p ^ j - s‖ < ε := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ‖(p : ℚ_[p]) ^ j * s‖ ≤ 1 := by
    have h1 : Filter.Tendsto (fun j : ℕ => ‖(p : ℚ_[p]) ^ j * s‖) Filter.atTop (nhds 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
        Padic.norm_p_lt_one).mul_const ‖s‖
      simpa [norm_mul, norm_pow] using h2
    exact (h1.eventually (ge_mem_nhds zero_lt_one)).exists
  have hpj : 0 < ‖(p : ℚ_[p]) ^ j‖ := norm_pos_iff.2 (pow_ne_zero _ hp)
  obtain ⟨m, hm⟩ := (PadicInt.denseRange_intCast (p := p)).exists_dist_lt
    (⟨_, hj⟩ : ℤ_[p]) (mul_pos hε hpj)
  refine ⟨m, j, ?_⟩
  have hm : ‖(p : ℚ_[p]) ^ j * s - m‖ < ε * ‖(p : ℚ_[p]) ^ j‖ := hm
  rw [norm_sub_rev] at hm
  have h3 : (m : ℚ_[p]) / p ^ j - s = (m - p ^ j * s) / p ^ j := by
    field_simp
  rw [h3, norm_div, div_lt_iff₀ hpj]
  exact hm

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- Simultaneous approximation at the primes of `T` by a rational number integral at all other
primes. -/
theorem exists_approx (T : Finset Nat.Primes) (r : ∀ p : Nat.Primes, ℚ_[p]) (ε : Nat.Primes → ℝ)
    (hε : ∀ p, 0 < ε p) :
    ∃ x : ℚ, (∀ p ∈ T, ‖(x : ℚ_[p]) - r p‖ < ε p) ∧ ∀ p ∉ T, ‖(x : ℚ_[p])‖ ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert q T hq ih =>
    obtain ⟨x, hx, hx'⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ p ∈ T, (1 / 2 : ℝ) ^ k < ε p := by
      have h1 : ∀ᶠ k : ℕ in Filter.atTop, ∀ p ∈ T, (1 / 2 : ℝ) ^ k < ε p :=
        (Filter.eventually_all_finset T).2 fun p _ =>
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
            (gt_mem_nhds (hε p))
      exact h1.exists
    set D : ℤ := (∏ p ∈ T, (p : ℤ)) ^ k with hD
    have hD0 : D ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun p _ => by
      exact_mod_cast p.2.ne_zero)
    have hDT : ∀ p ∈ T, ‖(D : ℚ_[p])‖ < ε p := fun p hp => by
      refine lt_of_le_of_lt ?_ (hk p hp)
      rw [hD, Int.cast_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun p : Nat.Primes => (p : ℤ)) hp
      rw [hc, Int.cast_mul, norm_mul, Int.cast_natCast, Padic.norm_p]
      have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      calc ((p : ℕ) : ℝ)⁻¹ * ‖(c : ℚ_[p])‖ ≤ (2 : ℝ)⁻¹ * 1 :=
            mul_le_mul (inv_anti₀ (by norm_num) h2) (Padic.norm_int_le_one c) (norm_nonneg _)
              (by norm_num)
        _ = 1 / 2 := by norm_num
    have hDq : (D : ℚ_[q]) ≠ 0 := by exact_mod_cast hD0
    obtain ⟨m, j, hm⟩ := exists_near q ((r q - x) / D) (ε := ε q / ‖(D : ℚ_[q])‖)
      (div_pos (hε q) (norm_pos_iff.2 hDq))
    have hy : ∀ p : Nat.Primes, p ≠ q → ‖((m / (q : ℕ) ^ j : ℚ) : ℚ_[p])‖ ≤ 1 := fun p hpq => by
      have h1 : ‖((q : ℕ) : ℚ_[p])‖ = 1 := by
        rw [Padic.norm_natCast_eq_one_iff]
        exact (Nat.coprime_primes p.2 q.2).2 fun h => hpq (Subtype.ext h)
      push_cast
      rw [norm_div, norm_pow, h1, one_pow, div_one]
      exact Padic.norm_int_le_one m
    refine ⟨x + D * (m / (q : ℕ) ^ j), fun p hp => ?_, fun p hp => ?_⟩
    · rcases eq_or_ne p q with rfl | hpq
      · rw [lt_div_iff₀ (norm_pos_iff.2 hDq), ← norm_mul] at hm
        convert hm using 2
        push_cast
        field_simp
        ring
      · have hpT : p ∈ T := (Finset.mem_insert.1 hp).resolve_left hpq
        have h1 : ((x + D * (m / (q : ℕ) ^ j) : ℚ) : ℚ_[p]) - r p =
            ((x : ℚ_[p]) - r p) + (D : ℚ_[p]) * ((m / (q : ℕ) ^ j : ℚ) : ℚ_[p]) := by
          push_cast; ring
        rw [h1]
        refine (Padic.nonarchimedean _ _).trans_lt (max_lt (hx p hpT) ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hy p hpq)).trans_lt (hDT p hpT)
    · rw [Finset.mem_insert, not_or] at hp
      push_cast
      refine (Padic.nonarchimedean _ _).trans (max_le (hx' p hp.2) ?_)
      rw [norm_mul]
      have := hy p hp.1
      push_cast at this
      exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one D)).trans this

/-! ### Rational numbers integral at a prime -/

/-- The rational numbers integral at `p`. -/
noncomputable def Loc (p : Nat.Primes) : Subring ℚ := (PadicInt.subring p).comap (Rat.castHom ℚ_[p])

theorem mem_loc {p : Nat.Primes} {x : ℚ} : x ∈ Loc p ↔ ‖(x : ℚ_[p])‖ ≤ 1 := Iff.rfl

theorem two_mem (p : Nat.Primes) : (2 : ℚ) ∈ Loc p := by
  exact_mod_cast natCast_mem (Loc p) 2

theorem small_add {p : Nat.Primes} {x y : ℚ} (hx : ‖(x : ℚ_[p])‖ < 1) (hy : ‖(y : ℚ_[p])‖ < 1) :
    ‖((x + y : ℚ) : ℚ_[p])‖ < 1 := by
  push_cast; exact (Padic.nonarchimedean _ _).trans_lt (max_lt hx hy)

theorem small_mul {p : Nat.Primes} {x y : ℚ} (hx : x ∈ Loc p) (hy : ‖(y : ℚ_[p])‖ < 1) :
    ‖((x * y : ℚ) : ℚ_[p])‖ < 1 := by
  push_cast; rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hy

theorem unit_of_near {p : Nat.Primes} {x y : ℚ} (hx : ‖(x : ℚ_[p])‖ = 1)
    (hy : ‖((y - x : ℚ) : ℚ_[p])‖ < 1) : ‖(y : ℚ_[p])‖ = 1 := by
  have h1 : (y : ℚ_[p]) = ((y - x : ℚ) : ℚ_[p]) + x := by push_cast; ring
  rw [h1, Padic.add_eq_max_of_ne (by rw [hx]; exact hy.ne), hx, max_eq_right hy.le]

theorem inv_mem_loc {p : Nat.Primes} {x : ℚ} (hx : ‖(x : ℚ_[p])‖ = 1) : x⁻¹ ∈ Loc p := by
  rw [mem_loc]; push_cast; rw [norm_inv, hx, inv_one]

/-- A nonzero rational number is a unit at all but finitely many primes. -/
theorem exists_bad {x : ℚ} (hx : x ≠ 0) :
    ∃ F : Finset Nat.Primes, ∀ p ∉ F, ‖(x : ℚ_[p])‖ = 1 := by
  have hd : x.num.natAbs * x.den ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)) x.den_ne_zero
  have hfin : {p : Nat.Primes | (p : ℕ) ∣ x.num.natAbs * x.den}.Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (s := {k : ℕ | k ∣ x.num.natAbs * x.den})
      ((Finset.finite_toSet (Nat.divisors _)).subset fun k hk =>
        Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨hk, hd⟩))
  refine ⟨hfin.toFinset, fun p hp => ?_⟩
  have hp : ¬ (p : ℕ) ∣ x.num.natAbs * x.den := by simpa using hp
  rw [p.2.dvd_mul, not_or] at hp
  have h1 : ‖((x.num.natAbs : ℕ) : ℚ_[p])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff).2 ((Nat.Prime.coprime_iff_not_dvd p.2).2 hp.1)
  have h2 : ‖((x.den : ℕ) : ℚ_[p])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff).2 ((Nat.Prime.coprime_iff_not_dvd p.2).2 hp.2)
  have h3 : ‖((x.num : ℤ) : ℚ_[p])‖ = 1 := by
    rcases Int.natAbs_eq x.num with h | h
    · rw [h, Int.cast_natCast]; exact h1
    · rw [h, Int.cast_neg, norm_neg, Int.cast_natCast]; exact h1
  rw [← Rat.num_div_den x]
  push_cast
  rw [norm_div, h2, div_one]
  exact h3

/-! ### Reflections -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reflection in the vector `v` (the identity if `v` is isotropic). -/
def refl {K : Type*} [Field K] (v : n → K) : Matrix n n K :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

/-- Conjugation by a reflection. -/
def reflConj {K : Type*} [Field K] (v : n → K) (X : Matrix n n K) : Matrix n n K :=
  refl v * X * refl v

section Field

variable {K : Type*} [Field K]

theorem refl_transpose (v : n → K) : (refl v)ᵀ = refl v := by
  rw [refl, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem refl_mul_self (v : n → K) : refl v * refl v = 1 := by
  have h : vecMulVec v v * vecMulVec v v = (v ⬝ᵥ v) • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rcases eq_or_ne (v ⬝ᵥ v) 0 with h0 | h0
  · simp [refl, h0]
  · rw [refl, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm, h, smul_smul]
    have h2 : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
      field_simp; ring
    rw [h2, add_smul]; abel

theorem refl_mulVec (v x : n → K) : refl v *ᵥ x = x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v := by
  rw [refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul]
  ring

theorem reflConj_reflConj (v : n → K) (X : Matrix n n K) : reflConj v (reflConj v X) = X := by
  have : reflConj v (reflConj v X) = (refl v * refl v) * X * (refl v * refl v) := by
    simp only [reflConj, Matrix.mul_assoc]
  rw [this, refl_mul_self, one_mul, mul_one]

theorem reflConj_scalar (v : n → K) (c : K) : reflConj v (c • (1 : Matrix n n K)) = c • 1 := by
  rw [reflConj, mul_smul_comm, mul_one, smul_mul_assoc, refl_mul_self]

theorem reflConj_isSymm (v : n → K) {X : Matrix n n K} (hX : X.IsSymm) : (reflConj v X).IsSymm := by
  rw [Matrix.IsSymm, reflConj, transpose_mul, transpose_mul, refl_transpose, hX.eq, Matrix.mul_assoc]

theorem reflConj_apply {v : n → K} {X : Matrix n n K} (hX : X.IsSymm) (i j : n) :
    reflConj v X i j = X i j - 2 / (v ⬝ᵥ v) * (v i * (X *ᵥ v) j + (X *ᵥ v) i * v j) +
      (2 / (v ⬝ᵥ v)) ^ 2 * (v ⬝ᵥ X *ᵥ v) * (v i * v j) := by
  have h1 : vecMulVec v v * X = vecMulVec v (X *ᵥ v) := by
    rw [vecMulVec_mul, ← mulVec_transpose, hX.eq]
  have h2 : X * vecMulVec v v = vecMulVec (X *ᵥ v) v := by rw [mul_vecMulVec]
  have h3 : vecMulVec v (X *ᵥ v) * vecMulVec v v = (v ⬝ᵥ X *ᵥ v) • vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm]
  rw [reflConj, refl, sub_mul, one_mul, smul_mul_assoc, h1, mul_sub, mul_one, sub_mul,
    mul_smul_comm, h2, smul_mul_smul_comm, h3]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

/-- After a reflection the denominators sit in a matrix of rank one. -/
theorem reflConj_sub {v : n → K} {X : Matrix n n K} (hX : X.IsSymm) (hb : v ⬝ᵥ X *ᵥ v ≠ 0) :
    reflConj v X - (v ⬝ᵥ X *ᵥ v) • vecMulVec
        ((2 / (v ⬝ᵥ v)) • v - (v ⬝ᵥ X *ᵥ v)⁻¹ • (X *ᵥ v))
        ((2 / (v ⬝ᵥ v)) • v - (v ⬝ᵥ X *ᵥ v)⁻¹ • (X *ᵥ v)) =
      X - (v ⬝ᵥ X *ᵥ v)⁻¹ • vecMulVec (X *ᵥ v) (X *ᵥ v) := by
  ext i j
  rw [Matrix.sub_apply, reflConj_apply hX]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.sub_apply,
    Pi.smul_apply]
  generalize v ⬝ᵥ X *ᵥ v = b at *
  field_simp
  ring

theorem reflConj_sub_smul (v z : n → K) (X : Matrix n n K) (c : K) :
    reflConj v (X - c • vecMulVec z z) = reflConj v X - c • vecMulVec (refl v *ᵥ z) (refl v *ᵥ z) := by
  rw [reflConj, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, refl_transpose, reflConj]

theorem reflConj_map {L : Type*} [Field L] (f : K →+* L) (v : n → K) (X : Matrix n n K) :
    (reflConj v X).map f = reflConj (f ∘ v) (X.map f) := by
  have h : (refl v).map f = refl (f ∘ v) := by
    ext i j
    have h2 : f 2 = 2 := map_ofNat f 2
    simp [refl, vecMulVec_apply, Matrix.one_apply, apply_ite f, RingHom.map_dotProduct, h2]
  rw [reflConj, Matrix.map_mul, Matrix.map_mul, h, reflConj]

end Field

/-! ### Products of reflections over the `p`-adic numbers -/

/-- The matrices that become integral after conjugation by `k` reflections in turn. -/
def Good (p : ℕ) [Fact p.Prime] : ℕ → Set (Matrix n n ℚ_[p])
  | 0 => {X | ∀ i j, ‖X i j‖ ≤ 1}
  | k + 1 => {X | ∃ v : n → ℚ_[p], v ⬝ᵥ v ≠ 0 ∧ reflConj v X ∈ Good p k}

omit [DecidableEq n] in
theorem isOpen_integral (p : ℕ) [Fact p.Prime] :
    IsOpen {X : Matrix n n ℚ_[p] | ∀ i j, ‖X i j‖ ≤ 1} := by
  have h : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    have := IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
    convert this using 1
    ext x; simp
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    h.preimage (continuous_id.matrix_elem i j)

theorem isOpen_good (p : ℕ) [Fact p.Prime] (k : ℕ) : IsOpen (Good (n := n) p k) := by
  induction k with
  | zero => exact isOpen_integral p
  | succ k ih =>
    have h : Good (n := n) p (k + 1) =
        ⋃ v : {v : n → ℚ_[p] // v ⬝ᵥ v ≠ 0}, reflConj v.1 ⁻¹' Good p k := by
      ext X
      simp only [Good, Set.mem_iUnion, Set.mem_preimage, Subtype.exists, exists_prop]
      rfl
    rw [h]
    exact isOpen_iUnion fun v => ih.preimage
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

theorem continuousAt_reflConj (p : ℕ) [Fact p.Prime] {v : n → ℚ_[p]} (hv : v ⬝ᵥ v ≠ 0)
    (X : Matrix n n ℚ_[p]) : ContinuousAt (fun u => reflConj u X) v := by
  have h1 : Continuous fun u : n → ℚ_[p] => u ⬝ᵥ u := continuous_id.dotProduct continuous_id
  have h2 : ContinuousAt (fun u : n → ℚ_[p] => refl u) v :=
    continuousAt_const.sub (ContinuousAt.smul (continuousAt_const.div h1.continuousAt hv)
      (continuous_id.matrix_vecMulVec continuous_id).continuousAt)
  have h3 : Continuous fun Y : Matrix n n ℚ_[p] => Y * X * Y :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id
  exact h3.continuousAt.comp h2

theorem reflConj_single {K : Type*} [Field K] [CharZero K] (i : n) (X : Matrix n n K) (a b : n) :
    reflConj (Pi.single i 1) X a b = (if a = i then -1 else 1) * X a b * (if b = i then -1 else 1) := by
  have h : refl (Pi.single i (1 : K)) = diagonal fun a => if a = i then (-1 : K) else 1 := by
    ext a b
    rw [refl]
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      single_one_dotProduct, Pi.single_eq_same, Pi.single_apply, Matrix.one_apply, diagonal_apply]
    by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hab : a = b <;>
      simp_all
    norm_num
  rw [reflConj, h, mul_diagonal, diagonal_mul]

theorem good_succ [Nonempty n] (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Good (n := n) p k ⊆ Good p (k + 1) := by
  induction k with
  | zero =>
    intro X hX
    obtain ⟨i⟩ := ‹Nonempty n›
    refine ⟨Pi.single i 1, by simp, fun a b => ?_⟩
    rw [reflConj_single, norm_mul, norm_mul]
    have h : ∀ c : n, ‖(if c = i then (-1 : ℚ_[p]) else 1)‖ = 1 := fun c => by split_ifs <;> simp
    rw [h, h, one_mul, mul_one]
    exact hX a b
  | succ k ih =>
    rintro X ⟨v, hv, h⟩
    exact ⟨v, hv, ih h⟩

theorem good_mono [Nonempty n] (p : ℕ) [Fact p.Prime] {k l : ℕ} (h : k ≤ l) :
    Good (n := n) p k ⊆ Good p l :=
  monotone_nat_of_le_succ (f := Good (n := n) p) (good_succ p) h

/-- An orthogonal change of basis is a product of reflections. -/
theorem exists_good (p : ℕ) [Fact p.Prime] (s : Finset n) :
    ∀ (g X : Matrix n n ℚ_[p]), g * gᵀ = 1 → (∀ i ∉ s, g i = Pi.single i 1) →
      (∀ i j, ‖(g * X * gᵀ) i j‖ ≤ 1) → ∃ k, X ∈ Good p k := by
  induction s using Finset.induction_on with
  | empty =>
    intro g X hg hfix hint
    have h1 : g = 1 := by
      ext i j
      rw [hfix i (by simp), Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    have h2 : ∀ i j, ‖X i j‖ ≤ 1 := by simpa [h1] using hint
    exact ⟨0, h2⟩
  | insert i s hi ih =>
    -- one reflection moves row `i` to the basis vector and keeps the other fixed rows
    have key : ∀ (g X : Matrix n n ℚ_[p]) (v : n → ℚ_[p]), g * gᵀ = 1 → v ⬝ᵥ v ≠ 0 →
        refl v *ᵥ g i = Pi.single i 1 → (∀ j ∉ insert i s, g j = Pi.single j 1 ∧ v j = 0) →
        (∀ i j, ‖(g * X * gᵀ) i j‖ ≤ 1) → ∃ k, X ∈ Good p k := by
      intro g X v hg hv hvi hfix hint
      have hrow : ∀ j, (g * refl v) j = refl v *ᵥ g j := fun j => by
        rw [← refl_transpose v, mulVec_transpose, refl_transpose]; rfl
      obtain ⟨k, hk⟩ := ih (g * refl v) (reflConj v X)
        (by rw [transpose_mul, refl_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (refl v),
              refl_mul_self, one_mul, hg])
        (fun j hj => by
          rw [hrow]
          rcases eq_or_ne j i with rfl | hji
          · exact hvi
          · obtain ⟨h1, h2⟩ := hfix j (by simp [hji, hj])
            rw [refl_mulVec, h1, dotProduct_single, h2]; simp)
        (by
          have h1 : g * refl v * reflConj v X * (g * refl v)ᵀ = g * X * gᵀ := by
            rw [transpose_mul, refl_transpose, reflConj]
            calc g * refl v * (refl v * X * refl v) * (refl v * gᵀ)
                = g * (refl v * refl v) * X * (refl v * refl v) * gᵀ := by
                  simp only [Matrix.mul_assoc]
              _ = g * X * gᵀ := by rw [refl_mul_self, mul_one, mul_one]
          rw [h1]; exact hint)
      exact ⟨k + 1, v, hv, hk⟩
    intro g X hg hfix hint
    have hdot : ∀ a b, g a ⬝ᵥ g b = if a = b then 1 else 0 := fun a b => by
      have := congrFun (congrFun hg a) b
      rwa [Matrix.mul_apply', Matrix.one_apply] at this
    have hzero : ∀ j ∉ insert i s, g i j = 0 := fun j hj => by
      have h1 := hdot i j
      rw [hfix j hj, dotProduct_single, mul_one] at h1
      rw [h1, ite_eq_right_iff]
      rintro rfl; simp at hj
    have hii := hdot i i
    rw [ite_eq_left rfl] at hii
    by_cases hx : g i i = 1
    · -- move the row to `-e_i` first
      have hu : (g i + Pi.single i 1) ⬝ᵥ (g i + Pi.single i 1) = (4 : ℚ_[p]) := by
        simp [hii, hx]; norm_num
      have hr : refl (g i + Pi.single i 1) *ᵥ g i = -Pi.single i 1 := by
        rw [refl_mulVec, hu, add_dotProduct, hii, single_one_dotProduct, hx]
        ext a; simp; ring
      set u := g i + Pi.single i 1 with hudef
      have hrow : ∀ j, (g * refl u) j = refl u *ᵥ g j := fun j => by
        rw [← refl_transpose u, mulVec_transpose, refl_transpose]; rfl
      obtain ⟨k, hk⟩ := key (g * refl u) (reflConj u X) (Pi.single i 1)
        (by rw [transpose_mul, refl_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (refl u),
              refl_mul_self, one_mul, hg])
        (by simp)
        (by
          rw [hrow, hr, refl_mulVec]
          ext a; simp; ring)
        (fun j hj => by
          have hji : j ≠ i := by rintro rfl; simp at hj
          refine ⟨?_, by simp [hji]⟩
          rw [hrow, refl_mulVec, hfix j hj, dotProduct_single, hudef]
          simp [hzero j hj, hji])
        (by
          have h1 : g * refl u * reflConj u X * (g * refl u)ᵀ = g * X * gᵀ := by
            rw [transpose_mul, refl_transpose, reflConj]
            calc g * refl u * (refl u * X * refl u) * (refl u * gᵀ)
                = g * (refl u * refl u) * X * (refl u * refl u) * gᵀ := by
                  simp only [Matrix.mul_assoc]
              _ = g * X * gᵀ := by rw [refl_mul_self, mul_one, mul_one]
          rw [h1]; exact hint)
      exact ⟨k + 1, u, by rw [hu]; norm_num, hk⟩
    · have hx' : 1 - g i i ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      have hv : (g i - Pi.single i 1) ⬝ᵥ (g i - Pi.single i 1) = 2 * (1 - g i i) := by
        simp [hii]; ring
      refine key g X (g i - Pi.single i 1) hg (by rw [hv]; exact mul_ne_zero two_ne_zero hx') ?_
        (fun j hj => ⟨hfix j hj, ?_⟩) hint
      · rw [refl_mulVec, hv, sub_dotProduct, hii, single_one_dotProduct,
          div_self (mul_ne_zero two_ne_zero hx'), one_smul, sub_sub_cancel]
      · have hji : j ≠ i := by rintro rfl; simp at hj
        simp [hzero j hj, hji]

/-! ### Choice of a reflecting vector -/

/-- A nonscalar symmetric matrix has two different Rayleigh quotients at any given vector and a
suitable vector `e_i` or `e_i + e_j`. -/
theorem exists_dir {X : Matrix n n ℚ} (hX : X.IsSymm) (hns : ∀ c : ℚ, X ≠ c • 1) {v : n → ℚ}
    (hv : v ⬝ᵥ v ≠ 0) :
    ∃ w : n → ℚ, (∀ p : Nat.Primes, ∀ i, w i ∈ Loc p) ∧ (w ⬝ᵥ w = 1 ∨ w ⬝ᵥ w = 2) ∧
      (w ⬝ᵥ w) * (v ⬝ᵥ X *ᵥ v) - (w ⬝ᵥ X *ᵥ w) * (v ⬝ᵥ v) ≠ 0 := by
  by_contra! hcon
  have hs : ∀ (p : Nat.Primes) (i j : n), (Pi.single i 1 : n → ℚ) j ∈ Loc p := fun p i j => by
    rw [Pi.single_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hdiag : ∀ i, X i i = (v ⬝ᵥ X *ᵥ v) / (v ⬝ᵥ v) := fun i => by
    have h1 := hcon (Pi.single i 1) (fun p j => hs p i j) (by simp)
    simp only [single_one_dotProduct, mulVec_single_one, Pi.single_eq_same, one_mul,
      Matrix.col_apply] at h1
    rw [eq_div_iff hv]; linarith
  refine hns ((v ⬝ᵥ X *ᵥ v) / (v ⬝ᵥ v)) ?_
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · rw [← hij, hdiag, mul_one]
  · have h1 : (Pi.single i 1 + Pi.single j 1 : n → ℚ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) = 2 := by
      simp [hij, Ne.symm hij]; norm_num
    have h0 : ∀ (p : Nat.Primes) (k : n), (Pi.single i 1 + Pi.single j 1 : n → ℚ) k ∈ Loc p :=
      fun p k => by rw [Pi.add_apply]; exact add_mem (hs p i k) (hs p j k)
    have h2 := hcon (Pi.single i 1 + Pi.single j 1) h0 (Or.inr h1)
    have h3 : (Pi.single i 1 + Pi.single j 1 : n → ℚ) ⬝ᵥ X *ᵥ (Pi.single i 1 + Pi.single j 1) =
        X i i + X j j + 2 * X i j := by
      have := hX.apply i j
      simp only [mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
        mulVec_single_one, Matrix.col_apply, this]
      ring
    rw [h1, h3, hdiag i, hdiag j] at h2
    field_simp at h2
    rw [mul_zero]
    have h4 : X i j * (v ⬝ᵥ v) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_right hv

/-- One of `0, 1, -1` is not a root modulo `q` of a quadratic polynomial with leading coefficient
`1` or `2`. -/
theorem exists_unit_value {q : Nat.Primes} (hq : (q : ℕ) ≠ 2) {α β γ : ℚ} (hα : α = 1 ∨ α = 2)
    (hβ : β ∈ Loc q) (hγ : γ ∈ Loc q) :
    ∃ t ∈ Loc q, ‖((α * t ^ 2 + 2 * β * t + γ : ℚ) : ℚ_[q])‖ = 1 := by
  by_contra! hcon
  have hαq : α ∈ Loc q := by
    rcases hα with rfl | rfl
    · exact one_mem _
    · exact two_mem q
  have hsmall : ∀ t ∈ Loc q, ‖((α * t ^ 2 + 2 * β * t + γ : ℚ) : ℚ_[q])‖ < 1 := fun t ht =>
    lt_of_le_of_ne (mem_loc.1 (add_mem (add_mem (mul_mem hαq (pow_mem ht 2))
      (mul_mem (mul_mem (two_mem q) hβ) ht)) hγ)) (hcon t ht)
  have h1 := small_add (small_add (hsmall 1 (one_mem _)) (hsmall (-1) (neg_mem (one_mem _))))
    (small_mul (neg_mem (two_mem q)) (hsmall 0 (zero_mem _)))
  have h2 : ‖((2 : ℕ) : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes q.2 Nat.prime_two).2 hq)
  have h3 : (α * 1 ^ 2 + 2 * β * 1 + γ + (α * (-1) ^ 2 + 2 * β * (-1) + γ) +
      -2 * (α * 0 ^ 2 + 2 * β * 0 + γ) : ℚ) = 2 * α := by ring
  rw [h3] at h1
  rcases hα with rfl | rfl
  · push_cast at h1 h2
    rw [mul_one, h2] at h1
    exact lt_irrefl _ h1
  · push_cast at h1 h2
    rw [norm_mul, h2, mul_one] at h1
    exact lt_irrefl _ h1

omit [DecidableEq n] in
theorem dot_mem {p : Nat.Primes} {v w : n → ℚ} (hv : ∀ i, v i ∈ Loc p) (hw : ∀ i, w i ∈ Loc p) :
    v ⬝ᵥ w ∈ Loc p :=
  sum_mem fun i _ => mul_mem (hv i) (hw i)

omit [DecidableEq n] in
theorem mulVec_mem {p : Nat.Primes} {X : Matrix n n ℚ} {v : n → ℚ} (hX : ∀ i j, X i j ∈ Loc p)
    (hv : ∀ i, v i ∈ Loc p) (i : n) : (X *ᵥ v) i ∈ Loc p :=
  dot_mem (hX i) hv

/-- The reflecting vector: prescribed approximately at the primes of `S`, and such that `vᵀ X v` is
a unit at every other prime dividing the norm of `v`. -/
theorem exists_vector {X : Matrix n n ℚ} (hX : X.IsSymm) (hns : ∀ c : ℚ, X ≠ c • 1)
    (S : Finset Nat.Primes) (h2 : ∀ q ∉ S, (q : ℕ) ≠ 2) (hint : ∀ p ∉ S, ∀ i j, X i j ∈ Loc p)
    (u : ∀ p : Nat.Primes, n → ℚ_[p]) (ε : Nat.Primes → ℝ) (hε : ∀ p, 0 < ε p)
    (hne : ∀ v : n → ℚ, (∀ p ∈ S, ∀ i, ‖(v i : ℚ_[p]) - u p i‖ < ε p) → v ⬝ᵥ v ≠ 0) :
    ∃ v : n → ℚ, (∀ p ∈ S, ∀ i, ‖(v i : ℚ_[p]) - u p i‖ < ε p) ∧ (∀ p ∉ S, ∀ i, v i ∈ Loc p) ∧
      ∀ p ∉ S, ‖((v ⬝ᵥ v : ℚ) : ℚ_[p])‖ < 1 → ‖((v ⬝ᵥ X *ᵥ v : ℚ) : ℚ_[p])‖ = 1 := by
  classical
  choose v₀ hv₀ hv₀' using fun i => exists_approx S (fun p => u p i) ε hε
  obtain ⟨w, hw, hα, hN⟩ := exists_dir hX hns (hne v₀ fun p hp i => hv₀ i p hp)
  have hsymm : v₀ ⬝ᵥ X *ᵥ w = w ⬝ᵥ X *ᵥ v₀ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX.eq, dotProduct_comm]
  have hP : ∀ t : ℚ, (v₀ + t • w) ⬝ᵥ (v₀ + t • w) =
      (w ⬝ᵥ w) * t ^ 2 + 2 * (w ⬝ᵥ v₀) * t + v₀ ⬝ᵥ v₀ := fun t => by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v₀ w]
    ring
  have hQ : ∀ t : ℚ, (v₀ + t • w) ⬝ᵥ X *ᵥ (v₀ + t • w) =
      (w ⬝ᵥ X *ᵥ w) * t ^ 2 + 2 * (w ⬝ᵥ X *ᵥ v₀) * t + v₀ ⬝ᵥ X *ᵥ v₀ := fun t => by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm]
    ring
  -- a nonzero number in the ideal generated by the two quadratic polynomials
  set m : ℚ := 2 * ((w ⬝ᵥ w) * (w ⬝ᵥ X *ᵥ v₀) - (w ⬝ᵥ X *ᵥ w) * (w ⬝ᵥ v₀)) with hm
  set N : ℚ := (w ⬝ᵥ w) * (v₀ ⬝ᵥ X *ᵥ v₀) - (w ⬝ᵥ X *ᵥ w) * (v₀ ⬝ᵥ v₀) with hNdef
  set U : ℚ := (m • v₀ - N • w) ⬝ᵥ (m • v₀ - N • w) with hU
  have hUeq : U = (w ⬝ᵥ w) * N ^ 2 - 2 * (w ⬝ᵥ v₀) * m * N + (v₀ ⬝ᵥ v₀) * m ^ 2 := by
    simp only [hU, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v₀ w]
    ring
  have hU0 : U ≠ 0 := fun h => by
    have h1 : m • v₀ = N • w := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h)
    have h2 : m ^ 2 * (v₀ ⬝ᵥ v₀) = N ^ 2 * (w ⬝ᵥ w) := by
      have := congrArg (fun z => z ⬝ᵥ z) h1
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
      linear_combination this
    have h3 : m ^ 2 * (v₀ ⬝ᵥ X *ᵥ v₀) = N ^ 2 * (w ⬝ᵥ X *ᵥ w) := by
      have := congrArg (fun z => z ⬝ᵥ X *ᵥ z) h1
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
      linear_combination this
    refine pow_ne_zero 3 hN ?_
    linear_combination N ^ 2 * hNdef - (v₀ ⬝ᵥ X *ᵥ v₀) * h2 + (v₀ ⬝ᵥ v₀) * h3
  obtain ⟨F, hF⟩ := exists_bad hU0
  have hloc : ∀ p ∉ S, ∀ i, v₀ i ∈ Loc p := fun p hp i => hv₀' i p hp
  have hchoice : ∀ q : Nat.Primes, ∃ t : ℚ, q ∉ S → t ∈ Loc q ∧
      ‖(((w ⬝ᵥ w) * t ^ 2 + 2 * (w ⬝ᵥ v₀) * t + v₀ ⬝ᵥ v₀ : ℚ) : ℚ_[q])‖ = 1 := fun q => by
    by_cases hq : q ∈ S
    · exact ⟨0, fun h => absurd hq h⟩
    · obtain ⟨t, ht, h⟩ := exists_unit_value (h2 q hq) hα (dot_mem (hw q) (hloc q hq))
        (dot_mem (hloc q hq) (hloc q hq))
      exact ⟨t, fun _ => ⟨ht, h⟩⟩
  choose τ hτ using hchoice
  obtain ⟨t, ht, ht'⟩ := exists_approx (S ∪ F) (fun p => if p ∈ S then 0 else (τ p : ℚ_[p]))
    (fun p => min (ε p) 1) (fun p => lt_min (hε p) one_pos)
  have htS : ∀ p ∉ S, t ∈ Loc p := fun p hp => by
    by_cases hpF : p ∈ F
    · have h1 := ht p (Finset.mem_union_right _ hpF)
      rw [ite_eq_right hp] at h1
      have h3 : t - τ p ∈ Loc p := by
        rw [mem_loc]; push_cast; exact (h1.trans_le (min_le_right _ _)).le
      simpa using add_mem h3 (hτ p hp).1
    · exact ht' p (by simp [hp, hpF])
  refine ⟨v₀ + t • w, fun p hp i => ?_, fun p hp i =>
    add_mem (hloc p hp i) (mul_mem (htS p hp) (hw p i)), fun p hp hsmall => ?_⟩
  · have h1 := ht p (Finset.mem_union_left _ hp)
    rw [ite_eq_left hp, sub_zero] at h1
    have h3 : (((v₀ + t • w) i : ℚ) : ℚ_[p]) - u p i =
        ((v₀ i : ℚ_[p]) - u p i) + (t : ℚ_[p]) * (w i : ℚ_[p]) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [h3]
    refine (Padic.nonarchimedean _ _).trans_lt (max_lt (hv₀ i p hp) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw p i)).trans_lt
      (h1.trans_le (min_le_left _ _))
  · have hα' : w ⬝ᵥ w ∈ Loc p := dot_mem (hw p) (hw p)
    have hβ' : w ⬝ᵥ v₀ ∈ Loc p := dot_mem (hw p) (hloc p hp)
    have hγ' : v₀ ⬝ᵥ v₀ ∈ Loc p := dot_mem (hloc p hp) (hloc p hp)
    have ha' : w ⬝ᵥ X *ᵥ w ∈ Loc p := dot_mem (hw p) (mulVec_mem (hint p hp) (hw p))
    have hb' : w ⬝ᵥ X *ᵥ v₀ ∈ Loc p := dot_mem (hw p) (mulVec_mem (hint p hp) (hloc p hp))
    have hc' : v₀ ⬝ᵥ X *ᵥ v₀ ∈ Loc p := dot_mem (hloc p hp) (mulVec_mem (hint p hp) (hloc p hp))
    have h2' : (2 : ℚ) ∈ Loc p := two_mem p
    have hm' : m ∈ Loc p := mul_mem h2' (sub_mem (mul_mem hα' hb') (mul_mem ha' hβ'))
    have hN' : N ∈ Loc p := sub_mem (mul_mem hα' hc') (mul_mem ha' hγ')
    have htp := htS p hp
    rw [hP] at hsmall
    rw [hQ]
    by_contra hne1
    have hQs : ‖(((w ⬝ᵥ X *ᵥ w) * t ^ 2 + 2 * (w ⬝ᵥ X *ᵥ v₀) * t + v₀ ⬝ᵥ X *ᵥ v₀ : ℚ) : ℚ_[p])‖
        < 1 := lt_of_le_of_ne (mem_loc.1 (add_mem (add_mem (mul_mem ha' (pow_mem htp 2))
          (mul_mem (mul_mem h2' hb') htp)) hc')) hne1
    -- the prime divides `U`
    have hℓ : ‖((m * t + N : ℚ) : ℚ_[p])‖ < 1 := by
      have := small_add (small_mul hα' hQs) (small_mul (neg_mem ha') hsmall)
      convert this using 3
      rw [hm, hNdef]; ring
    have hUs : ‖(U : ℚ_[p])‖ < 1 := by
      have h5 : -((w ⬝ᵥ w) * (m * t + N) - 2 * (w ⬝ᵥ w) * N + 2 * (w ⬝ᵥ v₀) * m) ∈ Loc p :=
        neg_mem (add_mem (sub_mem (mul_mem hα' (add_mem (mul_mem hm' htp) hN'))
          (mul_mem (mul_mem h2' hα') hN')) (mul_mem (mul_mem h2' hβ') hm'))
      have := small_add (small_mul (pow_mem hm' 2) hsmall) (small_mul h5 hℓ)
      convert this using 3
      rw [hUeq]; ring
    have hpF : p ∈ F := by
      by_contra h; exact hUs.ne (hF p h)
    -- but `t` was chosen there to make the norm a unit
    obtain ⟨hτ1, hτ2⟩ := hτ p hp
    have h1 := ht p (Finset.mem_union_right _ hpF)
    rw [ite_eq_right hp] at h1
    have h3 : ‖((t - τ p : ℚ) : ℚ_[p])‖ < 1 := by
      push_cast; exact h1.trans_le (min_le_right _ _)
    refine hsmall.ne (unit_of_near hτ2 ?_)
    have h4 := small_mul (add_mem (mul_mem hα' (add_mem htp hτ1)) (mul_mem h2' hβ')) h3
    convert h4 using 3
    ring

/-! ### The induction over the reflections -/

theorem refl_mem {p : Nat.Primes} {v : n → ℚ} (hv : ∀ i, v i ∈ Loc p)
    (h : ‖((v ⬝ᵥ v : ℚ) : ℚ_[p])‖ = 1) (i j : n) : refl v i j ∈ Loc p := by
  rw [refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, div_eq_mul_inv]
  refine sub_mem ?_ (mul_mem (mul_mem (two_mem p) (inv_mem_loc h)) (mul_mem (hv i) (hv j)))
  rw [Matrix.one_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _

omit [DecidableEq n] in
theorem mul_apply_mem {p : Nat.Primes} {X Y : Matrix n n ℚ} (hX : ∀ i j, X i j ∈ Loc p)
    (hY : ∀ i j, Y i j ∈ Loc p) (i j : n) : (X * Y) i j ∈ Loc p := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem reflConj_mem {p : Nat.Primes} {v : n → ℚ} {X : Matrix n n ℚ} (hv : ∀ i, v i ∈ Loc p)
    (h : ‖((v ⬝ᵥ v : ℚ) : ℚ_[p])‖ = 1) (hX : ∀ i j, X i j ∈ Loc p) (i j : n) :
    reflConj v X i j ∈ Loc p :=
  mul_apply_mem (mul_apply_mem (refl_mem hv h) hX) (refl_mem hv h) i j

/-- The integral matrices up to a matrix of rank at most one. -/
def NearInt (p : Nat.Primes) (X : Matrix n n ℚ) : Prop :=
  ∃ (c : ℚ) (z : n → ℚ), ∀ i j, (X - c • vecMulVec z z) i j ∈ Loc p

/-- Reflections are performed one by one. At the end the matrix is integral outside a finite set of
primes `T`, and at each prime of `T` it is integral up to a matrix of rank at most one. -/
theorem exists_reflections [Nonempty n] (S : Finset Nat.Primes) (h2 : ∀ q ∉ S, (q : ℕ) ≠ 2)
    (hS : S.Nonempty) (k : ℕ) :
    ∀ (X : Matrix n n ℚ) (T : Finset Nat.Primes), X.IsSymm → (∀ c : ℚ, X ≠ c • 1) → Disjoint S T →
      (∀ p ∈ S, X.map (Rat.castHom ℚ_[p]) ∈ Good p k) →
      (∀ p ∉ S ∪ T, ∀ i j, X i j ∈ Loc p) → (∀ p ∈ T, NearInt p X) →
      ∃ (g : Matrix n n ℚ) (T' : Finset Nat.Primes), g * gᵀ = 1 ∧
        (∀ p ∉ T', ∀ i j, (g * X * gᵀ) i j ∈ Loc p) ∧ ∀ p ∈ T', NearInt p (g * X * gᵀ) := by
  classical
  induction k with
  | zero =>
    intro X T _ _ _ hgood hint hT
    refine ⟨1, T, by simp, fun p hp i j => ?_, by simpa using hT⟩
    simp only [one_mul, transpose_one, mul_one]
    by_cases hpS : p ∈ S
    · exact hgood p hpS i j
    · exact hint p (by simp [hpS, hp]) i j
  | succ k ih =>
    intro X T hX hns hST hgood hint hT
    obtain ⟨e⟩ := ‹Nonempty n›
    -- the prescribed columns and precisions
    have hdata : ∀ p : Nat.Primes, ∃ (u : n → ℚ_[p]) (ε : ℝ), 0 < ε ∧
        (p ∈ S → ∀ v : n → ℚ, (∀ i, ‖(v i : ℚ_[p]) - u i‖ < ε) → v ⬝ᵥ v ≠ 0 ∧
          (reflConj v X).map (Rat.castHom ℚ_[p]) ∈ Good p k) ∧
        (p ∉ S → ε = 1 ∧ u = Pi.single e 1) := fun p => by
      by_cases hp : p ∈ S
      · obtain ⟨u, hu, hgu⟩ := hgood p hp
        have h1 : ∀ᶠ v in nhds u, v ⬝ᵥ v ≠ 0 ∧ reflConj v (X.map (Rat.castHom ℚ_[p])) ∈ Good p k :=
          (((continuous_id.dotProduct continuous_id).continuousAt (x := u)).eventually_ne hu).and
            ((continuousAt_reflConj p hu _).eventually ((isOpen_good p k).mem_nhds hgu))
        obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h1
        refine ⟨u, ε, hε, fun _ v hv => ?_, fun h => absurd hp h⟩
        obtain ⟨h4, h5⟩ := h3 (y := (Rat.castHom ℚ_[p]) ∘ v)
          ((dist_pi_lt_iff hε).2 fun i => by rw [dist_eq_norm]; exact hv i)
        refine ⟨fun h => h4 ?_, by rw [reflConj_map]; exact h5⟩
        rw [← RingHom.map_dotProduct, h, map_zero]
      · exact ⟨Pi.single e 1, 1, one_pos, fun h => absurd h hp, fun _ => ⟨rfl, rfl⟩⟩
    choose u ε hε huS huT using hdata
    obtain ⟨p₀, hp₀⟩ := hS
    obtain ⟨v, hv, hvint, hvb⟩ := exists_vector hX hns (S ∪ T)
      (fun q hq => h2 q fun h => hq (Finset.mem_union_left _ h)) hint u ε hε
      (fun v hv => (huS p₀ hp₀ v (hv p₀ (Finset.mem_union_left _ hp₀))).1)
    have hv0 : v ⬝ᵥ v ≠ 0 := (huS p₀ hp₀ v (hv p₀ (Finset.mem_union_left _ hp₀))).1
    -- at the earlier primes the reflection is integral
    have hvT : ∀ p ∈ T, (∀ i, v i ∈ Loc p) ∧ ‖((v ⬝ᵥ v : ℚ) : ℚ_[p])‖ = 1 := fun p hp => by
      obtain ⟨h3, h4⟩ := huT p (Finset.disjoint_right.1 hST hp)
      have h5 : ∀ i, ‖((v i - (Pi.single e 1 : n → ℚ) i : ℚ) : ℚ_[p])‖ < 1 := fun i => by
        have := hv p (Finset.mem_union_right _ hp) i
        rw [h3, h4] at this
        convert this using 2
        rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
      have h6 : ∀ i, (Pi.single e 1 : n → ℚ) i ∈ Loc p := fun i => by
        rw [Pi.single_apply]; split_ifs
        · exact one_mem _
        · exact zero_mem _
      have h7 : ∀ i, v i ∈ Loc p := fun i => by
        have := add_mem (mem_loc.2 (h5 i).le) (h6 i)
        rwa [sub_add_cancel] at this
      refine ⟨h7, unit_of_near (x := 1) (by simp) ?_⟩
      have h8 : v ⬝ᵥ v - 1 = ∑ i, (v i + (Pi.single e 1 : n → ℚ) i) *
          (v i - (Pi.single e 1 : n → ℚ) i) := by
        have h9 : v ⬝ᵥ v - 1 = v ⬝ᵥ v - (Pi.single e 1 : n → ℚ) ⬝ᵥ Pi.single e 1 := by simp
        rw [h9, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h8]
      refine Finset.sum_induction _ (fun x : ℚ => ‖(x : ℚ_[p])‖ < 1) (fun a b => small_add)
        (by simp) fun i _ => small_mul (add_mem (h7 i) (h6 i)) (h5 i)
    obtain ⟨F, hF⟩ := exists_bad hv0
    obtain ⟨g, T', hg, h3, h4⟩ := ih (reflConj v X) (T ∪ (F \ S)) (reflConj_isSymm v hX)
      (fun c hc => hns c (by rw [← reflConj_reflConj v X, hc, reflConj_scalar]))
      (Finset.disjoint_union_right.2 ⟨hST, Finset.disjoint_sdiff⟩)
      (fun p hp => (huS p hp v (hv p (Finset.mem_union_left _ hp))).2)
      (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hp
        have hpF : p ∉ F := fun h => hp.1 (hp.2.2 h)
        have hpST : p ∉ S ∪ T := by simp [hp.1, hp.2.1]
        exact reflConj_mem (hvint p hpST) (hF p hpF) (hint p hpST))
      (fun p hp => by
        by_cases hpT : p ∈ T
        · obtain ⟨c, z, hcz⟩ := hT p hpT
          obtain ⟨h5, h6⟩ := hvT p hpT
          refine ⟨c, refl v *ᵥ z, fun i j => ?_⟩
          rw [← reflConj_sub_smul]
          exact reflConj_mem h5 h6 hcz i j
        · have hpS : p ∉ S := by
            have := (Finset.mem_union.1 hp).resolve_left hpT
            exact (Finset.mem_sdiff.1 this).2
          have hpST : p ∉ S ∪ T := by simp [hpS, hpT]
          have hvp := hvint p hpST
          have hle : ‖((v ⬝ᵥ v : ℚ) : ℚ_[p])‖ ≤ 1 := dot_mem hvp hvp
          rcases hle.lt_or_eq with hlt | heq
          · have hb := hvb p hpST hlt
            have hb0 : v ⬝ᵥ X *ᵥ v ≠ 0 := fun h => by rw [h] at hb; simp at hb
            refine ⟨v ⬝ᵥ X *ᵥ v, (2 / (v ⬝ᵥ v)) • v - (v ⬝ᵥ X *ᵥ v)⁻¹ • (X *ᵥ v), fun i j => ?_⟩
            rw [reflConj_sub hX hb0, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
            have hy := mulVec_mem (hint p hpST) hvp
            exact sub_mem (hint p hpST i j) (mul_mem (inv_mem_loc hb) (mul_mem (hy i) (hy j)))
          · refine ⟨0, 0, fun i j => ?_⟩
            rw [zero_smul, sub_zero]
            exact reflConj_mem hvp heq (hint p hpST) i j)
    have h5 : g * refl v * X * (g * refl v)ᵀ = g * reflConj v X * gᵀ := by
      rw [transpose_mul, refl_transpose, reflConj]; simp only [Matrix.mul_assoc]
    refine ⟨g * refl v, T', ?_, by rw [h5]; exact h3, by rw [h5]; exact h4⟩
    rw [transpose_mul, refl_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (refl v),
      refl_mul_self, one_mul, hg]

/-! ### Combining the corrections -/

/-- A rational number integral at every prime is an integer. -/
theorem exists_int {x : ℚ} (hx : ∀ p : Nat.Primes, x ∈ Loc p) : ∃ m : ℤ, (m : ℚ) = x := by
  have h1 : x.den = 1 := by
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have h2 := mem_loc.1 (hx ⟨p, hp⟩)
    have hnum : ¬ p ∣ x.num.natAbs := fun h3 =>
      hp.one_lt.ne' (Nat.dvd_one.1 (x.reduced ▸ Nat.dvd_gcd h3 hpd))
    have := Fact.mk hp
    have h4 : ‖(x.num : ℚ_[p])‖ = 1 := by
      refine le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun h5 => hnum ?_)
      exact Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h5)
    have h5 : ‖((x.den : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 hpd
    have h6 : (x.num : ℚ_[p]) = (x : ℚ_[p]) * (x.den : ℕ) := by
      exact_mod_cast (Rat.mul_den_eq_num x).symm
    rw [h6, norm_mul] at h4
    exact ((mul_le_of_le_one_left (norm_nonneg _) h2).trans_lt h5).ne h4
  exact ⟨x.num, Rat.coe_int_num_of_den_eq_one h1⟩

omit [Fintype n] [DecidableEq n] in
/-- One matrix of rank at most one serves all primes. -/
theorem exists_correction [Finite n] {A : Matrix n n ℚ} (T : Finset Nat.Primes)
    (hA : ∀ p ∉ T, ∀ i j, A i j ∈ Loc p) (hT : ∀ p ∈ T, NearInt p A) :
    ∃ (c : ℚ) (z : n → ℚ), ∀ (p : Nat.Primes) (i j : n), (A - c • vecMulVec z z) i j ∈ Loc p := by
  classical
  have := Fintype.ofFinite n
  have hdata : ∀ p : Nat.Primes, ∃ (c₀ : ℚ_[p]) (z₀ : n → ℚ_[p]) (ε : ℝ), 0 < ε ∧
      (p ∈ T → ∀ (c : ℚ) (z : n → ℚ), ‖(c : ℚ_[p]) - c₀‖ < ε →
        (∀ i, ‖(z i : ℚ_[p]) - z₀ i‖ < ε) → ∀ i j, (A - c • vecMulVec z z) i j ∈ Loc p) :=
    fun p => by
      by_cases hp : p ∈ T
      · obtain ⟨c, z, hcz⟩ := hT p hp
        let φ : ℚ_[p] × (n → ℚ_[p]) → Matrix n n ℚ_[p] := fun x =>
          A.map (Rat.castHom ℚ_[p]) - x.1 • vecMulVec x.2 x.2
        have hφ : Continuous φ := Continuous.sub continuous_const 
          (g := fun x : ℚ_[p] × (n → ℚ_[p]) => x.1 • vecMulVec x.2 x.2)
          (continuous_fst.smul (continuous_snd.matrix_vecMulVec continuous_snd))
        have hcast : ∀ (c : ℚ) (z : n → ℚ) (i j : n),
            φ (c, fun i => (z i : ℚ_[p])) i j = (((A - c • vecMulVec z z) i j : ℚ) : ℚ_[p]) :=
          fun c z i j => by simp [φ, vecMulVec_apply]
        have hmem := ((isOpen_integral (n := n) p).preimage hφ).mem_nhds
          (x := (((c : ℚ) : ℚ_[p]), fun i => (z i : ℚ_[p])))
          (fun i j => by rw [hcast]; exact hcz i j)
        obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 hmem
        refine ⟨c, fun i => z i, ε, hε, fun _ c' z' hc' hz' i j => ?_⟩
        have h4 := h3 (a := (((c' : ℚ) : ℚ_[p]), fun i => (z' i : ℚ_[p]))) (by
          rw [Metric.mem_ball, Prod.dist_eq]
          refine max_lt (by rw [dist_eq_norm]; exact hc') ((dist_pi_lt_iff hε).2 fun i => ?_)
          rw [dist_eq_norm]; exact hz' i)
        have h5 := h4 i j
        rw [hcast] at h5
        exact h5
      · exact ⟨0, 0, 1, one_pos, fun h => absurd h hp⟩
  choose c₀ z₀ ε hε hcz using hdata
  obtain ⟨c, hc, hc'⟩ := exists_approx T c₀ ε hε
  choose z hz hz' using fun i => exists_approx T (fun p => z₀ p i) ε hε
  refine ⟨c, z, fun p i j => ?_⟩
  by_cases hp : p ∈ T
  · exact hcz p hp c z (hc p hp) (fun i => hz i p hp) i j
  · rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    exact sub_mem (hA p hp i j) (mul_mem (hc' p hp) (mul_mem (hz' i p hp) (hz' j p hp)))

/-- **Lemma 3 of the written proof.** Let `B` be a symmetric rational matrix such that for every
prime `p` some orthogonal `g` over the `p`-adic numbers makes `g B gᵀ` integral. Then there are a
rational orthogonal matrix `g`, a rational number `c` and a rational column `z` for which
`g B gᵀ - c z zᵀ` is an integer matrix. -/
theorem rank_one_correction (B : Matrix n n ℚ) (hB : B.IsSymm)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ g : Matrix n n ℚ_[p], g * gᵀ = 1 ∧
      ∀ i j, ‖(g * B.map (Rat.cast : ℚ → ℚ_[p]) * gᵀ) i j‖ ≤ 1) :
    ∃ (g : Matrix n n ℚ) (c : ℚ) (z : n → ℚ) (A : Matrix n n ℤ), g * gᵀ = 1 ∧
      g * B * gᵀ - c • vecMulVec z z = A.map (Int.cast : ℤ → ℚ) := by
  classical
  suffices hsuff : ∃ (g : Matrix n n ℚ) (T : Finset Nat.Primes), g * gᵀ = 1 ∧
      (∀ p ∉ T, ∀ i j, (g * B * gᵀ) i j ∈ Loc p) ∧ ∀ p ∈ T, NearInt p (g * B * gᵀ) by
    obtain ⟨g, T, hg, h1, h2⟩ := hsuff
    obtain ⟨c, z, hcz⟩ := exists_correction T h1 h2
    choose A hA using fun i j => exists_int fun p => hcz p i j
    exact ⟨g, c, z, Matrix.of A, hg, by ext i j; exact (hA i j).symm⟩
  by_cases hns : ∃ c : ℚ, B = c • 1
  · -- a scalar matrix is already integral
    obtain ⟨c, rfl⟩ := hns
    refine ⟨1, ∅, by simp, fun p _ i j => ?_, by simp⟩
    obtain ⟨g, hg, hint⟩ := h p
    have h1 : (c • (1 : Matrix n n ℚ)).map (Rat.cast : ℚ → ℚ_[p]) = (c : ℚ_[p]) • 1 := by
      ext a b; simp [Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℚ_[p])]
    rw [h1, mul_smul_comm, mul_one, smul_mul_assoc, hg, ← h1] at hint
    simpa only [one_mul, transpose_one, mul_one] using mem_loc.2 (hint i j)
  push Not at hns
  have hne : Nonempty n := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact hns 0 (Subsingleton.elim _ _)
  -- the finite set of bad primes
  have hbad : ∀ i j, ∃ F : Finset Nat.Primes, ∀ p ∉ F, B i j ∈ Loc p := fun i j => by
    rcases eq_or_ne (B i j) 0 with h0 | h0
    · exact ⟨∅, fun p _ => by rw [h0]; exact zero_mem _⟩
    · obtain ⟨F, hF⟩ := exists_bad h0
      exact ⟨F, fun p hp => (hF p hp).le⟩
  choose F hF using hbad
  set S : Finset Nat.Primes := insert ⟨2, Nat.prime_two⟩
    (Finset.univ.biUnion fun x : n × n => F x.1 x.2) with hS
  have hk : ∀ p : Nat.Primes, ∃ k, B.map (Rat.castHom ℚ_[p]) ∈ Good p k := fun p => by
    obtain ⟨g, hg, hint⟩ := h p
    exact exists_good p Finset.univ g _ hg (by simp) hint
  choose k hk using hk
  obtain ⟨g, T, h1, h2, h3⟩ := exists_reflections S
    (fun q hq h0 => hq (Finset.mem_insert.2 (Or.inl (Subtype.ext h0))))
    ⟨_, Finset.mem_insert_self _ _⟩ (S.sup k) B ∅ hB hns (Finset.disjoint_empty_right _)
    (fun p hp => good_mono p (Finset.le_sup hp) (hk p))
    (fun p hp i j => hF i j p fun h0 => hp (by
      rw [Finset.union_empty, hS]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, h0⟩)))
    (by simp)
  exact ⟨g, T, h1, h2, h3⟩

end BukhGraphMultiplicity
