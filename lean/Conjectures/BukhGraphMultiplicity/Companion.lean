import Conjectures.BukhGraphMultiplicity.Model
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The model attached to a totally real polynomial

For a monic integer polynomial `f` of degree `e + 1` with distinct real roots `r j` we construct a
positive definite integral form of odd determinant for which the companion matrix of `f` is
self-adjoint, and feed it into the unimodular model.
-/

namespace BukhGraphMultiplicity

open Matrix Polynomial Finset

variable {e : ℕ}

/-- The companion matrix of a monic polynomial of degree `e + 1`. -/
def comp (f : ℤ[X]) (e : ℕ) : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ :=
  Matrix.of fun i j => if (j : ℕ) < e then if (i : ℕ) = j + 1 then 1 else 0 else -f.coeff i

/-- The hypothesis that `r` lists the roots of the monic polynomial `f`. -/
structure RealRoots (f : ℤ[X]) (e : ℕ) (r : Fin (e + 1) → ℝ) : Prop where
  monic : f.Monic
  natDegree : f.natDegree = e + 1
  inj : Function.Injective r
  root : ∀ j, aeval (r j) f = 0

variable {f : ℤ[X]} {r : Fin (e + 1) → ℝ}

theorem RealRoots.pow_eq (h : RealRoots f e r) (j) :
    r j ^ (e + 1) = -∑ i : Fin (e + 1), (f.coeff i : ℝ) * r j ^ (i : ℕ) := by
  have h1 := h.root j
  rw [aeval_eq_sum_range, h.natDegree, Finset.sum_range_succ, ← h.natDegree, h.monic.coeff_natDegree,
    h.natDegree, Finset.sum_range] at h1
  simp only [zsmul_eq_mul, Int.cast_one, one_mul] at h1
  linarith

theorem RealRoots.vand_mul (h : RealRoots f e r) :
    vandermonde r * (comp f e).map (Int.cast : ℤ → ℝ) = diagonal r * vandermonde r := by
  ext i j
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [vandermonde_apply, comp, map_apply, of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j + 1, by omega⟩]
    · simp [hj, pow_succ, mul_comm]
    · intro b _ hb
      have : (b : ℕ) ≠ j + 1 := fun h => hb (Fin.ext h)
      simp [hj, this]
    · simp
  · have hj' : (j : ℕ) = e := by omega
    rw [hj', ← pow_succ', h.pow_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp; ring

theorem vand_det_ne (h : RealRoots f e r) : (vandermonde r).det ≠ 0 :=
  det_vandermonde_ne_zero_iff.2 h.inj

theorem RealRoots.vand_mul_pow (h : RealRoots f e r) (n : ℕ) :
    vandermonde r * ((comp f e) ^ n).map (Int.cast : ℤ → ℝ) =
      diagonal (fun j => r j ^ n) * vandermonde r := by
  induction n with
  | zero => simp [Matrix.map_one]
  | succ n ih =>
    have : ((comp f e) ^ (n + 1)).map (Int.cast : ℤ → ℝ) =
        ((comp f e) ^ n).map (Int.cast : ℤ → ℝ) * (comp f e).map (Int.cast : ℤ → ℝ) := by
      rw [pow_succ]; exact Matrix.map_mul (f := Int.castRingHom ℝ)
    rw [this, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h.vand_mul, ← Matrix.mul_assoc,
      diagonal_mul_diagonal]
    simp only [pow_succ]

theorem isUnit_vand (h : RealRoots f e r) : IsUnit (vandermonde r) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (vand_det_ne h))

/-- Power sums of the roots are traces of powers of the companion matrix. -/
theorem RealRoots.trace_pow (h : RealRoots f e r) (n : ℕ) :
    (((comp f e) ^ n).trace : ℝ) = ∑ j, r j ^ n := by
  have hu := isUnit_vand h
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have h1 : ((comp f e) ^ n).map (Int.cast : ℤ → ℝ) =
      (vandermonde r)⁻¹ * (diagonal (fun j => r j ^ n) * vandermonde r) := by
    rw [← h.vand_mul_pow, ← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
  have h2 : (((comp f e) ^ n).trace : ℝ) = (((comp f e) ^ n).map (Int.cast : ℤ → ℝ)).trace := by
    simp [Matrix.trace]
  rw [h2, h1, Matrix.trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one,
    Matrix.trace_diagonal]

/-- The companion matrix is a root of its polynomial. -/
theorem RealRoots.cayley (h : RealRoots f e r) :
    (comp f e) ^ (e + 1) = -∑ i : Fin (e + 1), f.coeff i • (comp f e) ^ (i : ℕ) := by
  have hinj : Function.Injective fun A : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ =>
      A.map (Int.cast : ℤ → ℝ) := Matrix.map_injective Int.cast_injective
  apply hinj
  apply (isUnit_vand h).mul_left_cancel
  change vandermonde r * ((comp f e) ^ (e + 1)).map (Int.cast : ℤ → ℝ) =
    vandermonde r * (-∑ i : Fin (e + 1), f.coeff i • (comp f e) ^ (i : ℕ)).map (Int.cast : ℤ → ℝ)
  have h2 : (-∑ i : Fin (e + 1), f.coeff i • (comp f e) ^ (i : ℕ)).map (Int.cast : ℤ → ℝ) =
      -∑ i : Fin (e + 1), (f.coeff i : ℝ) • ((comp f e) ^ (i : ℕ)).map (Int.cast : ℤ → ℝ) := by
    ext a b
    simp [-zsmul_eq_mul, Matrix.sum_apply, Matrix.smul_apply]
  rw [h2, h.vand_mul_pow, Matrix.mul_neg, Matrix.mul_sum]
  simp only [Matrix.mul_smul, h.vand_mul_pow]
  ext a b
  simp only [diagonal_mul, h.pow_eq a, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, neg_mul, Finset.sum_mul, mul_assoc]

/-- The Hankel matrix of an additive functional of the powers of the companion matrix. -/
def hankel (f : ℤ[X]) (e : ℕ) (φ : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ →+ ℤ) :
    Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ :=
  Matrix.of fun i j => φ ((comp f e) ^ ((i : ℕ) + j))

theorem hankel_isSymm (φ) : (hankel f e φ).IsSymm := by
  ext i j; simp [hankel, add_comm]

theorem RealRoots.hankel_mul (h : RealRoots f e r) (φ) :
    hankel f e φ * comp f e = Matrix.of fun i j : Fin (e + 1) => φ ((comp f e) ^ ((i : ℕ) + j + 1)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel, of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j + 1, by omega⟩]
    · simp [comp, hj, add_assoc]
    · intro b _ hb
      have : (b : ℕ) ≠ j + 1 := fun h => hb (Fin.ext h)
      simp [comp, hj, this]
    · simp
  · have hj' : (j : ℕ) = e := by omega
    rw [hj', add_assoc, pow_add _ _ (e + 1), h.cayley, Matrix.mul_neg, Matrix.mul_sum, map_neg,
      map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, ← pow_add, map_zsmul]
    simp [comp, hj]; ring

theorem RealRoots.hankel_comm (h : RealRoots f e r) (φ) :
    hankel f e φ * comp f e = (comp f e)ᵀ * hankel f e φ := by
  have h1 : (hankel f e φ * comp f e).IsSymm := by
    rw [h.hankel_mul]; ext i j; simp [add_comm]
  rw [← h1.eq, transpose_mul, (hankel_isSymm φ).eq]

theorem comp_pow_zero (n : ℕ) (hn : n ≤ e) (i : Fin (e + 1)) :
    ((comp f e) ^ n) i 0 = if (i : ℕ) = n then 1 else 0 := by
  induction n generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; simp only [Fin.ext_iff, Fin.val_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single ⟨n, by omega⟩]
    · rw [ih (by omega)]; simp [comp, show n < e by omega]
    · intro b _ hb
      rw [ih (by omega), ite_eq_right fun h => hb (Fin.ext h), mul_zero]
    · simp

/-- The coefficient functional: the top coordinate of the first column. -/
def topCoeff (e : ℕ) : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ →+ ℤ where
  toFun A := A (Fin.last e) 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isUnit_det_hankel_topCoeff : IsUnit (hankel f e (topCoeff e)).det := by
  have h1 : ((hankel f e (topCoeff e)).submatrix id Fin.revPerm).det = 1 := by
    rw [det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      have : (i : ℕ) + (e + 1 - (i + 1)) = e := by omega
      simp only [hankel, submatrix_apply, of_apply, id, Fin.revPerm_apply, Fin.val_rev, this]
      change ((comp f e) ^ e) (Fin.last e) 0 = 1
      rw [comp_pow_zero _ le_rfl]; simp
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      simp only [hankel, submatrix_apply, of_apply, id, Fin.revPerm_apply, Fin.val_rev]
      change ((comp f e) ^ _) (Fin.last e) 0 = 0
      rw [comp_pow_zero _ (by omega), ite_eq_right]
      simp; omega
  rw [Matrix.det_permute'] at h1
  exact IsUnit.of_mul_eq_one_right _ h1

/-- Adding a large even multiple of the trace form. -/
def bigForm (f : ℤ[X]) (e : ℕ) (k : ℕ) : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ :=
  hankel f e (topCoeff e + (2 * k) • Matrix.traceAddMonoidHom (Fin (e + 1)) ℤ)

theorem bigForm_eq (k : ℕ) : bigForm f e k = hankel f e (topCoeff e) +
    (2 * (k : ℤ)) • hankel f e (Matrix.traceAddMonoidHom (Fin (e + 1)) ℤ) := by
  ext i j; simp [bigForm, hankel]

theorem odd_det_bigForm (k : ℕ) : Odd (bigForm f e k).det := by
  have h : ((bigForm f e k).det : ZMod 2) = ((hankel f e (topCoeff e)).det : ZMod 2) := by
    have key : ∀ A : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ,
        ((A.det : ℤ) : ZMod 2) = (A.map (Int.cast : ℤ → ZMod 2)).det := fun A =>
      (Int.castRingHom (ZMod 2)).map_det A
    rw [key, key]
    congr 1
    ext i j
    rw [bigForm_eq]
    have : (2 : ZMod 2) = 0 := rfl
    simp [-zsmul_eq_mul, Matrix.smul_apply, this]
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even, h]
  rcases Int.isUnit_iff.1 (isUnit_det_hankel_topCoeff (f := f) (e := e)) with h | h <;>
    rw [h] <;> decide

theorem RealRoots.exists_pos (h : RealRoots f e r) : ∃ k : ℕ, ∀ x : Fin (e + 1) → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ ((bigForm f e k).map (Int.cast : ℤ → ℝ)) *ᵥ x := by
  set V := vandermonde r
  have hd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_vand h)
  set H := (hankel f e (topCoeff e)).map (Int.cast : ℤ → ℝ)
  set H' := (V⁻¹)ᵀ * H * V⁻¹ with hH'
  have hHV : H = Vᵀ * H' * V := by
    have h1 : V⁻¹ * V = 1 := nonsing_inv_mul _ hd
    have h2 : Vᵀ * (V⁻¹)ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    rw [hH', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hT : (hankel f e (Matrix.traceAddMonoidHom (Fin (e + 1)) ℤ)).map (Int.cast : ℤ → ℝ) =
      Vᵀ * V := by
    ext i j
    simp only [hankel, map_apply, of_apply, traceAddMonoidHom_apply, h.trace_pow, Matrix.mul_apply,
      transpose_apply, V, vandermonde_apply]
    simp only [pow_add]
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ i, ∑ j, |H' i j|)
  refine ⟨k, fun x hx => ?_⟩
  have hbig : (bigForm f e k).map (Int.cast : ℤ → ℝ) = Vᵀ * (H' + (2 * (k : ℝ)) • 1) * V := by
    rw [Matrix.mul_add, Matrix.add_mul, ← hHV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← hT, bigForm_eq]
    ext i j; simp [H, -zsmul_eq_mul, Matrix.smul_apply]
  set y := V *ᵥ x with hy
  have hy0 : y ≠ 0 := fun h0 => hx (by
    have := congrArg (V⁻¹ *ᵥ ·) h0
    simpa [hy, mulVec_mulVec, nonsing_inv_mul _ hd] using this)
  have hyy : 0 < ∑ i, y i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
      have : y i ≠ 0 := hi
      positivity⟩
  have e1 : x ⬝ᵥ ((bigForm f e k).map (Int.cast : ℤ → ℝ)) *ᵥ x =
      ∑ i, ∑ j, y i * H' i j * y j + 2 * k * ∑ i, y i ^ 2 := by
    rw [hbig, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hy,
      Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    simp only [dotProduct, mulVec, Finset.mul_sum, smul_eq_mul, mul_assoc, pow_two]
  have e2 : -(∑ i, ∑ j, |H' i j|) * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, y i * H' i j * y j := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : ∀ i, y i ^ 2 ≤ ∑ i, y i ^ 2 := fun i =>
      Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : |y i * y j| ≤ ∑ i, y i ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [hle i, hle j, sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
    have h2 : |y i * H' i j * y j| ≤ |H' i j| * ∑ i, y i ^ 2 := by
      rw [show y i * H' i j * y j = H' i j * (y i * y j) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith [neg_abs_le (y i * H' i j * y j)]
  rw [e1]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- **The model.** For every root of `f` there are a symmetric unimodular integer matrix `Γ` of
order `4 deg f`, rationally a sum of squares, and an integer matrix `A` self-adjoint for `Γ` for
which the root has a four-dimensional eigenspace. -/
theorem RealRoots.exists_model (h : RealRoots f e r) (j₀ : Fin (e + 1)) :
    ∃ (Γ Γ' A W : Matrix (Four (Fin (e + 1))) (Four (Fin (e + 1))) ℤ) (k : ℤ)
      (E : Submodule ℝ (Four (Fin (e + 1)) → ℝ)),
      Γ.IsSymm ∧ Γ * Γ' = 1 ∧ (Γ * A).IsSymm ∧ k ≠ 0 ∧ Wᵀ * Γ * W = k ^ 2 • 1 ∧
      Module.finrank ℝ E = 4 ∧ ∀ x ∈ E, A.map (Int.cast : ℤ → ℝ) *ᵥ x = r j₀ • x := by
  obtain ⟨K, hK⟩ := h.exists_pos
  set S := bigForm f e K with hS
  set C := comp f e with hC
  have hSs : S.IsSymm := hankel_isSymm _
  have hSC : S * C = Cᵀ * S := h.hankel_comm _
  have hodd : Odd S.det.natAbs := Int.natAbs_odd.2 (odd_det_bigForm K)
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq _ hodd
  obtain ⟨c, hc⟩ := Int.natAbs_dvd.1 hab
  let F := c • S.adjugate
  have hn : a ^ 2 + b ^ 2 + 1 ≠ 0 := by positivity
  have hFS : F * S = (a ^ 2 + b ^ 2 + 1) • (1 : Matrix _ _ ℤ) := by
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, hc, mul_comm]
  have hSF : S * F = (a ^ 2 + b ^ 2 + 1) • (1 : Matrix _ _ ℤ) := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, hc, mul_comm]
  have hFs : F.IsSymm := by
    change (c • S.adjugate)ᵀ = _
    rw [transpose_smul, adjugate_transpose, hSs.eq]
  clear_value F
  have hCF : C * F = F * Cᵀ := by
    have h1 : F * (S * C) * F = F * (Cᵀ * S) * F := by rw [hSC]
    rw [← Matrix.mul_assoc, hFS, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ S, hSF, Matrix.mul_smul, Matrix.mul_one] at h1
    exact smul_right_injective _ hn h1
  obtain ⟨W, k, hk, hW⟩ := exists_frame (E := F) (a := a) (b := b) hSs (fun x hx => by
    have h1 := hK (fun i => (x i : ℝ)) (fun h0 => hx (funext fun i => by
      have := congrFun h0 i
      simpa using this))
    simp only [dotProduct, mulVec, map_apply] at h1 ⊢
    exact_mod_cast h1) hFS
  -- eigenvectors
  let ν : Fin (e + 1) → ℝ := fun i => r j₀ ^ (i : ℕ)
  have hν0 : ν ≠ 0 := fun h0 => by simpa [ν] using congrFun h0 0
  have hν : (Cᵀ).map (Int.cast : ℤ → ℝ) *ᵥ ν = r j₀ • ν := by
    funext i
    have := congrFun (congrFun h.vand_mul j₀) i
    rw [diagonal_mul, Matrix.mul_apply] at this
    simpa [mulVec, dotProduct, ν, mul_comm] using this
  let μ := F.map (Int.cast : ℤ → ℝ) *ᵥ ν
  have hmul : ∀ A B : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ, (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have hμ : C.map (Int.cast : ℤ → ℝ) *ᵥ μ = r j₀ • μ := by
    rw [mulVec_mulVec, ← hmul, hCF, hmul, ← mulVec_mulVec, hν, mulVec_smul]
  have hμ0 : μ ≠ 0 := fun h0 => hν0 (by
    have h1 : S.map (Int.cast : ℤ → ℝ) *ᵥ μ = ((a ^ 2 + b ^ 2 + 1 : ℤ) : ℝ) • ν := by
      rw [mulVec_mulVec, ← hmul, hSF]
      have : ((a ^ 2 + b ^ 2 + 1) • (1 : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ)).map
          (Int.cast : ℤ → ℝ) = ((a ^ 2 + b ^ 2 + 1 : ℤ) : ℝ) • 1 := by
        generalize a ^ 2 + b ^ 2 + 1 = n
        ext i j
        rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
        split_ifs <;> simp
      rw [this, smul_mulVec, one_mulVec]
    rw [h0, mulVec_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hn))
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Four (Fin (e + 1)) → ℝ) :=
    { toFun := fun t => Sum.elim (Sum.elim (t 0 • ν) (t 1 • ν)) (Sum.elim (t 2 • μ) (t 3 • μ))
      map_add' := fun s t => by ext ((i | i) | (i | i)) <;> simp <;> ring
      map_smul' := fun s t => by ext ((i | i) | (i | i)) <;> simp <;> ring }
  have hLapp : ∀ t, L t =
    Sum.elim (Sum.elim (t 0 • ν) (t 1 • ν)) (Sum.elim (t 2 • μ) (t 3 • μ)) := fun t => rfl
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    rw [hLapp] at ht
    have h0 : t 0 • ν = 0 := funext fun i => congrFun ht (Sum.inl (Sum.inl i))
    have h1 : t 1 • ν = 0 := funext fun i => congrFun ht (Sum.inl (Sum.inr i))
    have h2 : t 2 • μ = 0 := funext fun i => congrFun ht (Sum.inr (Sum.inl i))
    have h3 : t 3 • μ = 0 := funext fun i => congrFun ht (Sum.inr (Sum.inr i))
    funext i
    fin_cases i
    · exact (smul_eq_zero.1 h0).resolve_right hν0
    · exact (smul_eq_zero.1 h1).resolve_right hν0
    · exact (smul_eq_zero.1 h2).resolve_right hμ0
    · exact (smul_eq_zero.1 h3).resolve_right hμ0
  refine ⟨gram S F a b, gramInv S F a b, oper C, W, k, LinearMap.range L, gram_isSymm hSs hFs a b,
    gram_mul_gramInv hFS hSF, gram_mul_oper_isSymm hSs hSC hCF hFs a b, hk, hW, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hLinj]; simp
  · rintro _ ⟨t, rfl⟩
    rw [hLapp, oper, fromBlocks_map, fromBlocks_mulVec, fromBlocks_map, fromBlocks_map]
    simp only [Matrix.map_zero _ Int.cast_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_smul, hν, hμ]
    ext ((i | i) | (i | i)) <;> simp <;> ring

end BukhGraphMultiplicity
