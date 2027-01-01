import Conjectures.InnerAutomorphismsNotClosed.Elementary
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Homomorphisms and normal subgroups of the matrix groups

* `mid : Γ(R) → SL₃(R)` is the middle block, `emb : SL₃(R) → Γ(R)` the embedding as a group of block
  diagonal matrices, and `gmap` the homomorphism that is given by a ring homomorphism.
* `eq_top_of_xg_mem`: a normal subgroup of `Γ(R)` that contains `x₁₂(1)` is equal to `Γ(R)`, for
  Euclidean domains `R`.
* `sl3_eq_top_of_mem`, `sl3_perfect`: the consequences for `SL₃(R)`.
-/

namespace InnerAutomorphismsNotClosed

open Matrix Polynomial

section Ring

variable {R S : Type} [CommRing R] [CommRing S]

/-- The middle block `g` of the matrix `(1 φ c; 0 g v; 0 0 1)`. -/
def mid : Gam R →* SL3 R where
  toFun A := ⟨Matrix.of fun i j => A.1 i.succ.castSucc j.succ.castSucc, by
    have h := A.1.2
    have h1 := A.2.1
    have h2 := A.2.2
    have e : ∀ i j, (A.1 : Matrix (Fin 5) (Fin 5) R) i j = A.1.1 i j := fun _ _ => rfl
    have h40 := h2 0
    have h41 := h2 1
    have h42 := h2 2
    have h43 := h2 3
    have h44 := h2 4
    have h00 := h1 0
    have h10 := h1 1
    have h20 := h1 2
    have h30 := h1 3
    simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at h40 h41 h42 h43 h44 h00 h10 h20 h30
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_five] at h
    simp only [h00, h10, h20, h30, h40, mul_zero, zero_mul, add_zero] at h
    rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four] at h
    simp only [Matrix.submatrix_apply, show ((0 : Fin 5).succAbove (3 : Fin 4)) = 4 from rfl,
      show (0 : Fin 4).succ = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
      show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl,
      h41, h42, h43, h44, mul_zero, zero_mul, zero_add] at h
    rw [Matrix.submatrix_submatrix] at h
    have h5 : (Matrix.of fun i j : Fin 3 => A.1 i.succ.castSucc j.succ.castSucc) =
        (A.1 : Matrix (Fin 5) (Fin 5) R).submatrix (Fin.succAbove 0 ∘ Fin.succAbove 3)
          (Fin.succ ∘ Fin.succAbove 3) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h5]
    simpa [show ((-1 : R) ^ 6) = 1 by norm_num, pow_add] using h⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' A B := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    change ∑ k, A.1.1 i.succ.castSucc k * B.1.1 k j.succ.castSucc =
      ∑ k : Fin 3, A.1.1 i.succ.castSucc k.succ.castSucc * B.1.1 k.succ.castSucc j.succ.castSucc
    rw [Fin.sum_univ_five, Fin.sum_univ_three]
    have h2 : A.1.1 i.succ.castSucc 0 = 0 := by
      refine (A.2.1 _).trans ?_; fin_cases i <;> rfl
    have h3 : B.1.1 4 j.succ.castSucc = 0 := by
      refine (B.2.2 _).trans ?_; fin_cases j <;> rfl
    rw [h2, h3, zero_mul, mul_zero, zero_add, add_zero]
    rfl

/-- The matrix with middle block `g`, `φ = 0`, `v = 0` and `c = 0`. -/
def embMat (g : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, 0, 0, 0;
     0, g 0 0, g 0 1, g 0 2, 0;
     0, g 1 0, g 1 1, g 1 2, 0;
     0, g 2 0, g 2 1, g 2 2, 0;
     0, 0, 0, 0, 1]

theorem det_embMat (g : Matrix (Fin 3) (Fin 3) R) : (embMat g).det = g.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  have h0 : embMat g 0 0 = 1 := rfl
  have h1 : embMat g 1 0 = 0 := rfl
  have h2 : embMat g 2 0 = 0 := rfl
  have h3 : embMat g 3 0 = 0 := rfl
  have h4 : embMat g 4 0 = 0 := rfl
  simp only [h0, h1, h2, h3, h4, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have k0 : (embMat g).submatrix (Fin.succAbove 0) Fin.succ 3 0 = 0 := rfl
  have k1 : (embMat g).submatrix (Fin.succAbove 0) Fin.succ 3 1 = 0 := rfl
  have k2 : (embMat g).submatrix (Fin.succAbove 0) Fin.succ 3 2 = 0 := rfl
  have k3 : (embMat g).submatrix (Fin.succAbove 0) Fin.succ 3 3 = 1 := rfl
  simp only [k0, k1, k2, k3, mul_zero, zero_mul, zero_add]
  have h5 : ((embMat g).submatrix (Fin.succAbove 0) Fin.succ).submatrix (Fin.succAbove 3)
      (Fin.succAbove 3) = g := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h5]
  simp [show ((-1 : R) ^ 6) = 1 by norm_num, ← two_mul]

theorem embMat_mul (g h : Matrix (Fin 3) (Fin 3) R) : embMat (g * h) = embMat g * embMat h := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp only [embMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one]

/-- The embedding of `SL₃(R)` into `Γ(R)`. -/
def emb : SL3 R →* Gam R where
  toFun g := ⟨⟨embMat g, (det_embMat _).trans g.2⟩,
    fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  map_one' := by
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
    change embMat _ i j = (1 : Matrix (Fin 5) (Fin 5) R) i j
    fin_cases i <;> fin_cases j <;> simp [embMat]
  map_mul' g h := Subtype.ext (Subtype.ext (embMat_mul g.1 h.1))

theorem mid_emb (g : SL3 R) : mid (emb g) = g := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change embMat g.1 i.succ.castSucc j.succ.castSucc = g.1 i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The elementary matrices as elements of `Γ(R)`. -/
def xg (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 0) (a : R) : Gam R := ⟨xm i j a, xm_mem_Gam hi hj a⟩

/-- Change of rings. -/
def gmap (f : R →+* S) : Gam R →* Gam S :=
  ((SpecialLinearGroup.map f).comp (Gam R).subtype).codRestrict (Gam S) fun A =>
    ⟨fun i => by
      change f (A.1 i 0) = _
      rw [A.2.1, apply_ite f, map_one, map_zero], fun j => by
      change f (A.1 4 j) = _
      rw [A.2.2, apply_ite f, map_one, map_zero]⟩

theorem gmap_apply (f : R →+* S) (A : Gam R) (i j : Fin 5) : (gmap f A).1 i j = f (A.1 i j) := rfl

end Ring

section Euclid

variable {R : Type} [EuclideanDomain R]

/-- **Lemma 2(b)**, for every Euclidean domain: the normal closure of `x₁₂(1)` in `Γ(R)` is
`Γ(R)`. -/
theorem eq_top_of_xg_mem {M : Subgroup (Gam R)} [hM : M.Normal]
    (h : xg 1 2 (by decide) (by decide) 1 ∈ M) : M = ⊤ := by
  let P : Fin 5 → Fin 5 → Prop := fun i j => ∀ a : R, ∀ hi hj, xg i j hi hj a ∈ M
  have comm : ∀ {i j k : Fin 5} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : i ≠ 4) (hj : j ≠ 0)
      (hj4 : j ≠ 4) (hk : k ≠ 0) (a b : R), xg i j hi hj a * xg j k hj4 hk b * (xg i j hi hj a)⁻¹ *
        (xg j k hj4 hk b)⁻¹ = xg i k hi hk (a * b) := fun hij hjk hik _ _ _ _ a b =>
    Subtype.ext (xm_comm hij hjk hik a b)
  have right : ∀ {i j k : Fin 5}, P i j → i ≠ j → j ≠ k → i ≠ k → j ≠ 0 → j ≠ 4 → P i k := by
    intro i j k hP hij hjk hik hj hj4 a hi hk
    have := comm hij hjk hik hi hj hj4 hk a 1
    rw [mul_one] at this
    rw [← this, mul_assoc, mul_assoc, ← mul_assoc (xg j k hj4 hk 1)]
    exact mul_mem (hP _ _ _) (hM.conj_mem _ (inv_mem (hP _ _ _)) _)
  have left : ∀ {i j k : Fin 5}, P i j → i ≠ j → k ≠ i → k ≠ j → i ≠ 0 → i ≠ 4 → P k j := by
    intro i j k hP hij hki hkj hi hi4 a hk hj
    have := comm hki hij hkj hk hi hi4 hj 1 a
    rw [one_mul] at this
    rw [← this]
    exact mul_mem (hM.conj_mem _ (hP _ _ _) _) (inv_mem (hP _ _ _))
  have h13 : P 1 3 := by
    intro a hi hj
    have := comm (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) 1 a
    rw [one_mul] at this
    rw [← this, mul_assoc, mul_assoc, ← mul_assoc (xg 2 3 _ _ a)]
    exact mul_mem h (hM.conj_mem _ (inv_mem h) _)
  have h12 : P 1 2 := right h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : P 2 3 := left h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32 : P 3 2 := left h12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : P 2 1 := right h23 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 : P 3 1 := right h32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 : P 0 3 := left h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 : P 0 2 := left h12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h01 : P 0 1 := left h21 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14 : P 1 4 := right h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 : P 2 4 := right h23 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : P 3 4 := right h32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h04 : P 0 4 := right h03 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hall : ∀ i j : Fin 5, i ≠ 4 → j ≠ 0 → i ≠ j → P i j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim | exact (hi rfl).elim | exact (hj rfl).elim | assumption
  have hle : Elem R ≤ M.map (Gam R).subtype := by
    rw [Elem, Subgroup.closure_le]
    rintro _ ⟨i, j, a, hi, hj, hij, rfl⟩
    exact ⟨_, hall i j hi hj hij a hi hj, rfl⟩
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have hg : g.1 ∈ Elem R := by rw [← gam_eq_elem]; exact g.2
  obtain ⟨g', hg', e⟩ := hle hg
  have e' : g' = g := Subtype.ext e
  rwa [← e']

/-- The element `x₁₂(1)` of `SL₃(R)`. -/
def x3 : SL3 R := mid (xg 1 2 (by decide) (by decide) 1)

theorem sl3_eq_top_of_mem {M : Subgroup (SL3 R)} [M.Normal] (h : x3 ∈ M) : M = ⊤ := by
  have h1 : M.comap mid = ⊤ := eq_top_of_xg_mem h
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have h2 : emb g ∈ M.comap mid := h1 ▸ Subgroup.mem_top _
  rwa [Subgroup.mem_comap, mid_emb] at h2

/-- The group `SL₃(R)` is perfect. -/
theorem sl3_perfect : commutator (SL3 R) = ⊤ := by
  refine sl3_eq_top_of_mem ?_
  have h1 : xg 1 3 (by decide) (by decide) (1 : R) * xg 3 2 (by decide) (by decide) 1 *
      (xg 1 3 (by decide) (by decide) 1)⁻¹ * (xg 3 2 (by decide) (by decide) 1)⁻¹ =
      xg 1 2 (by decide) (by decide) 1 := Subtype.ext (by
    have := xm_comm (i := 1) (j := 3) (k := 2) (by decide) (by decide) (by decide) (1 : R) 1
    rw [mul_one] at this
    exact this)
  rw [x3, ← h1, map_mul, map_mul, map_mul, map_inv, map_inv, ← commutatorElement_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Euclid

end InnerAutomorphismsNotClosed
