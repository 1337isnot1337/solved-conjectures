import Conjectures.BoundedDegreeComplementRigidity.Chain
import Conjectures.WangYangFussNarayanaMatrix
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Balancing the diagonals

`proj U` is the matrix of the orthogonal projection of `ℂ^V` onto `U`.  `exists_balance` is
Lemma 11: a diagonal scaling makes the diagonal entries of the projection almost constant, if no
coordinate subspace contains too much of `U`.
The text minimizes a regularized function; here an almost minimal point of the function itself is
compared with its neighbours along each coordinate.
-/

open Finset Module Matrix
open scoped ComplexOrder

namespace BoundedDegreeComplementRigidity

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Orthogonal projections as matrices -/

/-- `P` is the matrix of the orthogonal projection onto `U`. -/
structure IsProj (P : Matrix V V ℂ) (U : Submodule ℂ (V → ℂ)) : Prop where
  herm : Pᴴ = P
  mem : ∀ x, P *ᵥ x ∈ U
  fix : ∀ x ∈ U, P *ᵥ x = x

theorem IsProj.mul_of_le {P P' : Matrix V V ℂ} {U U' : Submodule ℂ (V → ℂ)} (h : IsProj P U)
    (h' : IsProj P' U') (hU : U ≤ U') : P' * P = P ∧ P * P' = P := by
  have h1 : P' * P = P := by
    ext i j
    have h2 := h'.fix _ (hU (h.mem (Pi.single j 1)))
    have h3 := congrFun h2 i
    rwa [mulVec_mulVec, mulVec_single_one, mulVec_single_one] at h3
  refine ⟨h1, ?_⟩
  have := congrArg conjTranspose h1
  rwa [conjTranspose_mul, h.herm, h'.herm] at this

theorem IsProj.unique {P P' : Matrix V V ℂ} {U : Submodule ℂ (V → ℂ)} (h : IsProj P U)
    (h' : IsProj P' U) : P = P' :=
  (h.mul_of_le h' le_rfl).1.symm.trans (h'.mul_of_le h le_rfl).2

theorem isUnit_gram {r : ℕ} {A : Matrix V (Fin r) ℂ} (hA : Function.Injective A.mulVec) :
    IsUnit (Aᴴ * A).det :=
  isUnit_iff_ne_zero.2 (Matrix.PosDef.conjTranspose_mul_self A hA).det_pos.ne'

theorem isProj_of_basis {r : ℕ} {A : Matrix V (Fin r) ℂ} (hA : Function.Injective A.mulVec)
    {U : Submodule ℂ (V → ℂ)} (hU : LinearMap.range A.mulVecLin = U) :
    IsProj (A * (Aᴴ * A)⁻¹ * Aᴴ) U := by
  have hG := isUnit_gram hA
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [← hU, Matrix.mul_assoc, ← mulVec_mulVec]
    exact ⟨_, rfl⟩
  · rw [← hU] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hG,
      Matrix.mul_one]

theorem exists_basis (U : Submodule ℂ (V → ℂ)) : ∃ A : Matrix V (Fin (finrank ℂ U)) ℂ,
    Function.Injective A.mulVec ∧ LinearMap.range A.mulVecLin = U := by
  let b := Module.finBasis ℂ U
  have h1 : ∀ c, (Matrix.of fun i j => (b j).1 i) *ᵥ c = (∑ j, c j • b j : U).1 := by
    intro c; funext i
    simp only [mulVec, dotProduct, of_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨Matrix.of fun i j => (b j).1 i, fun c c' h => ?_, le_antisymm ?_ fun x hx => ?_⟩
  · rw [h1, h1] at h
    have h2 := congrArg b.equivFun (Subtype.ext h)
    rwa [← b.equivFun_symm_apply, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] at h2
  · rintro _ ⟨c, rfl⟩
    rw [mulVecLin_apply, h1]; exact Subtype.property _
  · refine ⟨b.equivFun ⟨x, hx⟩, ?_⟩
    rw [mulVecLin_apply, h1, ← b.equivFun_symm_apply, LinearEquiv.symm_apply_apply]

theorem exists_isProj (U : Submodule ℂ (V → ℂ)) : ∃ P, IsProj P U := by
  obtain ⟨A, h1, h2⟩ := exists_basis U
  exact ⟨_, isProj_of_basis h1 h2⟩

/-- The matrix of the orthogonal projection onto `U`. -/
noncomputable def proj (U : Submodule ℂ (V → ℂ)) : Matrix V V ℂ := (exists_isProj U).choose

theorem isProj_proj (U : Submodule ℂ (V → ℂ)) : IsProj (proj U) U := (exists_isProj U).choose_spec

/-- The diagonal entries of the projection. -/
noncomputable def dia (U : Submodule ℂ (V → ℂ)) (i : V) : ℝ := (proj U i i).re

theorem proj_sum {U U' : Submodule ℂ (V → ℂ)} (h : U ≤ U') (i l : V) :
    ∑ x, star (proj U x i) * proj U' x l = proj U i l := by
  have h1 := ((isProj_proj U).mul_of_le (isProj_proj U') h).2
  have h2 := congrFun (congrFun h1 i) l
  rw [← h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact congrFun (congrFun (isProj_proj U).herm i) x

theorem proj_sum' {U U' : Submodule ℂ (V → ℂ)} (h : U ≤ U') (i l : V) :
    ∑ x, star (proj U' x i) * proj U x l = proj U i l := by
  have h1 := ((isProj_proj U).mul_of_le (isProj_proj U') h).1
  have h2 := congrFun (congrFun h1 i) l
  rw [← h2, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact congrFun (congrFun (isProj_proj U').herm i) x

theorem star_proj (U : Submodule ℂ (V → ℂ)) (i l : V) : star (proj U i l) = proj U l i :=
  congrFun (congrFun (isProj_proj U).herm l) i

theorem coe_dia (U : Submodule ℂ (V → ℂ)) (i : V) : ((dia U i : ℝ) : ℂ) = proj U i i :=
  Complex.conj_eq_iff_re.1 (star_proj U i i)

theorem dia_eq_sum (U : Submodule ℂ (V → ℂ)) (i : V) : dia U i = ∑ x, ‖proj U x i‖ ^ 2 := by
  have h := proj_sum (le_refl U) i i
  rw [← coe_dia] at h
  have h2 : ∑ x, star (proj U x i) * proj U x i = ((∑ x, ‖proj U x i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' _
  rw [h2] at h
  exact_mod_cast h.symm

theorem dia_nonneg (U : Submodule ℂ (V → ℂ)) (i : V) : 0 ≤ dia U i := by
  rw [dia_eq_sum]; exact Finset.sum_nonneg fun _ _ => by positivity

theorem dia_mono {U U' : Submodule ℂ (V → ℂ)} (h : U ≤ U') (i : V) : dia U i ≤ dia U' i := by
  -- `P' - P` is again a projection
  have h1 : ∑ x, star ((proj U' - proj U) x i) * (proj U' - proj U) x i =
      proj U' i i - proj U i i := by
    simp only [Matrix.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [proj_sum le_rfl, proj_sum le_rfl, proj_sum h, proj_sum' h]; ring
  have h2 : ∑ x, star ((proj U' - proj U) x i) * (proj U' - proj U) x i =
      ((∑ x, ‖(proj U' - proj U) x i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' _
  rw [h2, ← coe_dia, ← coe_dia] at h1
  have h3 : ∑ x, ‖(proj U' - proj U) x i‖ ^ 2 = dia U' i - dia U i := by exact_mod_cast h1
  have h4 : 0 ≤ ∑ x, ‖(proj U' - proj U) x i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem proj_top : proj (⊤ : Submodule ℂ (V → ℂ)) = 1 :=
  (isProj_proj _).unique ⟨conjTranspose_one, fun _ => trivial, fun x _ => one_mulVec x⟩

theorem dia_le_one (U : Submodule ℂ (V → ℂ)) (i : V) : dia U i ≤ 1 := by
  refine (dia_mono le_top i).trans ?_
  rw [dia, proj_top]; simp

theorem proj_eq_zero {U : Submodule ℂ (V → ℂ)} {T : Finset V} (h : U ≤ Csub ℂ T) {i : V}
    (hi : i ∉ T) (l : V) : proj U i l = 0 := by
  have h1 := h ((isProj_proj U).mem (Pi.single l 1)) i hi
  rwa [mulVec_single_one] at h1

/-- The trace of the projection is the dimension. -/
theorem sum_dia (U : Submodule ℂ (V → ℂ)) : ∑ i, dia U i = finrank ℂ U := by
  obtain ⟨A, h1, h2⟩ := exists_basis U
  have h3 : ((∑ i, dia U i : ℝ) : ℂ) = finrank ℂ U := by
    push_cast
    simp only [coe_dia]
    change trace (proj U) = _
    rw [(isProj_proj U).unique (isProj_of_basis h1 h2), Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_gram h1), trace_one, Fintype.card_fin]
  exact_mod_cast h3

/-! ## A lower bound for a Gram determinant -/

/-- A term of the Cauchy-Binet formula. -/
theorem le_det_gram {r : ℕ} (A : Matrix V (Fin r) ℂ) {I : Finset V} (hI : #I = r)
    (hli : LinearIndependent ℂ fun i : I => A i) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : V → ℝ, (∀ i, 0 ≤ d i) →
      c * ∏ i ∈ I, d i ≤ ‖(Aᴴ * diagonal (fun i => (d i : ℂ)) * A).det‖ := by
  let e := Fintype.equivFin V
  let A' : Matrix (Fin (Fintype.card V)) (Fin r) ℂ := A.submatrix e.symm id
  let I' : Finset (Fin (Fintype.card V)) := I.map e.toEmbedding
  have hI' : #I' = r := by rw [card_map, hI]
  let M := A'.submatrix (I'.orderEmbOfFin hI') id
  have hmem : ∀ x, e.symm (I'.orderEmbOfFin hI' x) ∈ I := fun x => by
    have := Finset.orderEmbOfFin_mem I' hI' x
    obtain ⟨i, hi, h⟩ := mem_map.1 this
    rw [← h]; simpa using hi
  have hM : M.det ≠ 0 := by
    have h1 : LinearIndependent ℂ M.row := by
      have := hli.comp (fun x : Fin r => (⟨_, hmem x⟩ : I)) fun x y h => by
        simpa using congrArg Subtype.val h
      exact this
    exact ((Matrix.isUnit_iff_isUnit_det M).1
      (Matrix.linearIndependent_row_iff_isUnit.1 h1)).ne_zero
  refine ⟨‖M.det‖ ^ 2, by positivity, fun d hd => ?_⟩
  have h1 : Aᴴ * diagonal (fun i => (d i : ℂ)) * A =
      A'ᴴ * (diagonal (fun x => (d (e.symm x) : ℂ)) * A') := by
    rw [Matrix.mul_assoc]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun i => by simp [A', diagonal_mul]
  have h2 : ∀ s ∈ (univ : Finset (Fin (Fintype.card V))).powersetCard r,
      (if hs : #s = r then (A'ᴴ.submatrix id (s.orderEmbOfFin hs)).det *
        ((diagonal (fun x => (d (e.symm x) : ℂ)) * A').submatrix (s.orderEmbOfFin hs) id).det
        else 0) = ((if hs : #s = r then ‖(A'.submatrix (s.orderEmbOfFin hs) id).det‖ ^ 2 *
          ∏ x ∈ s, d (e.symm x) else 0 : ℝ) : ℂ) := by
    intro s hs
    have hs' := (mem_powersetCard.1 hs).2
    rw [dite_eq_left hs', dite_eq_left hs']
    have h3 : (diagonal (fun x => (d (e.symm x) : ℂ)) * A').submatrix (s.orderEmbOfFin hs') id =
        diagonal (fun x => (d (e.symm (s.orderEmbOfFin hs' x)) : ℂ)) *
          A'.submatrix (s.orderEmbOfFin hs') id := by
      ext a b; simp [diagonal_mul]
    have h4 : (A'ᴴ.submatrix id (s.orderEmbOfFin hs')).det =
        star (A'.submatrix (s.orderEmbOfFin hs') id).det := by
      rw [← det_conjTranspose]; rfl
    have h5 : ∏ x ∈ s, d (e.symm x) = ∏ x, d (e.symm (s.orderEmbOfFin hs' x)) := by
      rw [← Finset.prod_coe_sort s]
      exact (Fintype.prod_equiv (s.orderIsoOfFin hs').toEquiv _ _ fun x => rfl).symm
    rw [h3, h4, det_mul, det_diagonal, h5]
    push_cast
    rw [← Complex.conj_mul', Complex.star_def]
    ring
  rw [h1, Conjectures.WangYangFussNarayana.det_mul_cauchyBinet, Finset.sum_congr rfl h2,
    ← Complex.ofReal_sum, Complex.norm_real]
  refine le_trans ?_ (Real.le_norm_self _)
  have h6 := Finset.single_le_sum (f := fun s : Finset (Fin (Fintype.card V)) =>
    if hs : #s = r then ‖(A'.submatrix (s.orderEmbOfFin hs) id).det‖ ^ 2 *
      ∏ x ∈ s, d (e.symm x) else 0) (s := univ.powersetCard r) (fun s _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hd _)
        · exact le_rfl) (a := I') (mem_powersetCard.2 ⟨subset_univ _, hI'⟩)
  refine le_trans (le_of_eq ?_) h6
  rw [dite_eq_left hI', prod_map]
  simp [M]

/-! ## Weights and heavy bases -/

/-- Summation by layers. -/
theorem sum_layers_nonneg (h s : V → ℝ) (n : ℕ) : ∀ (B : Finset V) (m : ℝ), #B = n →
    (∀ i ∈ B, m ≤ s i) → 0 ≤ ∑ i ∈ B, h i → (∀ t, 0 ≤ ∑ i ∈ B with t < s i, h i) →
      0 ≤ ∑ i ∈ B, (s i - m) * h i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B m hB hm h0 ht
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨j, hj, hmin⟩ := exists_min_image B s hne
    have h1 := ih #(B.filter fun i => s j < s i) (by
        rw [← hB]
        exact card_lt_card (filter_ssubset.2 ⟨j, hj, lt_irrefl _⟩)) (B.filter fun i => s j < s i)
      (s j) rfl (fun i hi => (mem_filter.1 hi).2.le) (ht _) fun t => by
        rw [filter_filter]
        have := ht (max (s j) t)
        simpa only [max_lt_iff] using this
    have h2 : ∑ i ∈ B, (s i - s j) * h i = ∑ i ∈ B with s j < s i, (s i - s j) * h i := by
      rw [sum_filter]
      refine sum_congr rfl fun i hi => ?_
      split_ifs with hlt
      · rfl
      · rw [le_antisymm (not_lt.1 hlt) (hmin i hi), sub_self, zero_mul]
    have h3 : ∑ i ∈ B, (s i - m) * h i = ∑ i ∈ B, (s i - s j) * h i + (s j - m) * ∑ i ∈ B, h i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3, h2]
    exact add_nonneg h1 (mul_nonneg (sub_nonneg.2 (hm j hj)) h0)

/-- The greedy basis for the weight `s`. -/
theorem exists_greedy {E : Type*} [AddCommGroup E] [Module ℂ E] (a : V → E) (s : V → ℝ)
    (B : Finset V) : ∃ I ⊆ B, LinearIndependent ℂ (fun i : I => a i) ∧
      ∀ i ∈ B, a i ∈ Submodule.span ℂ (a '' {j | j ∈ I ∧ s i ≤ s j}) := by
  induction B using Finset.induction_on_min_value s with
  | empty => exact ⟨∅, subset_rfl, linearIndependent_empty_type, by simp⟩
  | insert x B hx hmin ih =>
    obtain ⟨I, hIB, hli, hsp⟩ := ih
    have hxI : x ∉ I := fun h => hx (hIB h)
    have himg : (a '' {j | j ∈ I ∧ s x ≤ s j}) = Set.range fun i : I => a i := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj.1⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, ⟨j.2, hmin _ (hIB j.2)⟩, rfl⟩
    by_cases h : a x ∈ Submodule.span ℂ (Set.range fun i : I => a i)
    · refine ⟨I, hIB.trans (subset_insert _ _), hli, fun i hi => ?_⟩
      rcases mem_insert.1 hi with rfl | hi
      · rwa [himg]
      · exact hsp i hi
    · refine ⟨insert x I, insert_subset_insert _ hIB, ?_, fun i hi => ?_⟩
      · have h1 : LinearIndepOn ℂ a (I : Set V) := hli
        have h2 : LinearIndepOn ℂ a (insert x (I : Set V)) := h1.insert (by
          have : a '' (I : Set V) = Set.range fun i : I => a i := by ext y; simp
          rwa [this])
        rw [← coe_insert] at h2
        exact h2
      · rcases mem_insert.1 hi with rfl | hi
        · exact Submodule.subset_span ⟨i, ⟨mem_insert_self _ _, le_rfl⟩, rfl⟩
        · refine Submodule.span_mono (Set.image_mono fun j hj => ?_) (hsp i hi)
          exact ⟨mem_insert_of_mem hj.1, hj.2⟩

/-- If no coordinate subspace contains too much of the column space `U` of `A`, then for all weights
there is a basis among the rows of weight at least the average. -/
theorem exists_heavy {U : Submodule ℂ (V → ℂ)} {r : ℕ} {A : Matrix V (Fin r) ℂ}
    (hU : LinearMap.range A.mulVecLin = U) (hr : finrank ℂ U = r) {B : Finset V}
    (hUB : U ≤ Csub ℂ B) {μ : ℝ} (hdim : (finrank ℂ U : ℝ) = μ * #B)
    (hss : ∀ T ⊆ B, (finrank ℂ (U ⊓ Csub ℂ T : Submodule ℂ (V → ℂ)) : ℝ) ≤ μ * #T) (s : V → ℝ) :
    ∃ I, #I = r ∧ LinearIndependent ℂ (fun i : I => A i) ∧ μ * ∑ i ∈ B, s i ≤ ∑ i ∈ I, s i := by
  obtain ⟨I, hIB, hli, hsp⟩ := exists_greedy (fun i => A i) s B
  -- the number of elements of `I` above a level
  have key : ∀ P : V → Prop, [DecidablePred P] → (∀ i j, P i → s i ≤ s j → P j) →
      μ * #(B.filter P) ≤ #(I.filter P) := by
    intro P _ hP
    have h1 := finrank_le_card_add (U := U) (U' := U ⊓ Csub ℂ (B.filter fun i => ¬ P i))
      (I.filter P) fun x hx h0 => ⟨hx, fun i hi => by
        by_cases hiB : i ∈ B
        · have hPi : P i := by
            by_contra hn
            exact hi (mem_filter.2 ⟨hiB, hn⟩)
          rw [← hU] at hx
          obtain ⟨c, rfl⟩ := hx
          have h2 : Submodule.span ℂ ((fun i => A i) '' {j | j ∈ I ∧ s i ≤ s j}) ≤
              LinearMap.ker ((dotProductBilin ℂ ℂ).flip c) := by
            rw [Submodule.span_le]
            rintro _ ⟨j, hj, rfl⟩
            exact h0 j (mem_filter.2 ⟨hj.1, hP i j hPi hj.2⟩)
          exact h2 (hsp i hiB)
        · exact hUB hx i hiB⟩
    have h2 := hss _ (filter_subset (fun i => ¬ P i) B)
    have h3 : (finrank ℂ U : ℝ) ≤ #(I.filter P) +
        finrank ℂ (U ⊓ Csub ℂ (B.filter fun i => ¬ P i) : Submodule ℂ (V → ℂ)) := by
      exact_mod_cast h1
    have h4 : (#(B.filter P) : ℝ) + #(B.filter fun i => ¬ P i) = #B := by
      exact_mod_cast card_filter_add_card_filter_not (s := B) P
    rw [hdim, ← h4] at h3
    linarith
  have hIr : #I = r := by
    refine le_antisymm ?_ ?_
    · have := hli.fintype_card_le_finrank
      simpa using this
    · have := key (fun _ => True) (fun _ _ _ _ => trivial)
      simp only [filter_true, ← hdim, hr] at this
      exact_mod_cast this
  refine ⟨I, hIr, hli, ?_⟩
  -- summation by layers
  let h : V → ℝ := fun i => (if i ∈ I then 1 else 0) - μ
  have hsum : ∀ P : V → Prop, [DecidablePred P] →
      ∑ i ∈ B.filter P, h i = #(I.filter P) - μ * #(B.filter P) := by
    intro P _
    simp only [h, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole]
    have : (B.filter P).filter (fun i => i ∈ I) = I.filter P := by
      ext i; simp only [mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hIB h.1, h.2⟩, h.1⟩⟩
    rw [this]; ring
  have h0 : ∑ i ∈ B, h i = 0 := by
    have := hsum fun _ => True
    simp only [filter_true] at this
    rw [this, hIr, ← hr, hdim, sub_self]
  rcases B.eq_empty_or_nonempty with rfl | hne
  · have : I = ∅ := subset_empty.1 hIB
    simp [this]
  obtain ⟨j, hj, hmin⟩ := exists_min_image B s hne
  have h1 := sum_layers_nonneg h s _ B (s j) rfl hmin h0.ge fun t => by
    rw [hsum, sub_nonneg]
    exact key _ fun i j hi hij => hi.trans_le hij
  simp only [sub_mul, sum_sub_distrib] at h1
  rw [← mul_sum, h0, mul_zero, sub_zero] at h1
  have h2 : ∑ i ∈ B, s i * h i = ∑ i ∈ I, s i - μ * ∑ i ∈ B, s i := by
    simp only [h, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, mul_sum]
    congr 1
    · congr 1
      ext i; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hIB h, h⟩⟩
    · exact sum_congr rfl fun _ _ => mul_comm _ _
  linarith

/-! ## Lemma 11 -/

/-- The diagonal scaling of `ℂ^V`. -/
def dg (θ : V → ℝ) : (V → ℂ) →ₗ[ℂ] (V → ℂ) := (diagonal fun i => (θ i : ℂ)).mulVecLin

theorem dg_apply (θ : V → ℝ) (x : V → ℂ) (i : V) : dg θ x i = θ i * x i := by
  rw [dg, mulVecLin_apply, mulVec_diagonal]

/-- **Lemma 11.**  Let `U ⊆ ℂ^B` be a subspace of dimension `μ |B|` such that
`dim (U ∩ ℂ^T) ≤ μ |T|` for all `T ⊆ B`.  For every `ε > 0` there is a diagonal matrix with positive
entries `θ` such that all diagonal entries of the orthogonal projection onto the image of `U`
differ from `μ` by at most `ε`. -/
theorem exists_balance {U : Submodule ℂ (V → ℂ)} {B : Finset V} (hUB : U ≤ Csub ℂ B) {μ : ℝ}
    (hdim : (finrank ℂ U : ℝ) = μ * #B)
    (hss : ∀ T ⊆ B, (finrank ℂ (U ⊓ Csub ℂ T : Submodule ℂ (V → ℂ)) : ℝ) ≤ μ * #T) {ε : ℝ}
    (hε : 0 < ε) : ∃ θ : V → ℝ, (∀ i, 0 < θ i) ∧ ∀ i ∈ B, |dia (U.map (dg θ)) i - μ| ≤ ε := by
  obtain ⟨r, hr, A, hA, hAU⟩ : ∃ r, finrank ℂ U = r ∧ ∃ A : Matrix V (Fin r) ℂ,
      Function.Injective A.mulVec ∧ LinearMap.range A.mulVecLin = U := ⟨_, rfl, exists_basis U⟩
  let G : (V → ℝ) → Matrix (Fin r) (Fin r) ℂ := fun s =>
    Aᴴ * diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ)) * A
  let f : (V → ℝ) → ℝ := fun s => ‖(G s).det‖ * Real.exp (-(μ * ∑ i ∈ B, s i))
  -- the function is bounded below by a positive number
  obtain ⟨c, hc, hcf⟩ : ∃ c : ℝ, 0 < c ∧ ∀ s, c ≤ f s := by
    have h1 : ∀ I : Finset V, ∃ c : ℝ, 0 < c ∧ (#I = r → LinearIndependent ℂ (fun i : I => A i) →
        ∀ d : V → ℝ, (∀ i, 0 ≤ d i) →
          c * ∏ i ∈ I, d i ≤ ‖(Aᴴ * diagonal (fun i => (d i : ℂ)) * A).det‖) := by
      intro I
      by_cases h : #I = r ∧ LinearIndependent ℂ (fun i : I => A i)
      · obtain ⟨c, hc, h'⟩ := le_det_gram A h.1 h.2
        exact ⟨c, hc, fun _ _ => h'⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose C hC0 hC using h1
    refine ⟨univ.inf' ⟨∅, mem_univ _⟩ C, (lt_inf'_iff _).2 fun I _ => hC0 I, fun s => ?_⟩
    obtain ⟨I, hI1, hI2, hI3⟩ := exists_heavy hAU hr hUB hdim hss s
    have h2 := hC I hI1 hI2 (fun i => Real.exp (s i)) fun i => (Real.exp_pos _).le
    rw [← Real.exp_sum] at h2
    have h3 : univ.inf' ⟨∅, mem_univ _⟩ C ≤ C I := inf'_le _ (mem_univ I)
    calc _ ≤ C I * 1 := by rw [mul_one]; exact h3
      _ ≤ C I * (Real.exp (∑ i ∈ I, s i) * Real.exp (-(μ * ∑ i ∈ B, s i))) := by
          refine mul_le_mul_of_nonneg_left ?_ (hC0 I).le
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
      _ = C I * Real.exp (∑ i ∈ I, s i) * Real.exp (-(μ * ∑ i ∈ B, s i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  -- an almost minimal point
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * δ ≤ ε :=
    ⟨min (ε / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, by
      have := min_le_left (ε / 2) 1; linarith⟩
  have hbdd : BddBelow (Set.range f) := ⟨c, by rintro _ ⟨s, rfl⟩; exact hcf s⟩
  have hm : 0 < sInf (Set.range f) :=
    hc.trans_le (le_csInf (Set.range_nonempty f) (by rintro _ ⟨s, rfl⟩; exact hcf s))
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
    (show sInf (Set.range f) < sInf (Set.range f) * Real.exp (δ ^ 2) from
      lt_mul_of_one_lt_right hm (Real.one_lt_exp_iff.2 (by positivity)))
  have hmin : ∀ s', f s < f s' * Real.exp (δ ^ 2) := fun s' =>
    hs.trans_le (mul_le_mul_of_nonneg_right (csInf_le hbdd ⟨s', rfl⟩) (Real.exp_pos _).le)
  -- the projection at this point
  let θ : V → ℝ := fun i => Real.exp (s i / 2)
  let M : Matrix V (Fin r) ℂ := diagonal (fun i => (θ i : ℂ)) * A
  have hM : Function.Injective M.mulVec := by
    intro x y hxy
    apply hA
    have h1 : ∀ x, M *ᵥ x = fun i => (θ i : ℂ) * (A *ᵥ x) i := fun x => by
      rw [← mulVec_mulVec]; funext i; exact mulVec_diagonal _ _ _
    simp only [h1] at hxy
    funext i
    have h2 := congrFun hxy i
    have h3 : (θ i : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (s i / 2)).ne'
    exact mul_left_cancel₀ h3 h2
  have hMU : LinearMap.range M.mulVecLin = U.map (dg θ) := by
    rw [← hAU, dg, ← LinearMap.range_comp, ← mulVecLin_mul]
  have hMG : Mᴴ * M = G s := by
    simp only [M, G, conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  have hdet := isUnit_gram hM
  rw [hMG] at hdet
  have hproj : proj (U.map (dg θ)) = M * (G s)⁻¹ * Mᴴ := by
    rw [← hMG]; exact (isProj_proj _).unique (isProj_of_basis hM hMU)
  refine ⟨θ, fun i => Real.exp_pos _, fun i hi => ?_⟩
  set p := dia (U.map (dg θ)) i with hp
  have hp0 : 0 ≤ p := dia_nonneg _ _
  have hp1 : p ≤ 1 := dia_le_one _ _
  have hpG : (p : ℂ) = (Real.exp (s i) : ℝ) * (A i ⬝ᵥ (G s)⁻¹ *ᵥ star (A i)) := by
    rw [hp, coe_dia, hproj]
    have h1 : ∀ a, M i a = θ i * A i a := fun a => by simp [M, diagonal_mul]
    simp only [Matrix.mul_apply, conjTranspose_apply, h1, dotProduct, mulVec, Finset.sum_mul,
      Finset.mul_sum, Pi.star_apply, star_mul']
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have h2 : ((Real.exp (s i) : ℝ) : ℂ) = θ i * θ i := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    rw [h2, Complex.star_def, Complex.conj_ofReal]
    ring
  -- change one coordinate
  have key : ∀ τ : ℝ, |τ| = δ → τ * (μ - p) ≤ 2 * δ ^ 2 := by
    intro τ hτ
    let s' : V → ℝ := Function.update s i (s i + τ)
    have hs' : ∑ j ∈ B, s' j = ∑ j ∈ B, s j + τ := by
      have : ∀ j, s' j = s j + if j = i then τ else 0 := fun j => by
        by_cases h : j = i
        · subst h; simp [s']
        · simp [s', h]
      simp only [this, sum_add_distrib, sum_ite_eq', hi, ite_true]
    have hG' : (G s').det = (G s).det * ((1 + (Real.exp τ - 1) * p : ℝ) : ℂ) := by
      have h1 : G s' = G s + replicateCol Unit
          ((((Real.exp (s i) * (Real.exp τ - 1) : ℝ)) : ℂ) • star (A i)) *
            replicateRow Unit (A i) := by
        ext a b
        simp only [G, Matrix.add_apply, Matrix.mul_assoc]
        rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [diagonal_mul, conjTranspose_apply, replicateCol_apply, replicateRow_apply,
          univ_unique, sum_singleton, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
        have h2 : ∀ j, ((Real.exp (s' j) : ℝ) : ℂ) = (Real.exp (s j) : ℝ) +
            if j = i then ((Real.exp (s i) * (Real.exp τ - 1) : ℝ) : ℂ) else 0 := fun j => by
          by_cases h : j = i
          · subst h
            simp only [s', Function.update_self, ite_true]
            rw [← Complex.ofReal_add, Real.exp_add]
            congr 1; ring
          · simp [s', h]
        simp only [h2, add_mul, mul_add, sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, ite_true]
        ring
      rw [h1, det_add_replicateCol_mul_replicateRow hdet, det_unique (n := Unit)]
      congr 1
      simp only [Matrix.add_apply, Matrix.one_apply_eq]
      rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply, mulVec_smul,
        dotProduct_smul, smul_eq_mul]
      push_cast
      rw [hpG]
      push_cast
      ring
    have h1 := hmin s'
    have hdet0 : 0 < ‖(G s).det‖ := norm_pos_iff.2 hdet.ne_zero
    have he1 : Real.exp τ - 1 ≤ τ + δ ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := τ) (by rw [hτ]; exact hδ1)
      have := (abs_le.1 this).2
      rw [← sq_abs, hτ] at this
      linarith
    have he0 := Real.exp_pos τ
    have hq0 : 0 ≤ 1 + (Real.exp τ - 1) * p := by nlinarith
    simp only [f] at h1
    rw [hG', norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0, hs'] at h1
    have h2 : Real.exp 0 < Real.exp ((Real.exp τ - 1) * p + -(μ * τ) + δ ^ 2) := by
      have h3 : Real.exp (-(μ * (∑ j ∈ B, s j + τ))) =
          Real.exp (-(μ * ∑ j ∈ B, s j)) * Real.exp (-(μ * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h3] at h1
      have h4 : 0 < ‖(G s).det‖ * Real.exp (-(μ * ∑ j ∈ B, s j)) :=
        mul_pos hdet0 (Real.exp_pos _)
      have h5 : 1 < (1 + (Real.exp τ - 1) * p) * Real.exp (-(μ * τ)) * Real.exp (δ ^ 2) := by
        refine lt_of_mul_lt_mul_left ?_ h4.le
        rw [mul_one]
        exact h1.trans_eq (by ring)
      rw [Real.exp_zero, Real.exp_add, Real.exp_add]
      refine h5.trans_le ?_
      gcongr
      linarith [Real.add_one_le_exp ((Real.exp τ - 1) * p)]
    have h3 := Real.exp_lt_exp.1 h2
    have h4 : (Real.exp τ - 1) * p ≤ (τ + δ ^ 2) * p := mul_le_mul_of_nonneg_right he1 hp0
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hp1)]
  have h1 := key δ (abs_of_pos hδ0)
  have h2 := key (-δ) (by rw [abs_neg, abs_of_pos hδ0])
  have h3 : μ - p ≤ 2 * δ := le_of_mul_le_mul_left (by linarith) hδ0
  have h4 : p - μ ≤ 2 * δ := le_of_mul_le_mul_left (by linarith) hδ0
  exact abs_le.2 ⟨by linarith, by linarith⟩

end BoundedDegreeComplementRigidity
