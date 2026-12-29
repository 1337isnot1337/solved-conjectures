import Conjectures.UnitriangularCliques.Families

/-!
# The spaces attached to a matrix of smaller index

Let `X` be strictly upper triangular with image `H` and kernel `K`, and let `e₀` be the first
coordinate vector.

* If `e₀ ∈ H`, take the matrices `e₀ φᵀ` with `φ` vanishing on `H`.
* If `e₀ ∉ H`, take the matrices `e₀ φᵀ` with `φ` vanishing on `H + K`.
* If the nullity is two and the index is at most `n - 2`, then `K ⊆ H`. Take all the matrices
  `e₀ φᵀ + v eₗᵀ` with `φ` vanishing on `H` and `v ∈ K`, where `eₗ` is the last coordinate vector.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F]

section Rank

variable {n : ℕ}

theorem rank_le_of_ker {X Y : Matrix (Fin n) (Fin n) F} (h : ∀ v, X *ᵥ v = 0 → Y *ᵥ v = 0) :
    Y.rank ≤ X.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  have h3 : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin := fun v hv => h v hv
  have h4 := Submodule.finrank_mono h3
  rw [Matrix.rank, Matrix.rank]
  omega

theorem ker_of_rank {X Y : Matrix (Fin n) (Fin n) F} (h : ∀ v, X *ᵥ v = 0 → Y *ᵥ v = 0)
    (hr : Y.rank = X.rank) (v : Fin n → F) : Y *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  have h3 : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin := fun v hv => h v hv
  rw [Matrix.rank, Matrix.rank] at hr
  have h4 := Submodule.eq_of_le_of_finrank_eq h3 (by omega)
  exact (SetLike.ext_iff.1 h4 v).symm

theorem im_of_rank {X Y : Matrix (Fin n) (Fin n) F} (h : ∀ v, ∃ u, Y *ᵥ v = X *ᵥ u)
    (hr : Y.rank = X.rank) (v : Fin n → F) : ∃ u, X *ᵥ v = Y *ᵥ u := by
  have h3 : LinearMap.range Y.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h v
    exact ⟨u, hu.symm⟩
  have h4 := Submodule.eq_of_le_of_finrank_eq h3 hr
  have h5 : X *ᵥ v ∈ LinearMap.range Y.mulVecLin := by rw [h4]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := h5
  exact ⟨u, hu.symm⟩

theorem vecMul_eq_zero_iff_im {X : Matrix (Fin n) (Fin n) F} (φ : Fin n → F) :
    φ ᵥ* X = 0 ↔ ∀ v, φ ⬝ᵥ X *ᵥ v = 0 := by
  constructor
  · intro h v; rw [dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    ext i
    have := h (Pi.single i 1)
    rwa [dotProduct_mulVec, dotProduct_single_one] at this

theorem vecMul_iff_of_rank {X Y : Matrix (Fin n) (Fin n) F} (h : ∀ v, ∃ u, Y *ᵥ v = X *ᵥ u)
    (hr : Y.rank = X.rank) (φ : Fin n → F) : φ ᵥ* Y = 0 ↔ φ ᵥ* X = 0 := by
  rw [vecMul_eq_zero_iff_im, vecMul_eq_zero_iff_im]
  constructor
  · intro h1 v
    obtain ⟨u, hu⟩ := im_of_rank h hr v
    rw [hu, h1]
  · intro h1 v
    obtain ⟨u, hu⟩ := h v
    rw [hu, h1]

theorem finrank_left_ker (X : Matrix (Fin n) (Fin n) F) :
    X.rank + Module.finrank F (LinearMap.ker X.vecMulLinear) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker X.vecMulLinear
  rw [Module.finrank_fin_fun] at h
  rw [← Matrix.rank_transpose, Matrix.rank, Matrix.mulVecLin_transpose]
  exact h

theorem finrank_ker (X : Matrix (Fin n) (Fin n) F) :
    X.rank + Module.finrank F (LinearMap.ker X.mulVecLin) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rwa [Module.finrank_fin_fun] at h

/-- One more power loses at most the dimension of the kernel inside the image. -/
theorem rank_pow_succ (X : Matrix (Fin n) (Fin n) F) (j : ℕ) :
    (X ^ j).rank ≤ (X ^ (j + 1)).rank + Module.finrank F
      (LinearMap.ker X.mulVecLin ⊓ LinearMap.range (X ^ j).mulVecLin : Submodule F _) := by
  let R := LinearMap.range (X ^ j).mulVecLin
  let g : R →ₗ[F] (Fin n → F) := X.mulVecLin ∘ₗ R.subtype
  have h := LinearMap.finrank_range_add_finrank_ker g
  have h1 : LinearMap.range g = LinearMap.range (X ^ (j + 1)).mulVecLin := by
    rw [LinearMap.range_comp, Submodule.range_subtype, pow_succ', Matrix.mulVecLin_mul,
      LinearMap.range_comp]
  have h2 : Module.finrank F (LinearMap.ker g) =
      Module.finrank F (LinearMap.ker X.mulVecLin ⊓ R : Submodule F _) := by
    rw [inf_comm, ← Submodule.map_comap_subtype, LinearMap.ker_comp]
    exact (Submodule.equivMapOfInjective _ R.subtype_injective _).finrank_eq
  rw [h1, h2] at h
  exact h.symm.le

/-- Nullity one forces the largest index. -/
theorem two_le_nullity {X : Matrix (Fin n) (Fin n) F} {r : ℕ} (hr : X.rank + r = n) (hn : 2 ≤ n)
    (h0 : X ^ (n - 2) = 0) : 2 ≤ r := by
  by_contra! h
  have hk := finrank_ker X
  have h1 : ∀ j, n ≤ (X ^ j).rank + j := by
    intro j
    induction j with
    | zero => rw [pow_zero, Matrix.rank_one, Fintype.card_fin]; omega
    | succ j ih =>
      have h2 := rank_pow_succ X j
      have h3 := Submodule.finrank_mono (inf_le_left :
        LinearMap.ker X.mulVecLin ⊓ LinearMap.range (X ^ j).mulVecLin ≤ LinearMap.ker X.mulVecLin)
      omega
  have h2 := h1 (n - 2)
  rw [h0, Matrix.rank_zero] at h2
  omega

/-- Nullity two and index at most `n - 2` force the kernel into the image. -/
theorem ker_le_range {X : Matrix (Fin n) (Fin n) F} (hr : X.rank + 2 = n) (hn : 3 ≤ n)
    (h0 : X ^ (n - 2) = 0) : LinearMap.ker X.mulVecLin ≤ LinearMap.range X.mulVecLin := by
  by_contra hcon
  have hk := finrank_ker X
  have hlt : LinearMap.ker X.mulVecLin ⊓ LinearMap.range X.mulVecLin <
      LinearMap.ker X.mulVecLin := inf_lt_left.2 hcon
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : ∀ j, n ≤ (X ^ (j + 1)).rank + (j + 1) + 1 := by
    intro j
    induction j with
    | zero => rw [zero_add, pow_one]; omega
    | succ j ih =>
      have h2 := rank_pow_succ X (j + 1)
      have h3 : LinearMap.ker X.mulVecLin ⊓ LinearMap.range (X ^ (j + 1)).mulVecLin ≤
          LinearMap.ker X.mulVecLin ⊓ LinearMap.range X.mulVecLin := by
        refine inf_le_inf_left _ ?_
        rw [pow_succ', Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      have h4 := Submodule.finrank_mono h3
      omega
  have h3 := h2 (n - 3)
  rw [show n - 3 + 1 = n - 2 by omega, h0, Matrix.rank_zero] at h3
  omega

end Rank

section Spaces

variable {k : ℕ}

/-- The first and last coordinate vectors. -/
abbrev fstVec (F : Type*) [Field F] (k : ℕ) : Fin (k + 1) → F := Pi.single 0 1
@[inherit_doc fstVec]
abbrev lstVec (F : Type*) [Field F] (k : ℕ) : Fin (k + 1) → F := Pi.single (Fin.last k) 1

/-- The linear map `φ ↦ e₀ φᵀ`. -/
def rowMap (F : Type*) [Field F] (k : ℕ) :
    (Fin (k + 1) → F) →ₗ[F] Matrix (Fin (k + 1)) (Fin (k + 1)) F where
  toFun φ := vecMulVec (fstVec F k) φ
  map_add' _ _ := vecMulVec_add _ _ _
  map_smul' _ _ := vecMulVec_smul _ _ _

/-- The linear map `v ↦ v eₗᵀ`. -/
def colMap (F : Type*) [Field F] (k : ℕ) :
    (Fin (k + 1) → F) →ₗ[F] Matrix (Fin (k + 1)) (Fin (k + 1)) F where
  toFun v := vecMulVec v (lstVec F k)
  map_add' _ _ := add_vecMulVec _ _ _
  map_smul' _ _ := smul_vecMulVec _ _ _

theorem rowMap_apply (φ : Fin (k + 1) → F) (i j) :
    rowMap F k φ i j = if i = 0 then φ j else 0 := by
  simp [rowMap, vecMulVec_apply, Pi.single_apply]

theorem colMap_apply (v : Fin (k + 1) → F) (i j) :
    colMap F k v i j = if j = Fin.last k then v i else 0 := by
  simp [colMap, vecMulVec_apply, Pi.single_apply]

theorem rowMap_injective : Function.Injective (rowMap F k) := by
  intro φ ψ h
  ext j
  have := congrFun (congrFun h 0) j
  simpa [rowMap_apply] using this

theorem colMap_injective : Function.Injective (colMap F k) := by
  intro φ ψ h
  ext j
  have := congrFun (congrFun h j) (Fin.last k)
  simpa [colMap_apply] using this

/-- Matrices `e₀ φᵀ` with `φ` vanishing on the image of `X`. -/
def rowSpace (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F) :=
  (LinearMap.ker X.vecMulLinear).map (rowMap F k)

/-- Matrices `v eₗᵀ` with `v` in the kernel of `X`. -/
def colSpace (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F) :=
  (LinearMap.ker X.mulVecLin).map (colMap F k)

/-- Matrices `e₀ φᵀ` with `φ` vanishing on the image and the kernel of `X`. -/
def smallRowSpace (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F) :=
  (LinearMap.ker X.vecMulLinear ⊓
    (LinearMap.ker X.mulVecLin).dualAnnihilator.comap (dotProductBilin F F)).map (rowMap F k)

variable {X : Matrix (Fin (k + 1)) (Fin (k + 1)) F}

theorem mem_rowSpace {w} : w ∈ rowSpace X ↔ ∃ φ, φ ᵥ* X = 0 ∧ rowMap F k φ = w := by
  simp [rowSpace, Submodule.mem_map]

theorem mem_colSpace {w} : w ∈ colSpace X ↔ ∃ v, X *ᵥ v = 0 ∧ colMap F k v = w := by
  simp [colSpace, Submodule.mem_map]

theorem mem_smallRowSpace {w} : w ∈ smallRowSpace X ↔
    ∃ φ, φ ᵥ* X = 0 ∧ (∀ v, X *ᵥ v = 0 → φ ⬝ᵥ v = 0) ∧ rowMap F k φ = w := by
  simp [smallRowSpace, Submodule.mem_map, Submodule.mem_dualAnnihilator, dotProductBilin,
    and_assoc]

theorem mulVec_fst (hX : StrictUpper X) : X *ᵥ fstVec F k = 0 := by
  rw [mulVec_single_one]
  ext i
  exact hX i 0 (Fin.zero_le _)

theorem lst_vecMul (hX : StrictUpper X) : lstVec F k ᵥ* X = 0 := by
  rw [single_one_vecMul]
  ext i
  exact hX _ i (Fin.le_last _)

theorem mul_rowMap (hX : StrictUpper X) (φ : Fin (k + 1) → F) : X * rowMap F k φ = 0 := by
  change X * vecMulVec _ _ = 0
  rw [mul_vecMulVec, mulVec_fst hX, zero_vecMulVec]

theorem rowMap_mul {φ : Fin (k + 1) → F} (h : φ ᵥ* X = 0) : rowMap F k φ * X = 0 := by
  change vecMulVec _ _ * X = 0
  rw [vecMulVec_mul, h, vecMulVec_zero]

theorem colMap_mul (hX : StrictUpper X) (v : Fin (k + 1) → F) : colMap F k v * X = 0 := by
  change vecMulVec _ _ * X = 0
  rw [vecMulVec_mul, lst_vecMul hX, vecMulVec_zero]

theorem mul_colMap {v : Fin (k + 1) → F} (h : X *ᵥ v = 0) : X * colMap F k v = 0 := by
  change X * vecMulVec _ _ = 0
  rw [mul_vecMulVec, h, zero_vecMulVec]

theorem rowMap_mulVec (φ v : Fin (k + 1) → F) : rowMap F k φ *ᵥ v = (φ ⬝ᵥ v) • fstVec F k := by
  change vecMulVec _ _ *ᵥ v = _
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

/-- Spaces whose elements have image inside the image of `X`. -/
theorem attached_of_factor (W : Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    (hsu : ∀ w ∈ W, StrictUpper w) (hl : ∀ w ∈ W, X * w = 0) (hr : ∀ w ∈ W, w * X = 0)
    (hf : ∀ w ∈ W, ∃ Z, w = X * Z) : Attached X W := by
  refine ⟨hsu, hl, hr, ?_, ?_⟩
  · intro w hw w' hw'
    obtain ⟨Z, rfl⟩ := hf w' hw'
    rw [← mul_assoc, hr w hw, zero_mul]
  · intro r c w hw
    obtain ⟨Z, rfl⟩ := hf w hw
    have : powSum X c + X * Z = X * (∑ j : Fin r, c j • X ^ j.1 + Z) := by
      rw [mul_add, powSum, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [mul_smul_comm, pow_succ']
    rw [this]
    exact Matrix.rank_mul_le_left _ _

theorem rowMap_factor {z : Fin (k + 1) → F} (hz : X *ᵥ z = fstVec F k) (φ : Fin (k + 1) → F) :
    rowMap F k φ = X * vecMulVec z φ := by
  rw [mul_vecMulVec, hz]; rfl

theorem rowMap_strictUpper {φ : Fin (k + 1) → F} (h : φ 0 = 0) : StrictUpper (rowMap F k φ) := by
  intro i j hij
  rw [rowMap_apply]
  split_ifs with hi
  · subst hi
    rw [Fin.le_zero_iff.1 hij, h]
  · rfl

theorem colMap_strictUpper {v : Fin (k + 1) → F} (h : v (Fin.last k) = 0) :
    StrictUpper (colMap F k v) := by
  intro i j hij
  rw [colMap_apply]
  split_ifs with hi
  · subst hi
    rw [Fin.last_le_iff.1 hij, h]
  · rfl

theorem apply_zero_of_vecMul {z φ : Fin (k + 1) → F} (hz : X *ᵥ z = fstVec F k)
    (hφ : φ ᵥ* X = 0) : φ 0 = 0 := by
  have := (vecMul_eq_zero_iff_im φ).1 hφ z
  rwa [hz, dotProduct_single_one] at this

theorem im_family {δ : ℕ} {W : Submodule F (Matrix (Fin (k + 1)) (Fin (k + 1)) F)}
    (hf : ∀ w ∈ W, ∃ Z, w = X * Z) {Y} (hY : Y ∈ Family δ X W) (v : Fin (k + 1) → F) :
    ∃ u, Y *ᵥ v = X *ᵥ u := by
  obtain ⟨c, w, -, hw, rfl, -⟩ := hY
  obtain ⟨Z, rfl⟩ := hf w hw
  refine ⟨(∑ j : Fin (δ + 1), c j • X ^ j.1) *ᵥ v + Z *ᵥ v, ?_⟩
  rw [add_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, powSum, mul_sum]
  congr 2
  exact sum_congr rfl fun j _ => by rw [mul_smul_comm, pow_succ']

/-! ### First coordinate vector in the image -/

theorem rowSpace_factor {z : Fin (k + 1) → F} (hz : X *ᵥ z = fstVec F k) :
    ∀ w ∈ rowSpace X, ∃ Z, w = X * Z := by
  intro w hw
  obtain ⟨φ, -, rfl⟩ := mem_rowSpace.1 hw
  exact ⟨_, rowMap_factor hz φ⟩

theorem attached_rowSpace (hX : StrictUpper X) {z : Fin (k + 1) → F} (hz : X *ᵥ z = fstVec F k) :
    Attached X (rowSpace X) := by
  refine attached_of_factor _ ?_ ?_ ?_ (rowSpace_factor hz)
  all_goals
    intro w hw
    obtain ⟨φ, hφ, rfl⟩ := mem_rowSpace.1 hw
  · exact rowMap_strictUpper (apply_zero_of_vecMul hz hφ)
  · exact mul_rowMap hX φ
  · exact rowMap_mul hφ

theorem rowSpace_family {δ : ℕ} {z : Fin (k + 1) → F} (hz : X *ᵥ z = fstVec F k) {Y}
    (hY : Y ∈ Family δ X (rowSpace X)) : rowSpace Y = rowSpace X := by
  ext w
  rw [mem_rowSpace, mem_rowSpace]
  have h1 := vecMul_iff_of_rank (im_family (rowSpace_factor hz) hY)
    (by obtain ⟨_, _, _, _, _, h⟩ := hY; exact h)
  exact exists_congr fun φ => and_congr_left' (h1 φ)

theorem finrank_rowSpace (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    X.rank + Module.finrank F (rowSpace X) = k + 1 := by
  have h := finrank_left_ker X
  rwa [(Submodule.equivMapOfInjective _ rowMap_injective _).finrank_eq] at h

theorem finrank_colSpace (X : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    X.rank + Module.finrank F (colSpace X) = k + 1 := by
  have h := finrank_ker X
  rwa [(Submodule.equivMapOfInjective _ colMap_injective _).finrank_eq] at h

/-- An element of the row space outside a given line. -/
theorem exists_rowSpace {r : ℕ} (hr : X.rank + r = k + 1) (h2 : 2 ≤ r)
    (P : Matrix (Fin (k + 1)) (Fin (k + 1)) F) : ∃ w ∈ rowSpace X, ∀ a : F, w ≠ a • P := by
  have h1 := finrank_rowSpace X
  have h3 : ¬ rowSpace X ≤ Submodule.span F {P} := by
    intro h
    have h4 := (Submodule.finrank_mono h).trans (finrank_span_le_card ({P} : Set _))
    simp only [Set.toFinset_singleton, card_singleton] at h4
    omega
  obtain ⟨w, hw, hw'⟩ := IsConcreteLE.not_le_iff_exists.1 h3
  exact ⟨w, hw, fun a ha => hw' (Submodule.mem_span_singleton.2 ⟨a, ha.symm⟩)⟩

/-! ### First coordinate vector outside the image -/

theorem attached_smallRowSpace (hX : StrictUpper X) : Attached X (smallRowSpace X) := by
  have hz : ∀ φ : Fin (k + 1) → F, (∀ v, X *ᵥ v = 0 → φ ⬝ᵥ v = 0) → φ 0 = 0 := by
    intro φ h
    have := h _ (mulVec_fst hX)
    rwa [dotProduct_single_one] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨φ, -, h, rfl⟩ := mem_smallRowSpace.1 hw
    exact rowMap_strictUpper (hz φ h)
  · intro w hw
    obtain ⟨φ, -, h, rfl⟩ := mem_smallRowSpace.1 hw
    exact mul_rowMap hX φ
  · intro w hw
    obtain ⟨φ, hφ, h, rfl⟩ := mem_smallRowSpace.1 hw
    exact rowMap_mul hφ
  · intro w hw w' hw'
    obtain ⟨φ, -, h, rfl⟩ := mem_smallRowSpace.1 hw
    obtain ⟨ψ, -, h', rfl⟩ := mem_smallRowSpace.1 hw'
    exact mul_rowMap (rowMap_strictUpper (hz φ h)) ψ
  · intro r c w hw
    obtain ⟨φ, -, h, rfl⟩ := mem_smallRowSpace.1 hw
    refine rank_le_of_ker fun v hv => ?_
    rw [add_mulVec, rowMap_mulVec, h v hv, zero_smul, add_zero, powSum, sum_mulVec]
    exact sum_eq_zero fun j _ => by
      rw [smul_mulVec, pow_succ, ← mulVec_mulVec, hv, mulVec_zero, smul_zero]

theorem smallRowSpace_family {δ : ℕ} (hX : StrictUpper X) {Y}
    (hY : Y ∈ Family δ X (smallRowSpace X)) : smallRowSpace Y = smallRowSpace X := by
  obtain ⟨c, w, hc, hw, rfl, hr⟩ := hY
  obtain ⟨φ₀, -, h₀, rfl⟩ := mem_smallRowSpace.1 hw
  have hk : ∀ v, X *ᵥ v = 0 → (powSum X c + rowMap F k φ₀) *ᵥ v = 0 := by
    intro v hv
    rw [add_mulVec, rowMap_mulVec, h₀ v hv, zero_smul, add_zero, powSum, sum_mulVec]
    exact sum_eq_zero fun j _ => by
      rw [smul_mulVec, pow_succ, ← mulVec_mulVec, hv, mulVec_zero, smul_zero]
  have hk' := ker_of_rank hk hr
  obtain ⟨U, hU, hfU⟩ := powSum_eq_mul_unit hX hc
  ext w
  rw [mem_smallRowSpace, mem_smallRowSpace]
  refine exists_congr fun φ => ?_
  simp only [hk']
  constructor
  all_goals
    rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    have h4 : φ ᵥ* rowMap F k φ₀ = 0 := by
      change φ ᵥ* vecMulVec _ _ = 0
      rw [vecMul_vecMulVec, h2 _ (mulVec_fst hX), zero_smul]
  · rw [vecMul_add, h4, add_zero, hfU, ← vecMul_vecMul] at h1
    obtain ⟨V, hV⟩ := hU.exists_right_inv
    have := congrArg (· ᵥ* V) h1
    simpa [vecMul_vecMul, hV, mul_assoc] using this
  · rw [vecMul_add, h4, add_zero, hfU, ← vecMul_vecMul, h1, zero_vecMul]

theorem exists_smallRowSpace (hX : StrictUpper X) (hX0 : X ≠ 0)
    (hz : ∀ z, X *ᵥ z ≠ fstVec F k) (j : ℕ) :
    ∃ w ∈ smallRowSpace X, ∀ a : F, w ≠ a • X ^ (j + 1) := by
  let S := LinearMap.range X.mulVecLin ⊔ LinearMap.ker X.mulVecLin
  have hS : S ≠ ⊤ := by
    intro h
    have h1 : ∀ i, ∀ v, ∃ u, X *ᵥ v = X ^ (i + 1) *ᵥ u := by
      intro i
      induction i with
      | zero => intro v; exact ⟨v, by rw [zero_add, pow_one]⟩
      | succ i ih =>
        intro v
        have hv : v ∈ S := h ▸ Submodule.mem_top
        obtain ⟨_, ⟨a, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
        obtain ⟨u, hu⟩ := ih a
        refine ⟨u, ?_⟩
        rw [mulVec_add, show X *ᵥ b = 0 from hb, add_zero, mulVecLin_apply, hu, mulVec_mulVec,
          ← pow_succ']
    apply hX0
    ext i l
    obtain ⟨u, hu⟩ := h1 k (Pi.single l 1)
    rw [pow_eq_zero_of_le hX le_rfl, zero_mulVec, mulVec_single_one] at hu
    exact congrFun hu i
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hS)
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_le_ker_of_notMem hx
  let φ : Fin (k + 1) → F := fun i => f (Pi.single i 1)
  have hφ : ∀ v, φ ⬝ᵥ v = f v := by
    intro v
    conv_rhs => rw [pi_eq_sum_univ v, map_sum]
    simp only [dotProduct, φ, map_smul, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    ext j; simp [Pi.single_apply, eq_comm]
  have hφ0 : φ ≠ 0 := by
    intro h; apply hf; rw [← hφ, h, zero_dotProduct]
  have h1 : φ ᵥ* X = 0 := (vecMul_eq_zero_iff_im φ).2 fun v => by
    rw [hφ]; exact hfS (Submodule.mem_sup_left ⟨v, rfl⟩)
  refine ⟨rowMap F k φ, mem_smallRowSpace.2 ⟨φ, h1, fun v hv => ?_, rfl⟩, ?_⟩
  · rw [hφ]; exact hfS (Submodule.mem_sup_right hv)
  · intro a ha
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hφ0
    have h2 := congrArg (· *ᵥ Pi.single l (φ l)⁻¹) ha
    simp only [rowMap_mulVec, dotProduct_single, smul_mulVec, pow_succ', ← mulVec_mulVec,
      ← mulVec_smul] at h2
    rw [mul_inv_cancel₀ hl, one_smul] at h2
    exact hz _ h2.symm

/-! ### Kernel inside the image -/

theorem exists_ker_factor (hK : LinearMap.ker X.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {v : Fin (k + 1) → F} (hv : X *ᵥ v = 0) : ∃ u, X *ᵥ u = v := hK hv

theorem sum_factor (hX : StrictUpper X)
    (hK : LinearMap.ker X.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    ∀ w ∈ rowSpace X ⊔ colSpace X, ∃ Z, w = X * Z := by
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨z, hz⟩ := exists_ker_factor hK (mulVec_fst hX)
  obtain ⟨Z, rfl⟩ := rowSpace_factor hz a ha
  obtain ⟨v, hv, rfl⟩ := mem_colSpace.1 hb
  obtain ⟨u, rfl⟩ := exists_ker_factor hK hv
  refine ⟨Z + vecMulVec u (lstVec F k), ?_⟩
  rw [mul_add, mul_vecMulVec]; rfl

theorem attached_sum (hX : StrictUpper X)
    (hK : LinearMap.ker X.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    Attached X (rowSpace X ⊔ colSpace X) := by
  obtain ⟨z, hz⟩ := exists_ker_factor hK (mulVec_fst hX)
  refine attached_of_factor _ ?_ ?_ ?_ (sum_factor hX hK)
  all_goals
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨φ, hφ, rfl⟩ := mem_rowSpace.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_colSpace.1 hb
  · refine (rowMap_strictUpper (apply_zero_of_vecMul hz hφ)).add (colMap_strictUpper ?_)
    obtain ⟨u, rfl⟩ := exists_ker_factor hK hv
    rw [mulVec, dotProduct]
    exact sum_eq_zero fun j _ => by rw [hX _ _ (Fin.le_last _), zero_mul]
  · rw [mul_add, mul_rowMap hX, mul_colMap hv, add_zero]
  · rw [add_mul, rowMap_mul hφ, colMap_mul hX, add_zero]

theorem sum_family {δ : ℕ} (hX : StrictUpper X)
    (hK : LinearMap.ker X.mulVecLin ≤ LinearMap.range X.mulVecLin) {Y}
    (hY : Y ∈ Family δ X (rowSpace X ⊔ colSpace X)) :
    rowSpace Y ⊔ colSpace Y = rowSpace X ⊔ colSpace X := by
  have hW := attached_sum hX hK
  have h1 := im_family (sum_factor hX hK) hY
  obtain ⟨c, w, hc, hw, rfl, hr⟩ := hY
  have h2 := vecMul_iff_of_rank h1 hr
  have hk : ∀ v, X *ᵥ v = 0 → (powSum X c + w) *ᵥ v = 0 := by
    intro v hv
    obtain ⟨u, rfl⟩ := exists_ker_factor hK hv
    rw [add_mulVec, mulVec_mulVec _ w X, hW.right w hw, zero_mulVec, add_zero, powSum, sum_mulVec]
    exact sum_eq_zero fun j _ => by
      rw [smul_mulVec, pow_succ, ← mulVec_mulVec, hv, mulVec_zero, smul_zero]
  have h3 := ker_of_rank hk hr
  congr 1
  · ext x
    rw [mem_rowSpace, mem_rowSpace]
    exact exists_congr fun φ => and_congr_left' (h2 φ)
  · ext x
    rw [mem_colSpace, mem_colSpace]
    exact exists_congr fun φ => and_congr_left' (h3 φ)

theorem exists_sum (hr : X.rank + 2 = k + 1) (P : Matrix (Fin (k + 1)) (Fin (k + 1)) F) :
    ∃ w₁ ∈ rowSpace X ⊔ colSpace X, ∃ w₂ ∈ rowSpace X ⊔ colSpace X,
      ∀ a s t : F, s • w₁ + t • w₂ = a • P → s = 0 ∧ t = 0 := by
  obtain ⟨w₁, hw₁, h1⟩ := exists_rowSpace hr le_rfl P
  have h2 := finrank_rowSpace X
  have h3 := finrank_colSpace X
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace X) (colSpace X)
  have h5 : rowSpace X ⊓ colSpace X ≤ Submodule.span F {vecMulVec (fstVec F k) (lstVec F k)} := by
    rintro w ⟨ha, hb⟩
    obtain ⟨φ, -, rfl⟩ := mem_rowSpace.1 ha
    obtain ⟨v, -, h⟩ := mem_colSpace.1 hb
    refine Submodule.mem_span_singleton.2 ⟨φ (Fin.last k), ?_⟩
    ext i j
    have h6 := congrFun (congrFun h i) j
    rw [colMap_apply, rowMap_apply] at h6
    rw [rowMap_apply, Matrix.smul_apply, vecMulVec_apply, fstVec, lstVec, Pi.single_apply,
      Pi.single_apply]
    split_ifs at h6 ⊢ with hi hj
    · subst hj; simp
    · simp [← h6]
    · simp
    · simp
  have h6 := (Submodule.finrank_mono h5).trans (finrank_span_le_card ({_} : Set _))
  simp only [Set.toFinset_singleton, card_singleton] at h6
  classical
  have h7 : ¬ rowSpace X ⊔ colSpace X ≤ Submodule.span F (({w₁, P} : Finset _) : Set _) := by
    intro h
    have h8 := (Submodule.finrank_mono h).trans (finrank_span_finset_le_card _)
    have h9 := card_le_two (a := w₁) (b := P)
    omega
  obtain ⟨w₂, hw₂, h8⟩ := IsConcreteLE.not_le_iff_exists.1 h7
  refine ⟨w₁, Submodule.mem_sup_left hw₁, w₂, hw₂, fun a s t h => ?_⟩
  have ht : t = 0 := by
    by_contra ht
    apply h8
    rw [coe_pair, Submodule.mem_span_pair]
    refine ⟨t⁻¹ * -s, t⁻¹ * a, ?_⟩
    rw [mul_smul, mul_smul, ← smul_add, neg_smul, ← h, neg_add_cancel_left, smul_smul,
      inv_mul_cancel₀ ht, one_smul]
  subst ht
  refine ⟨?_, rfl⟩
  by_contra hs
  rw [zero_smul, add_zero] at h
  exact h1 (s⁻¹ * a) (by rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul])

end Spaces

end UnitriangularCliques
