import Conjectures.BoundedDegreeComplementRigidity.Bound
import Conjectures.BoundedDegreeComplementRigidity.Dimension
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The dimension counts

The dimension of a set `X ⊆ ℂ^σ` is the Krull dimension of the ring of polynomial functions on it.

* `dimVar_isotropic_le` is Lemma 7 and `dimVar_Xset_le` is the bound of Proposition 10.
* `good_generic` is the count in the proof of Lemma 8: if every set `X_ρ` has dimension at most
  `c(ρ)`, then the generic matrix `B` has no dependence.

The text uses tangent spaces of varieties.  Here the tangent vectors at a generic point are the
values of derivations of the field that its coordinates generate.
-/

open Finset Module Matrix MvPolynomial

namespace BoundedDegreeComplementRigidity

set_option linter.unusedSectionVars false

universe u

/-! ## The numbers `c(ρ)` -/

/-- The number `c(ρ)` of Lemma 7. -/
def cod (k ρ : ℕ) : ℕ :=
  if 2 * k ≤ ρ then k * (k + 1) / 2
  else if Even ρ then ρ / 2 * (2 * k - ρ / 2 + 1) / 2 else (ρ / 2 + 1) * (2 * k - ρ / 2) / 2

theorem cod_large {k ρ : ℕ} (h : 2 * k ≤ ρ) : cod k ρ = k * (k + 1) / 2 := by
  rw [cod, ite_eq_left h]

theorem cod_even {k m : ℕ} (h1 : m ≤ k) : cod k (2 * m) = m * (2 * k - m + 1) / 2 := by
  rw [cod]
  split_ifs with h2 h3
  · obtain rfl : m = k := by omega
    congr 2; omega
  · rw [Nat.mul_div_cancel_left _ two_pos]
  · exact absurd (even_two_mul m) h3

theorem cod_odd {k m : ℕ} (h1 : m < k) : cod k (2 * m + 1) = (m + 1) * (2 * k - m) / 2 := by
  have h2 : ¬ Even (2 * m + 1) := by simp
  have h3 : (2 * m + 1) / 2 = m := by omega
  rw [cod, ite_eq_right (by omega), ite_eq_right h2, h3]

/-- The divisions in the definition of `c(ρ)` are exact. -/
theorem two_mul_cod_large {k ρ : ℕ} (h : 2 * k ≤ ρ) : 2 * cod k ρ = k * (k + 1) := by
  rw [cod_large h, Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]

theorem two_mul_cod_even {k m : ℕ} (h1 : m ≤ k) : 2 * cod k (2 * m) = m * (2 * k - m + 1) := by
  rw [cod_even h1, Nat.mul_div_cancel']
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [show 2 * (m + s) - m + 1 = m + 1 + 2 * s by omega, mul_add]
  exact dvd_add (Nat.even_mul_succ_self m).two_dvd ⟨m * s, by ring⟩

theorem two_mul_cod_odd {k m : ℕ} (h1 : m < k) :
    2 * cod k (2 * m + 1) = (m + 1) * (2 * k - m) := by
  rw [cod_odd h1, Nat.mul_div_cancel']
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h1.le
  rw [show 2 * (m + s) - m = m + 2 * s by omega, mul_add]
  exact dvd_add (by rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd) ⟨(m + 1) * s, by ring⟩

/-- **Formula (2.1)** for even `ρ`. -/
theorem cod_eq_even {k ρ : ℕ} (h : ρ ≤ 2 * k) (hρ : Even ρ) :
    (cod k ρ : ℝ) = ρ * (4 * k + 2 - ρ) / 8 := by
  obtain ⟨m, rfl⟩ := hρ.two_dvd
  have h1 : m ≤ k := by omega
  have h2 : (2 : ℝ) * cod k (2 * m) = m * (2 * k - m + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) (two_mul_cod_even h1)
    push_cast [Nat.cast_sub (show m ≤ 2 * k by omega)] at this
    exact this
  push_cast; linarith

/-- **Formula (2.1)** for odd `ρ`. -/
theorem cod_eq_odd {k ρ : ℕ} (h : ρ ≤ 2 * k) (hρ : Odd ρ) :
    (cod k ρ : ℝ) = ρ * (4 * k + 2 - ρ) / 8 + (4 * k + 1 - 2 * ρ) / 8 := by
  obtain ⟨m, rfl⟩ := hρ
  have h1 : m < k := by omega
  have h2 : (2 : ℝ) * cod k (2 * m + 1) = (m + 1) * (2 * k - m) := by
    have := congrArg (Nat.cast (R := ℝ)) (two_mul_cod_odd h1)
    push_cast [Nat.cast_sub (show m ≤ 2 * k by omega)] at this
    exact this
  push_cast; linarith

/-- The codimension `f(j)` in the proof of Lemma 7 is at least `c(ρ)`; here `k = j + l` and
`ρ = j + m`. -/
theorem cod_le {j l m : ℕ} (h : j ≤ m) : cod (j + l) (j + m) ≤ (j + 1).choose 2 + m * l := by
  have h0 : 2 * (j + 1).choose 2 = j * (j + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (j + 1),
      Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd]
  suffices 2 * cod (j + l) (j + m) ≤ j * (j + 1) + 2 * (m * l) by omega
  by_cases h1 : 2 * (j + l) ≤ j + m
  · rw [two_mul_cod_large h1]
    obtain ⟨t, rfl⟩ : ∃ t, m = j + 2 * l + t := ⟨m - j - 2 * l, by omega⟩
    nlinarith [Nat.zero_le (t * l), Nat.le_mul_self l]
  · rcases Nat.even_or_odd' (j + m) with ⟨p, hp | hp⟩
    · obtain ⟨t, rfl⟩ : ∃ t, p = j + t := ⟨p - j, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, l = t + s := ⟨l - t, by omega⟩
      obtain rfl : m = j + 2 * t := by omega
      rw [hp, two_mul_cod_even (by omega),
        show 2 * (j + (t + s)) - (j + t) + 1 = j + t + 2 * s + 1 by omega]
      nlinarith [Nat.zero_le (t * s), Nat.le_mul_self t]
    · obtain ⟨t, rfl⟩ : ∃ t, p = j + t := ⟨p - j, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, l = t + s + 1 := ⟨l - t - 1, by omega⟩
      obtain rfl : m = j + 2 * t + 1 := by omega
      rw [hp, two_mul_cod_odd (by omega),
        show 2 * (j + (t + s + 1)) - (j + t) = j + t + 2 * s + 2 by omega]
      nlinarith [Nat.zero_le (t * s), Nat.zero_le (t * t)]

/-! ## Ranks and minors -/

section Minors

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

theorem exists_rows {s : ℕ} (A : Matrix m n K) (h : s ≤ A.rank) :
    ∃ e : Fin s → m, LinearIndependent K (A.submatrix e id).row := by
  rw [rank_eq_finrank_span_row] at h
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose e he using hg
  refine ⟨fun i => e (Fin.castLE h i), ?_⟩
  have := hli.comp (Fin.castLE h) (Fin.castLE_injective h)
  convert this using 1
  funext i
  exact he _

/-- The rank is at least `s` if and only if some minor of size `s` is not zero. -/
theorem le_rank_iff {s : ℕ} (A : Matrix m n K) :
    s ≤ A.rank ↔ ∃ (e : Fin s → m) (f : Fin s → n), (A.submatrix e f).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_rows A h
    have h1 : (A.submatrix e id)ᵀ.rank = s := by
      rw [rank_transpose, he.rank_matrix, Fintype.card_fin]
    obtain ⟨f, hf⟩ := exists_rows (A.submatrix e id)ᵀ h1.ge
    refine ⟨e, f, ?_⟩
    rw [← det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_row_iff_isUnit.1 hf)).ne_zero
  · rintro ⟨e, f, h⟩
    have h1 := rank_of_det_ne_zero h
    rw [Fintype.card_fin] at h1
    rw [← h1]
    exact rank_submatrix_le _ _ _

theorem rank_map_field {L : Type*} [Field L] (φ : K →+* L) (A : Matrix m n K) :
    (A.map φ).rank = A.rank := by
  have h : ∀ s, s ≤ (A.map φ).rank ↔ s ≤ A.rank := fun s => by
    rw [le_rank_iff, le_rank_iff]
    refine exists_congr fun e => exists_congr fun f => not_congr ?_
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_eq_zero]
  exact le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl)

end Minors

/-! ## Sets of matrices and their dimensions -/

/-- The dimension of (the Zariski closure of) a set of points: the Krull dimension of the ring of
polynomial functions on it. -/
noncomputable def dimVar {σ : Type*} (X : Set (σ → ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ X)

theorem dimVar_mono {σ : Type*} {X Y : Set (σ → ℂ)} (h : X ⊆ Y) : dimVar X ≤ dimVar Y :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor (vanishingIdeal_anti_mono h))
    (Ideal.Quotient.factor_surjective _)

/-- The matrix with given entries. -/
def mat {m n A : Type*} (w : m × n → A) : Matrix m n A := Matrix.of fun i j => w (i, j)

@[simp] theorem mat_apply {m n A : Type*} (w : m × n → A) (i : m) (j : n) : mat w i j = w (i, j) :=
  rfl

theorem aeval_minor {m n K : Type*} [Field K] [Algebra ℂ K] {s : ℕ} (x : m × n → K)
    (e : Fin s → m) (f : Fin s → n) :
    aeval x (((mat X).submatrix e f).det : MvPolynomial (m × n) ℂ) =
      ((mat x).submatrix e f).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The set `X_ρ` of all matrices of rank `ρ` in `L_F`. -/
def Xset (F : SimpleGraph V) (ρ : ℕ) : Set (V × V → ℂ) :=
  {w | mat w ∈ symSpace ℂ F ∧ (mat w).rank = ρ}

/-- The set of all `B ∈ ℂ^{n × k}` with `B^T W B = 0`. -/
def isotropic (k : ℕ) (W : Matrix V V ℂ) : Set (V × Fin k → ℂ) :=
  {b | (mat b)ᵀ * W * mat b = 0}

section Points

variable {F : SimpleGraph V} {ρ : ℕ} {K : Type*} [Field K] [Algebra ℂ K]

/-- Some polynomials that vanish on `X_ρ`. -/
theorem symm_mem : ∀ i j, X (i, j) - X (j, i) ∈ vanishingIdeal ℂ (Xset F ρ) :=
  fun i j w hw => by
    rw [map_sub, aeval_X, aeval_X, sub_eq_zero]; exact hw.1.1.apply j i

theorem supp_mem : ∀ i j, ¬ F.Adj i j → X (i, j) ∈ vanishingIdeal ℂ (Xset F ρ) :=
  fun i j h w hw => by rw [aeval_X]; exact hw.1.2 i j h

theorem minor_mem (e f : Fin (ρ + 1) → V) :
    ((mat X).submatrix e f).det ∈ vanishingIdeal ℂ (Xset F ρ) := fun w hw => by
  rw [aeval_minor]
  by_contra h
  have := (le_rank_iff (mat w)).2 ⟨e, f, h⟩
  rw [hw.2] at this
  omega

/-- The equations of `X_ρ` at a point of an extension field. -/
theorem point_of_vanish {x : V × V → K} {I : Ideal (MvPolynomial (V × V) ℂ)}
    (hI : vanishingIdeal ℂ (Xset F ρ) ≤ I) (h : ∀ p ∈ I, aeval x p = 0) :
    mat x ∈ symSpace K F ∧ (mat x).rank ≤ ρ := by
  refine ⟨⟨Matrix.IsSymm.ext fun i j => ?_, fun i j hij => ?_⟩, ?_⟩
  · have := h _ (hI (symm_mem j i))
    rwa [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
  · have := h _ (hI (supp_mem i j hij))
    rwa [aeval_X] at this
  · by_contra hr
    obtain ⟨e, f, hef⟩ := (le_rank_iff (s := ρ + 1) (mat x)).1 (by omega)
    apply hef
    rw [← aeval_minor]
    exact h _ (hI (minor_mem e f))

end Points

variable (F : SimpleGraph V)

/-- The tangent space at a generic point: the dimension of `X_ρ` is at most the dimension of the
space of matrices that satisfy (4.1) at some matrix of `X_ρ`. -/
theorem exists_Tan {ρ : ℕ} (hX : (Xset F ρ).Nonempty) : ∃ (W : Matrix V V ℂ) (t : ℕ),
    W ∈ symSpace ℂ F ∧ W.rank = ρ ∧ dimVar (Xset F ρ) = t ∧ t ≤ finrank ℂ (Tan F W) := by
  obtain ⟨κ, _, _, x, E, h1, h2, ⟨j, h3⟩, h4, ⟨ι⟩⟩ := exists_generic_point hX
    (J := (Fin ρ → V) × (Fin ρ → V)) (fun j => ((mat X).submatrix j.1 j.2).det) (fun w hw => by
      obtain ⟨e, f, h⟩ := (le_rank_iff (mat w)).1 hw.2.ge
      exact ⟨(e, f), by rwa [aeval_minor]⟩)
  obtain ⟨h5, h6⟩ := point_of_vanish le_rfl h2
  rw [aeval_minor] at h3
  have h7 : (mat x).rank = ρ := le_antisymm h6 ((le_rank_iff _).2 ⟨_, _, h3⟩)
  let W : Matrix V V ℂ := (mat x).map ι
  have hW : W ∈ symSpace ℂ F := ⟨h5.1.map ι, fun i j h => by
    simp only [W, map_apply]; rw [h5.2 i j h, map_zero]⟩
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  have h8 : AlgebraicIndependent ℚ fun e : E => W (e : V × V).1 (e : V × V).2 := by
    have h9 : AlgebraicIndependent ℚ fun e : E => x e :=
      h4.restrictScalars (algebraMap ℚ ℂ).injective
    let ι' : κ →ₐ[ℚ] ℂ := { ι with
      commutes' := fun r => by
        change ι (algebraMap ℚ κ r) = _
        rw [eq_ratCast, eq_ratCast, map_ratCast] }
    exact h9.map' (f := ι') ι.injective
  refine ⟨W, #E, hW, by rw [rank_map_field, h7], h1, ?_⟩
  let L : Tan F W →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun M e => M.1 (e : V × V).1 (e : V × V).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Surjective L := fun w => by
    obtain ⟨D, hD⟩ := exists_derivation h8 w
    exact ⟨⟨W.map D, map_mem_Tan hW D⟩, funext hD⟩
  have := LinearMap.finrank_le_finrank_of_surjective hL
  rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- **Proposition 10.** -/
theorem dimVar_Xset_le [DecidableRel F.Adj] {D ρ : ℕ} (hD : ∀ i, F.degree i ≤ D)
    (hX : (Xset F ρ).Nonempty) : ∃ t : ℕ, dimVar (Xset F ρ) = t ∧
      (t : ℝ) ≤ D * ρ * (1 - ρ / (2 * Fintype.card V)) := by
  obtain ⟨W, t, h1, h2, h3, h4⟩ := exists_Tan F hX
  refine ⟨t, h3, le_trans (Nat.cast_le.2 h4) ?_⟩
  rw [← h2]
  exact finrank_Tan_le F h1 hD

theorem dimVar_Xset_le_card [DecidableRel F.Adj] {ρ : ℕ} (hX : (Xset F ρ).Nonempty) :
    ∃ t : ℕ, dimVar (Xset F ρ) = t ∧ t ≤ #F.edgeFinset := by
  obtain ⟨W, t, h1, h2, h3, h4⟩ := exists_Tan F hX
  exact ⟨t, h3, h4.trans ((Nat.le_add_right _ _).trans (finrank_Tan_add_le F h1.1 fun _ => 0))⟩

/-! ## Lemma 7 -/

section Frame

variable {k₀ K : Type*} [Field k₀] [Field K] [Algebra k₀ K] {k j l m : ℕ}

/-- The variation of `B` along a derivation that is zero on `W` is in the kernel of `frameMap`. -/
theorem frameMap_der (D : Derivation k₀ K K) {W : Matrix V V K} (hW : W.IsSymm)
    (hWD : W.map D = 0) {B : Matrix V (Fin k) K} (hB : Bᵀ * W * B = 0) {α : Fin j → Fin k → K}
    {a : Fin l → Fin k → K} {z : Fin m → V → K} (ha : ∀ s, W *ᵥ B *ᵥ a s = 0)
    (hz : ∀ r, Bᵀ *ᵥ W *ᵥ z r = 0) : frameMap W B α a z (B.map D) = 0 := by
  have hsw : ∀ x y : V → K, x ⬝ᵥ W *ᵥ y = y ⬝ᵥ W *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hW.eq, dotProduct_comm]
  have hder : ∀ (y : V → K) (c : Fin k → K), Bᵀ *ᵥ W *ᵥ y = 0 →
      (B.map D *ᵥ c) ⬝ᵥ W *ᵥ y + (B *ᵥ c) ⬝ᵥ W *ᵥ (fun i => D (y i)) = 0 := by
    intro y c hy
    have h1 : ∀ x, (fun v => D (B v x)) ⬝ᵥ W *ᵥ y +
        (fun v => B v x) ⬝ᵥ W *ᵥ (fun i => D (y i)) = 0 := fun x => by
      have h2 := der_dot D (fun v => B v x) (W *ᵥ y)
      have h3 : (fun v => B v x) ⬝ᵥ W *ᵥ y = 0 := congrFun hy x
      rw [h3, map_zero, der_mulVec, hWD, zero_mulVec, zero_add] at h2
      exact h2.symm
    have h4 : ∀ (M : Matrix V (Fin k) K) (u : V → K),
        (M *ᵥ c) ⬝ᵥ u = ∑ x, c x * ((fun v => M v x) ⬝ᵥ u) := fun M u => by
      simp only [dotProduct, mulVec, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h4, h4, ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    rw [← mul_add]
    change c x * ((fun v => D (B v x)) ⬝ᵥ W *ᵥ y + _) = 0
    rw [h1, mul_zero]
  refine Prod.ext (funext fun e => ?_) (funext fun x => ?_)
  · induction e using Sym2.ind with
    | _ i i' =>
      change (B.map D *ᵥ α i) ⬝ᵥ (W *ᵥ B *ᵥ α i') + (B.map D *ᵥ α i') ⬝ᵥ (W *ᵥ B *ᵥ α i) = 0
      have h1 : ∀ c, Bᵀ *ᵥ W *ᵥ B *ᵥ c = 0 := fun c => by
        rw [mulVec_mulVec, mulVec_mulVec, hB, zero_mulVec]
      have h2 := hder (B *ᵥ α i') (α i) (h1 _)
      have h3 : (fun v => D ((B *ᵥ α i') v)) = B.map D *ᵥ α i' + B *ᵥ fun x => D (α i' x) :=
        der_mulVec D B (α i')
      rw [h3, mulVec_add, dotProduct_add, hsw (B *ᵥ α i) (B.map D *ᵥ α i'),
        hsw (B *ᵥ α i) (B *ᵥ _)] at h2
      have h4 : (B *ᵥ fun x => D (α i' x)) ⬝ᵥ W *ᵥ B *ᵥ α i = 0 := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h1, zero_dotProduct]
      rwa [h4, add_zero] at h2
  · change (B.map D *ᵥ a x.2) ⬝ᵥ (W *ᵥ z x.1) = 0
    have h2 := hder (z x.1) (a x.2) (hz _)
    rwa [hsw (B *ᵥ a x.2), ha, dotProduct_zero, add_zero] at h2

end Frame

theorem aeval_isotropic {K : Type*} [Field K] [Algebra ℂ K] {k : ℕ} (W : Matrix V V ℂ)
    (x : V × Fin k → K) (a b : Fin k) :
    aeval x (∑ j, (∑ i, X (i, a) * C (W i j)) * X (j, b) : MvPolynomial (V × Fin k) ℂ) =
      ((mat x)ᵀ * W.map (algebraMap ℂ K) * mat x) a b := by
  simp only [Matrix.mul_apply, transpose_apply, mat_apply, map_apply, map_sum, map_mul, aeval_X,
    aeval_C]

/-- **Lemma 7.**  Let `W` be a symmetric matrix of rank `ρ`.  The set of all `B` with `B^T W B = 0`
has codimension at least `c(ρ)`. -/
theorem dimVar_isotropic_le {k : ℕ} {W : Matrix V V ℂ} (hW : W.IsSymm) :
    ∃ t : ℕ, dimVar (isotropic k W) = t ∧ t + cod k W.rank ≤ Fintype.card V * k := by
  obtain ⟨κ, _, _, x, E, h1, h2, -, h4, -⟩ := exists_generic_point (X := isotropic k W)
    ⟨0, by
      have : mat (0 : V × Fin k → ℂ) = 0 := rfl
      change (mat 0)ᵀ * W * mat 0 = 0
      rw [this, Matrix.mul_zero]⟩ (J := Unit) (fun _ => 1) (fun _ _ => ⟨(), by simp⟩)
  refine ⟨#E, h1, ?_⟩
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  let W' : Matrix V V κ := W.map (algebraMap ℂ κ)
  have hW' : W'.IsSymm := hW.map _
  have hB : (mat x)ᵀ * W' * mat x = 0 := by
    ext a b
    rw [← aeval_isotropic]
    refine h2 _ fun w hw => ?_
    rw [aeval_isotropic]
    exact congrFun (congrFun hw a) b
  obtain ⟨j, l, m, α, a, z, f1, f2, f3, f4, f5, f6, f7, f8⟩ := exists_frame hW' hB
  rw [rank_map_field] at f2
  have h5 := cod_le (l := l) f3
  rw [f1, f2] at h5
  let Φ := frameMap W' (mat x) α a z
  have h6 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 (frameMap_surjective f4 f5 f6), finrank_top, finrank_frame,
    Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one] at h6
  let L : LinearMap.ker Φ →ₗ[κ] (E → κ) :=
    { toFun := fun M e => M.1 (e : V × Fin k).1 (e : V × Fin k).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Surjective L := fun w => by
    obtain ⟨D, hD⟩ := exists_derivation h4 w
    refine ⟨⟨(mat x).map D, frameMap_der D hW' ?_ hB f7 f8⟩, funext hD⟩
    ext i j
    simp [W']
  have h7 := LinearMap.finrank_le_finrank_of_surjective hL
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h7
  omega

/-- **Lemma 7**, for the components: every subset of `{B : B^T W B = 0}`, in particular every
irreducible component, has codimension at least `c(ρ)` in the space of all `n × k` matrices. -/
theorem dimVar_component_le {k : ℕ} {W : Matrix V V ℂ} (hW : W.IsSymm)
    {Y : Set (V × Fin k → ℂ)} (hY : Y ⊆ isotropic k W) :
    dimVar Y + (cod k W.rank : ℕ) ≤ (Fintype.card V * k : ℕ) := by
  obtain ⟨t, h1, h2⟩ := dimVar_isotropic_le (k := k) hW
  calc dimVar Y + (cod k W.rank : ℕ) ≤ (t : ℕ) + (cod k W.rank : ℕ) := by
        gcongr; rw [← h1]; exact dimVar_mono hY
    _ ≤ _ := by exact_mod_cast h2

/-! ## Lemma 8 -/

/-- A matrix `B` without a dependence: there is no `W ≠ 0` in `L_F` with `B^T W B = 0`. -/
def Good {K : Type*} [Field K] (F : SimpleGraph V) {k : ℕ} (B : Matrix V (Fin k) K) : Prop :=
  ∀ W ∈ symSpace K F, Bᵀ * W * B = 0 → W = 0

/-- Let `x` be a point over an extension field and `δ` a polynomial with `δ(x) ≠ 0`.  If every
specialization `w` of `x` with `δ(w) ≠ 0` lies in `Y`, then all polynomials that vanish on `Y`
vanish at `x`. -/
theorem vanish_of_specialization {σ : Type*} [Finite σ] {Y : Set (σ → ℂ)} {K : Type*} [Field K]
    [Algebra ℂ K] {x : σ → K} {δ : MvPolynomial σ ℂ} (hδ : aeval x δ ≠ 0)
    (h : ∀ w : σ → ℂ, (∀ p : MvPolynomial σ ℂ, aeval x p = 0 → aeval w p = 0) → aeval w δ ≠ 0 →
      w ∈ Y) : Y.Nonempty ∧ ∀ p ∈ vanishingIdeal ℂ Y, aeval x p = 0 := by
  let P : Ideal (MvPolynomial σ ℂ) := RingHom.ker (aeval (R := ℂ) x)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hI : vanishingIdeal ℂ (zeroLocus ℂ P) = P := IsPrime.vanishingIdeal_zeroLocus P
  constructor
  · by_contra hne
    have h1 : δ ∈ P := by
      rw [← hI]
      intro w hw
      by_contra h0
      exact hne ⟨w, h w hw h0⟩
    exact hδ h1
  · intro p hp
    have h1 : p * δ ∈ P := by
      rw [← hI]
      intro w hw
      rw [map_mul]
      by_cases h0 : aeval w δ = 0
      · rw [h0, mul_zero]
      · rw [hp w (h w hw h0), zero_mul]
    exact (hP.mem_or_mem h1).resolve_right hδ

/-- The rank does not increase under specialization. -/
theorem rank_specialization {m n K : Type*} [Fintype m] [Fintype n] [Field K] [Algebra ℂ K]
    {x : m × n → K} {w : m × n → ℂ}
    (h : ∀ p : MvPolynomial (m × n) ℂ, aeval x p = 0 → aeval w p = 0) :
    (mat w).rank ≤ (mat x).rank := by
  obtain ⟨e, f, h1⟩ := (le_rank_iff (mat w)).1 le_rfl
  refine (le_rank_iff (mat x)).2 ⟨e, f, fun h2 => h1 ?_⟩
  rw [← aeval_minor] at h2 ⊢
  exact h _ h2

theorem symSpace_specialization {K : Type*} [Field K] [Algebra ℂ K] {x : V × V → K}
    {w : V × V → ℂ} (h : ∀ p : MvPolynomial (V × V) ℂ, aeval x p = 0 → aeval w p = 0)
    (hx : mat x ∈ symSpace K F) : mat w ∈ symSpace ℂ F := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun i j hij => ?_⟩
  · have := h (X (j, i) - X (i, j)) (by
      rw [map_sub, aeval_X, aeval_X, sub_eq_zero]; exact hx.1.apply i j)
    rwa [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
  · have := h (X (i, j)) (by rw [aeval_X]; exact hx.2 i j hij)
    rwa [aeval_X] at this

/-- Points of `X_ρ` over an extension field are zeros of all polynomials that vanish on `X_ρ`. -/
theorem vanish_of_point {ρ : ℕ} {K : Type*} [Field K] [Algebra ℂ K] {x : V × V → K}
    (hx : mat x ∈ symSpace K F) (hr : (mat x).rank = ρ) :
    (Xset F ρ).Nonempty ∧ ∀ p ∈ vanishingIdeal ℂ (Xset F ρ), aeval x p = 0 := by
  obtain ⟨e, f, hef⟩ := (le_rank_iff (mat x)).1 hr.ge
  refine vanish_of_specialization (δ := ((mat X).submatrix e f).det) (by rwa [aeval_minor])
    fun w hw h0 => ⟨symSpace_specialization F hw hx, le_antisymm ?_ ?_⟩
  · exact (rank_specialization hw).trans_eq hr
  · exact (le_rank_iff _).2 ⟨e, f, by rwa [← aeval_minor]⟩

/-- The dimension count in the proof of **Lemma 8**: over a field that contains `ℂ` and enough
independent elements, the generic matrix has no dependence. -/
theorem good_generic {k : ℕ} (h : ∀ ρ, 1 ≤ ρ → (Xset F ρ).Nonempty →
    dimVar (Xset F ρ) ≤ (cod k ρ : ℕ)) {Ω : Type u} [Field Ω] [Algebra ℂ Ω]
    {y : Option (V × Fin k) → Ω} (hy : AlgebraicIndependent ℂ y) :
    Good F (mat fun x => y (some x)) := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  intro W₀ hW₀ hB₀
  by_contra hne
  obtain ⟨i₀, j₀, h0⟩ : ∃ i j, W₀ i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Matrix.ext hcon)
  set B := mat fun x => y (some x) with hBdef
  set t := y none with ht
  have ht0 : t ≠ 0 := hy.ne_zero none
  -- scale the dependence so that one entry is `t`
  let W : Matrix V V Ω := (t / W₀ i₀ j₀) • W₀
  have hW : W ∈ symSpace Ω F := Submodule.smul_mem _ _ hW₀
  have hB : Bᵀ * W * B = 0 := by
    simp only [W]; rw [Matrix.mul_smul, Matrix.smul_mul, hB₀, smul_zero]
  have hWt : W i₀ j₀ = t := by
    simp only [W, Matrix.smul_apply, smul_eq_mul]; exact div_mul_cancel₀ _ h0
  let x : V × V → Ω := fun e => W e.1 e.2
  have hx : mat x = W := rfl
  have hr1 : 1 ≤ W.rank := by
    rw [Nat.one_le_iff_ne_zero]
    intro h1
    have h2 : W = 0 := by
      have h3 : LinearMap.range W.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h1
      ext i j
      have h4 : W *ᵥ Pi.single j 1 = 0 := by
        have : W.mulVecLin (Pi.single j 1) ∈ LinearMap.range W.mulVecLin := ⟨_, rfl⟩
        rwa [h3, Submodule.mem_bot] at this
      rw [mulVec_single_one] at h4
      exact congrFun h4 i
    rw [h2] at hWt
    exact ht0 hWt.symm
  obtain ⟨hX, hvan⟩ := vanish_of_point F (x := x) hW rfl
  -- a maximal independent set of entries
  obtain ⟨E, hE, hmax⟩ := exists_max_image
    ((univ : Finset (V × V)).powerset.filter fun E : Finset (V × V) =>
      AlgebraicIndepOn ℂ x (E : Set (V × V))) card
    ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), by
      rw [coe_empty]
      exact (algebraicIndependent_empty_type_iff).2 (algebraMap ℂ Ω).injective⟩⟩
  have hEi := (mem_filter.1 hE).2
  have halg : ∀ e, IsAlgebraic (Algebra.adjoin ℂ (x '' (E : Set (V × V)))) (x e) := by
    intro e
    by_cases he : e ∈ E
    · exact isAlgebraic_algebraMap
        (⟨x e, Algebra.subset_adjoin ⟨e, he, rfl⟩⟩ : Algebra.adjoin ℂ (x '' (E : Set (V × V))))
    · by_contra htr
      have h1 : AlgebraicIndepOn ℂ x ((insert e E : Finset (V × V)) : Set (V × V)) := by
        rw [coe_insert]; exact hEi.insert htr
      have h2 := hmax (insert e E) (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), h1⟩)
      rw [card_insert_of_notMem he] at h2
      omega
  have hder : ∀ D : Derivation ℂ Ω Ω, (∀ e ∈ E, D (x e) = 0) → W.map D = 0 := fun D hD => by
    ext i j
    refine derivation_eq_zero D ?_ (halg (i, j))
    rintro _ ⟨e, he, rfl⟩
    exact hD e he
  -- the number of these entries is large
  obtain ⟨j, l, m, α, a, z, f1, f2, f3, f4, f5, f6, f7, f8⟩ := exists_frame hW.1 hB
  have h5 := cod_le (l := l) f3
  rw [f1, f2] at h5
  let Φ := frameMap W B α a z
  have hΦ : ∀ v, ∃ D : Derivation ℂ Ω Ω, (Φ (B.map D), D t) = v := by
    rintro ⟨v, s⟩
    obtain ⟨B', hB'⟩ := frameMap_surjective f4 f5 f6 v
    obtain ⟨D, hD⟩ := exists_derivation hy fun o => o.elim s fun e => B' e.1 e.2
    have h6 : B.map D = B' := by ext i c; exact hD (some (i, c))
    exact ⟨D, Prod.ext (by rw [h6]; exact hB') (hD none)⟩
  let b := Module.finBasis Ω (((Sym2 (Fin j) → Ω) × (Fin m × Fin l → Ω)) × Ω)
  choose D hD using fun s => hΦ (b s)
  have hli : LinearIndependent Ω fun s => (fun e : E => D s (x e)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D' : Derivation ℂ Ω Ω := ∑ s, c s • D s
    have hD' : ∀ w, D' w = ∑ s, c s * D s w := fun w => by
      let ev : Derivation ℂ Ω Ω →+ Ω :=
        { toFun := fun D => D w, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_sum ev (fun s => c s • D s) univ
    have h6 : W.map D' = 0 := hder D' fun e he => by
      have := congrFun hc ⟨e, he⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [hD']; exact this
    have h7 : D' t = 0 := by
      have := congrFun (congrFun h6 i₀) j₀
      rwa [map_apply, hWt] at this
    have h8 : Φ (B.map D') = 0 := frameMap_der D' hW.1 h6 hB f7 f8
    have h9 : B.map D' = ∑ s, c s • B.map (D s) := by
      ext i r
      rw [map_apply, hD', Matrix.sum_apply]; rfl
    have h10 : ∑ s, c s • b s = 0 := by
      simp only [← hD]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        rw [h9, map_sum] at h8
        simpa only [map_smul, Prod.fst_zero] using h8
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        rw [← hD', h7]
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c h10
  have h6 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_prod, finrank_frame, finrank_self,
    finrank_fintype_fun_eq_card, Fintype.card_coe] at h6
  -- the dimension of the set of matrices of this rank
  have h7 : ((#E : ℕ) : WithBot ℕ∞) ≤ dimVar (Xset F W.rank) := by
    let ε := E.equivFin.symm
    refine le_dim (aeval (R := ℂ) x) hvan (z := fun s => x (ε s))
      (fun s => ⟨X (ε s : V × V), aeval_X _ _⟩) ?_
    exact (AlgebraicIndependent.comp hEi ε ε.injective)
  have h8 := h7.trans (h _ hr1 hX)
  have h9 : #E ≤ cod k W.rank := by exact_mod_cast h8
  omega

end BoundedDegreeComplementRigidity
