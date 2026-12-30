import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Derivations and tangent vectors

The text differentiates analytic curves in the variety of matrices of a given rank.  Here a tangent
vector at a generic point is the matrix of the values of a derivation of the field of coordinates.

* `exists_derivation`: algebraically independent elements have a derivation with prescribed values.
* `Tan F W`: the symmetric matrices supported on `F` that satisfy (4.1) for all pairs `(S, T)`.
* `map_mem_Tan`: the values of a derivation on the entries of `W` lie in `Tan F W`.
* `exists_frame`, `frameMap_surjective`: the linear algebra behind the codimension `f(j)` of
  Lemma 7.
-/

open Finset Module Matrix

namespace BoundedDegreeComplementRigidity

set_option linter.unusedSectionVars false

/-! ## Derivations with prescribed values -/

section Derivation

open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_derivation_basis {s : Set K} (hs : IsTranscendenceBasis k ((↑) : s → K))
    (w : s → K) : ∃ D : Derivation k K K, ∀ i : s, D i = w i := by
  set A := Algebra.adjoin k (Set.range ((↑) : s → K)) with hA
  have het : Algebra.FormallyEtale A K := by
    have := hs.isAlgebraic_field
    have h1 : Algebra.FormallyEtale A
        (IntermediateField.adjoin k (Set.range ((↑) : s → K))) :=
      .of_isLocalization (nonZeroDivisors _)
    have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range ((↑) : s → K))) K :=
      Algebra.FormallyEtale.of_isSeparable _ K
    exact .comp _ (IntermediateField.adjoin k (Set.range ((↑) : s → K))) _
  let e := hs.1.aevalEquiv
  let _ : Module (MvPolynomial s k) K := Module.compHom K (aeval ((↑) : s → K)).toRingHom
  have hsm : ∀ (f : MvPolynomial s k) (x : K), f • x = aeval ((↑) : s → K) f * x := fun _ _ => rfl
  have : IsScalarTower k (MvPolynomial s k) K := ⟨fun a b c => by
    rw [hsm, hsm, map_smul, smul_mul_assoc]⟩
  let D0 : Derivation k (MvPolynomial s k) K := mkDerivation k w
  let D1 : Derivation k A K := Derivation.mk' (D0.toLinearMap ∘ₗ e.symm.toLinearMap) (by
    intro a b
    change D0 (e.symm (a * b)) = a • D0 (e.symm b) + b • D0 (e.symm a)
    rw [map_mul, D0.leibniz, hsm, hsm]
    have h : ∀ a : A, aeval ((↑) : s → K) (e.symm a) = (a : K) := hs.1.aeval_repr
    rw [h, h]
    rfl)
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A K
  let L := (D1.liftKaehlerDifferential).liftBaseChange K
  let D : Derivation k K K := (L ∘ₗ E.symm.toLinearMap).compDer (KaehlerDifferential.D k K)
  refine ⟨D, fun i => ?_⟩
  have h1 : (i : K) = algebraMap A K (e (X i)) := by
    rw [hs.1.algebraMap_aevalEquiv, aeval_X]
  change L (E.symm (KaehlerDifferential.D k K (i : K))) = w i
  rw [h1, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [L, LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change D0 (e.symm (e (X i))) = w i
  rw [AlgEquiv.symm_apply_apply]
  exact mkDerivation_X k w i

/-- In characteristic 0, algebraically independent elements of a field have a derivation with
prescribed values. -/
theorem exists_derivation {ι : Type*} {t : ι → K} (ht : AlgebraicIndependent k t) (w : ι → K) :
    ∃ D : Derivation k K K, ∀ i, D (t i) = w i := by
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset
    (R := k) (A := K) (s := Set.range t) ht.coe_range
  have hinj : Function.Injective t := ht.injective
  obtain ⟨D, hD⟩ := exists_derivation_basis hb (fun x => Function.extend t w 0 x)
  exact ⟨D, fun i => by
    rw [hD ⟨t i, hs ⟨i, rfl⟩⟩]; exact hinj.extend_apply w 0 i⟩

/-- A derivation that vanishes on `s` vanishes on all elements that are algebraic over `k(s)`. -/
theorem derivation_eq_zero {s : Set K} (D : Derivation k K K) (h : ∀ x ∈ s, D x = 0) {y : K}
    (hy : IsAlgebraic (Algebra.adjoin k s) y) : D y = 0 := by
  have h1 : ∀ x ∈ Algebra.adjoin k s, D x = 0 := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap r => exact D.map_algebraMap r
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  let D' : Derivation (Algebra.adjoin k s) K K :=
    { toLinearMap :=
        { toFun := D
          map_add' := map_add D
          map_smul' := fun r x => by
            rw [Algebra.smul_def, D.leibniz]
            change (r : K) • D x + x • D (r : K) = _
            rw [h1 _ r.2, smul_zero, add_zero]; rfl }
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have : FaithfulSMul (Algebra.adjoin k s) K := inferInstance
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hchar : CharZero (Algebra.adjoin k s) := inferInstance
  obtain ⟨p, hp0, hp⟩ := hy
  -- a nonzero polynomial of least degree that vanishes at `y`
  obtain ⟨p, ⟨hp0, hp⟩, hmin⟩ := WellFounded.has_min
    (measure fun p : Polynomial (Algebra.adjoin k s) => p.natDegree).wf
    {p | p ≠ 0 ∧ Polynomial.aeval y p = 0} ⟨p, hp0, hp⟩
  have h2 : D' (Polynomial.aeval y p) = Polynomial.aeval y p.derivative • D' y :=
    D'.map_aeval p y
  rw [hp, map_zero] at h2
  rcases smul_eq_zero.1 h2.symm with h3 | h3
  · exfalso
    have hdeg : p.natDegree ≠ 0 := by
      intro h0
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 h0
      rw [Polynomial.aeval_C] at hp
      exact hp0 (by rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ K)).1 hp, map_zero])
    exact hmin p.derivative ⟨fun h0 => hdeg (Polynomial.derivative_eq_zero.1 h0),
      h3⟩ (Polynomial.natDegree_derivative_lt hdeg)
  · exact h3

end Derivation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Symmetric matrices supported on a graph -/

/-- `L_F`: the symmetric matrices with `W i j = 0` whenever `ij` is not an edge of `F`. -/
def symSpace (K : Type*) [Field K] (F : SimpleGraph V) : Submodule K (Matrix V V K) where
  carrier := {W | W.IsSymm ∧ ∀ i j, ¬ F.Adj i j → W i j = 0}
  add_mem' ha hb := ⟨ha.1.add hb.1, fun i j h => by
    rw [Matrix.add_apply, ha.2 i j h, hb.2 i j h, add_zero]⟩
  zero_mem' := ⟨Matrix.isSymm_zero, fun _ _ _ => rfl⟩
  smul_mem' c a ha := ⟨ha.1.smul c, fun i j h => by
    rw [Matrix.smul_apply, ha.2 i j h, smul_zero]⟩

section Field

variable {K : Type*} [Field K]

/-- The matrices `M` in `L_F` with `x^T M y = 0` for all `x` supported on `S` and `y` supported on
`T` with `x^T W[S,T] = 0` and `W[S,T] y = 0`: condition (4.1), for all pairs `(S, T)`. -/
def Tan (F : SimpleGraph V) (W : Matrix V V K) : Submodule K (Matrix V V K) where
  carrier := {M | M ∈ symSpace K F ∧ ∀ (S T : Finset V) (x y : V → K), (∀ i ∉ S, x i = 0) →
    (∀ i ∉ T, y i = 0) → (∀ j ∈ T, (x ᵥ* W) j = 0) → (∀ i ∈ S, (W *ᵥ y) i = 0) →
      x ⬝ᵥ M *ᵥ y = 0}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun S T x y h1 h2 h3 h4 => by
    rw [Matrix.add_mulVec, dotProduct_add, ha.2 S T x y h1 h2 h3 h4, hb.2 S T x y h1 h2 h3 h4,
      add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun S T x y _ _ _ _ => by rw [Matrix.zero_mulVec, dotProduct_zero]⟩
  smul_mem' c a ha := ⟨Submodule.smul_mem _ c ha.1, fun S T x y h1 h2 h3 h4 => by
    rw [Matrix.smul_mulVec, dotProduct_smul, ha.2 S T x y h1 h2 h3 h4, smul_zero]⟩

section Der

variable {k : Type*} [Field k] [Algebra k K]

theorem der_dot {ι : Type*} [Fintype ι] (D : Derivation k K K) (x y : ι → K) :
    D (x ⬝ᵥ y) = (fun i => D (x i)) ⬝ᵥ y + x ⬝ᵥ fun i => D (y i) := by
  simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem der_mulVec {ι κ : Type*} [Fintype κ] (D : Derivation k K K) (A : Matrix ι κ K)
    (y : κ → K) : (fun i => D ((A *ᵥ y) i)) = (A.map D) *ᵥ y + A *ᵥ fun i => D (y i) := by
  funext i
  exact der_dot D _ y

/-- The values of a derivation on the entries of `W` satisfy (4.1). -/
theorem map_mem_Tan {F : SimpleGraph V} {W : Matrix V V K} (hW : W ∈ symSpace K F)
    (D : Derivation k K K) : W.map D ∈ Tan F W := by
  refine ⟨⟨hW.1.map D, fun i j h => by rw [map_apply, hW.2 i j h, map_zero]⟩,
    fun S T x y hx hy h1 h2 => ?_⟩
  have h3 : x ⬝ᵥ W *ᵥ y = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i ∈ S
    · rw [h2 i hi, mul_zero]
    · rw [hx i hi, zero_mul]
  have h4 : (fun i => D (x i)) ⬝ᵥ W *ᵥ y = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i ∈ S
    · rw [h2 i hi, mul_zero]
    · change D (x i) * _ = 0
      rw [hx i hi, map_zero, zero_mul]
  have h5 : x ⬝ᵥ W *ᵥ (fun i => D (y i)) = 0 := by
    rw [dotProduct_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [h1 i hi, zero_mul]
    · change _ * D (y i) = 0
      rw [hy i hi, map_zero, mul_zero]
  have h6 := der_dot D x (W *ᵥ y)
  rwa [h3, map_zero, h4, zero_add, der_mulVec, dotProduct_add, h5, add_zero, eq_comm] at h6

end Der

/-! ## The frame of an isotropic tuple -/

/-- Linearly independent vectors have a vector with prescribed products. -/
theorem exists_dot {ι κ : Type*} [Fintype κ] {v : ι → κ → K} (h : LinearIndependent K v)
    (c : ι → K) : ∃ p : κ → K, ∀ i, p ⬝ᵥ v i = c i := by
  classical
  let b := Basis.extend h.linearIndepOn_id
  have hmem : ∀ i, v i ∈ h.linearIndepOn_id.extend (Set.subset_univ _) := fun i =>
    h.linearIndepOn_id.subset_extend _ ⟨i, rfl⟩
  let f : (κ → K) →ₗ[K] K := b.constr K fun x => Function.extend v c 0 x.1
  refine ⟨fun a => f (Pi.single a 1), fun i => ?_⟩
  have h1 : f (v i) = c i := by
    have : b ⟨v i, hmem i⟩ = v i := Basis.extend_apply_self _ _
    rw [← this, Basis.constr_basis]
    exact h.injective.extend_apply c 0 i
  rw [← h1, LinearMap.pi_apply_eq_sum_univ f (v i), dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 3
  ext b; simp [Pi.single_apply, eq_comm]

theorem linearIndependent_elim {ι ι' E E' : Type*} [Finite ι] [AddCommGroup E] [Module K E]
    [AddCommGroup E'] [Module K E'] {L : E →ₗ[K] E'} {α : ι → E} {a : ι' → E}
    (h1 : LinearIndependent K fun i => L (α i)) (h2 : LinearIndependent K a)
    (h3 : ∀ s, L (a s) = 0) : LinearIndependent K (Sum.elim α a) := by
  have := Fintype.ofFinite ι
  refine LinearIndependent.sum_type (h1.of_comp L) h2 ?_
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : Submodule.span K (Set.range a) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact h3 s
  have hx0 : L x = 0 := hle hx'
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  have := Fintype.linearIndependent_iff.1 h1 c (by simpa [map_sum, map_smul] using hx0)
  exact Finset.sum_eq_zero fun i _ => by rw [this i, zero_smul]

/-- For `B^T W B = 0` with `W B` of rank `j` there are bases that are adapted to the kernel and the
image of `W B`. -/
theorem exists_frame {k : ℕ} {W : Matrix V V K} (hW : W.IsSymm) {B : Matrix V (Fin k) K}
    (hB : Bᵀ * W * B = 0) : ∃ (j l m : ℕ) (α : Fin j → Fin k → K) (a : Fin l → Fin k → K)
      (z : Fin m → V → K), j + l = k ∧ j + m = W.rank ∧ j ≤ m ∧
      LinearIndependent K (Sum.elim α a) ∧ LinearIndependent K (fun i => W *ᵥ B *ᵥ α i) ∧
      LinearIndependent K (fun r => W *ᵥ z r) ∧ (∀ s, W *ᵥ B *ᵥ a s = 0) ∧
      ∀ r, Bᵀ *ᵥ W *ᵥ z r = 0 := by
  let L : (Fin k → K) →ₗ[K] (V → K) := (W * B).mulVecLin
  have hL : ∀ c, L c = W *ᵥ B *ᵥ c := fun c => by
    rw [mulVec_mulVec]; rfl
  let bR := Module.finBasis K (LinearMap.range L)
  choose α hα using fun i => LinearMap.mem_range.1 (bR i).2
  let bN := Module.finBasis K (LinearMap.ker L)
  let M : (V → K) →ₗ[K] (Fin k → K) := (Bᵀ * W).mulVecLin
  have hM : ∀ c, M c = Bᵀ *ᵥ W *ᵥ c := fun c => by
    rw [mulVec_mulVec]; rfl
  let Z := LinearMap.ker M
  let Y := Z.map W.mulVecLin
  let bY := Module.finBasis K Y
  have hY : ∀ r, ∃ z ∈ Z, W *ᵥ z = (bY r).1 := fun r => (bY r).2
  choose z hz1 hz2 using hY
  have hrank : finrank K (LinearMap.range L) = (W * B).rank := rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker M
  have h3 := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have h4 : finrank K (LinearMap.range M) = finrank K (LinearMap.range L) := by
    change (Bᵀ * W).rank = (W * B).rank
    rw [← rank_transpose (W * B), transpose_mul, hW.eq]
  have h5 : finrank K Y + finrank K (LinearMap.ker W.mulVecLin) = finrank K Z := by
    have h6 := LinearMap.finrank_range_add_finrank_ker (W.mulVecLin.domRestrict Z)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h6
    rw [← h6]
    congr 1
    have h7 : LinearMap.ker W.mulVecLin ≤ Z := by
      intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx
      rw [LinearMap.mem_ker, hM, hx, mulVec_zero]
    exact (Submodule.comapSubtypeEquivOfLe h7).finrank_eq.symm
  have h8 : finrank K (LinearMap.range W.mulVecLin) = W.rank := rfl
  have hle : LinearMap.range L ≤ Y := by
    rintro _ ⟨c, rfl⟩
    refine ⟨B *ᵥ c, ?_, (hL c).symm⟩
    change B *ᵥ c ∈ LinearMap.ker M
    rw [LinearMap.mem_ker, hM, mulVec_mulVec, mulVec_mulVec, hB, zero_mulVec]
  have h9 := Submodule.finrank_mono hle
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  refine ⟨finrank K (LinearMap.range L), finrank K (LinearMap.ker L), finrank K Y, α,
    fun s => (bN s).1, z, h1, ?_, h9, ?_, ?_, ?_, fun s => ?_, fun r => ?_⟩
  · change finrank K (LinearMap.range M) + finrank K Z = _ at h2
    omega
  · refine linearIndependent_elim (L := L) ?_ ?_ fun s => (bN s).2
    · have : (fun i => L (α i)) = (LinearMap.range L).subtype ∘ bR := funext hα
      rw [this]
      exact bR.linearIndependent.map' _ (Submodule.ker_subtype _)
    · exact bN.linearIndependent.map' (LinearMap.ker L).subtype (Submodule.ker_subtype _)
  · have : (fun i => W *ᵥ B *ᵥ α i) = (LinearMap.range L).subtype ∘ bR := by
      funext i; rw [← hL]; exact hα i
    rw [this]
    exact bR.linearIndependent.map' _ (Submodule.ker_subtype _)
  · have : (fun r => W *ᵥ z r) = Y.subtype ∘ bY := funext hz2
    rw [this]
    exact bY.linearIndependent.map' _ (Submodule.ker_subtype _)
  · rw [← hL]; exact (bN s).2
  · rw [← hM]; exact hz1 r

variable {k j l m : ℕ}

/-- The products that a change `B'` of `B` contributes to the equations of a frame. -/
def frameMap (W : Matrix V V K) (B : Matrix V (Fin k) K) (α : Fin j → Fin k → K)
    (a : Fin l → Fin k → K) (z : Fin m → V → K) :
    Matrix V (Fin k) K →ₗ[K] (Sym2 (Fin j) → K) × (Fin m × Fin l → K) where
  toFun B' := (fun e => Sym2.lift ⟨fun i i' => (B' *ᵥ α i) ⬝ᵥ (W *ᵥ B *ᵥ α i') +
    (B' *ᵥ α i') ⬝ᵥ (W *ᵥ B *ᵥ α i), fun i i' => add_comm _ _⟩ e,
    fun x => (B' *ᵥ a x.2) ⬝ᵥ (W *ᵥ z x.1))
  map_add' B₁ B₂ := by
    refine Prod.ext (funext fun e => ?_) (funext fun x => ?_)
    · induction e using Sym2.ind with
      | _ i i' => simp only [Sym2.lift_mk, Prod.fst_add, Pi.add_apply, add_mulVec,
          add_dotProduct]; ring
    · simp only [Prod.snd_add, Pi.add_apply, add_mulVec, add_dotProduct]
  map_smul' c B₁ := by
    refine Prod.ext (funext fun e => ?_) (funext fun x => ?_)
    · induction e using Sym2.ind with
      | _ i i' => simp only [Sym2.lift_mk, Prod.smul_fst, Pi.smul_apply, smul_mulVec,
          smul_dotProduct, RingHom.id_apply, smul_eq_mul]; ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_mulVec, smul_dotProduct, RingHom.id_apply]

theorem frameMap_surjective [CharZero K] {W : Matrix V V K} {B : Matrix V (Fin k) K}
    {α : Fin j → Fin k → K} {a : Fin l → Fin k → K} {z : Fin m → V → K}
    (h1 : LinearIndependent K (Sum.elim α a))
    (h2 : LinearIndependent K (fun i => W *ᵥ B *ᵥ α i))
    (h3 : LinearIndependent K (fun r => W *ᵥ z r)) :
    Function.Surjective (frameMap W B α a z) := by
  rintro ⟨τ, σ⟩
  choose p hp using fun i => exists_dot h2 fun i' => τ s(i, i') / 2
  choose q hq using fun s => exists_dot h3 fun r => σ (r, s)
  choose B' hB' using fun v : V => exists_dot h1 (Sum.elim (fun i => p i v) fun s => q s v)
  have e1 : ∀ i, (Matrix.of B') *ᵥ α i = p i := fun i => funext fun v => hB' v (.inl i)
  have e2 : ∀ s, (Matrix.of B') *ᵥ a s = q s := fun s => funext fun v => hB' v (.inr s)
  refine ⟨Matrix.of B', Prod.ext (funext fun e => ?_) (funext fun x => ?_)⟩
  · induction e using Sym2.ind with
    | _ i i' =>
      change (Matrix.of B' *ᵥ α i) ⬝ᵥ (W *ᵥ B *ᵥ α i') +
        (Matrix.of B' *ᵥ α i') ⬝ᵥ (W *ᵥ B *ᵥ α i) = τ s(i, i')
      rw [e1, e1, hp, hp, Sym2.eq_swap (a := i')]; ring
  · change (Matrix.of B' *ᵥ a x.2) ⬝ᵥ (W *ᵥ z x.1) = σ x
    rw [e2, hq]

theorem finrank_frame : finrank K ((Sym2 (Fin j) → K) × (Fin m × Fin l → K)) =
    (j + 1).choose 2 + m * l := by
  rw [Module.finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

end Field

end BoundedDegreeComplementRigidity
