import Conjectures.ZanelloGorensteinInterval.Pairing
import Conjectures.GorensteinFourSI.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Contraction by a general linear form

Let `E` be a space of forms of degree `D` over a field of characteristic zero. For a general linear
form `X` the dimensions of the spaces `X ^ (D - l) E` and of the kernels of the contraction by `X`
on them are Hilbert functions of standard graded algebras in the degrees up to `D`.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply con_mul con_comm con_mem form_eq_zero ann
  hilbertFunction hilbertFunction_add finrank_pol finrank_add_perp perp con_eq_zero_of_lt
  ann_isHomogeneous finite_of_le_form)
open ZanelloLevelFirstHalf (finrank_map_add pol_mul_pol pol_zero mul_mem_pol)
open GorensteinHilbertMinima (deg cnt shad exists_lowerSet)
open GorensteinFourSI (outside outside_isHomogeneous hilbertFunction_outside
  shad_hilbertFunction_le)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

section Families

variable {σ τ V : Type*} [AddCommGroup V] [Module K V]

/-- The values of a functional on the powers of a linear family are polynomials. -/
theorem exists_pow_eval [Fintype τ] (ψ : Fun σ K) (L : MvPolynomial σ K) (Y : τ → MvPolynomial σ K)
    (n : ℕ) : ∀ g : MvPolynomial σ K, ∃ p : MvPolynomial τ K, ∀ a : τ → K,
      eval a p = ψ ((L + ∑ i, a i • Y i) ^ n * g) := by
  induction n with
  | zero => exact fun g => ⟨C (ψ g), fun a => by rw [eval_C, pow_zero, one_mul]⟩
  | succ n ih =>
    intro g
    obtain ⟨p, hp⟩ := ih (L * g)
    choose q hq using fun i => ih (Y i * g)
    refine ⟨p + ∑ i, X i * q i, fun a => ?_⟩
    rw [map_add, map_sum, hp, pow_succ, mul_assoc, add_mul, mul_add, map_add, Finset.sum_mul,
      Finset.mul_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_X, hq, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]

/-- Linear independence is an open condition in a polynomial family. -/
theorem exists_independent {ι : Type*} [Finite ι] {w : ι → (τ → K) → V}
    (hw : ∀ (φ : V →ₗ[K] K) (i : ι), ∃ p : MvPolynomial τ K, ∀ a, eval a p = φ (w i a))
    {a₀ : τ → K} (h : LinearIndependent K fun i => w i a₀) :
    ∃ Q : MvPolynomial τ K, eval a₀ Q ≠ 0 ∧
      ∀ a, eval a Q ≠ 0 → LinearIndependent K fun i => w i a := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  have hgu : ∀ i, g (w i a₀) = Pi.single i 1 := by
    intro i
    simpa using LinearMap.congr_fun hg (Pi.single i 1)
  choose p hp using fun i j => hw (LinearMap.proj j ∘ₗ g) i
  have hdet : ∀ a, eval a (Matrix.of p).det = (Matrix.of fun i => g (w i a)).det := by
    intro a
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hp i j a
  refine ⟨(Matrix.of p).det, ?_, fun a ha => ?_⟩
  · rw [hdet]
    have : (Matrix.of fun i => g (w i a₀)) = 1 := by
      ext i j
      rw [Matrix.of_apply, hgu, Matrix.one_apply, Pi.single_apply]
      exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · rw [hdet] at ha
    exact LinearIndependent.of_comp g (Matrix.linearIndependent_rows_of_det_ne_zero ha)

theorem exists_eval_ne [Infinite K] {Q : MvPolynomial τ K} (hQ : Q ≠ 0) : ∃ a, eval a Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun a => by rw [h, map_zero])

/-- A basis of the image of a finite-dimensional space lifts to the space. -/
theorem exists_lift_basis {V' : Type*} [AddCommGroup V'] [Module K V'] (U : Submodule K V)
    [FiniteDimensional K U] (f : V →ₗ[K] V') : ∃ y : Fin (finrank K (U.map f)) → V,
      (∀ i, y i ∈ U) ∧ LinearIndependent K fun i => f (y i) := by
  let b := finBasis K (U.map f)
  choose y hy hyb using fun i => (b i).2
  have h1 : (fun i => f (y i)) = (U.map f).subtype ∘ b := funext hyb
  refine ⟨y, hy, ?_⟩
  rw [h1]
  exact b.linearIndependent.map' _ (Submodule.ker_subtype _)

end Families

section Contraction

variable {n D : ℕ} {E : Submodule K (Fun (Fin n) K)}

/-- The linear form with coefficients `a`. -/
noncomputable def linForm (a : Fin n → K) : MvPolynomial (Fin n) K := ∑ i, a i • X i

theorem linForm_mem (a : Fin n → K) : linForm a ∈ Pol (Fin n) K 1 :=
  sum_mem fun i _ => smul_mem _ _ (isHomogeneous_X K i)

theorem exists_linForm {Y : MvPolynomial (Fin n) K} (hY : Y ∈ Pol (Fin n) K 1) :
    ∃ a, linForm a = Y := by
  rw [Pol, homogeneousSubmodule_one_eq_span_X] at hY
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hY

/-- The space `X ^ (D - l) E` of forms of degree `l`. -/
noncomputable def contractions (E : Submodule K (Fun (Fin n) K)) (D : ℕ)
    (X : MvPolynomial (Fin n) K) (l : ℕ) : Submodule K (Fun (Fin n) K) := E.map (con (X ^ (D - l)))

/-- The kernel of the contraction by `X` on `X ^ (D - l) E`. -/
noncomputable def contractionKer (E : Submodule K (Fun (Fin n) K)) (D : ℕ)
    (X : MvPolynomial (Fin n) K) (l : ℕ) : Submodule K (Fun (Fin n) K) :=
  contractions E D X l ⊓ LinearMap.ker (con X)

/-- All powers of `X` up to the exponent `D` have the maximal rank on `E`. -/
def MaximalRanks (E : Submodule K (Fun (Fin n) K)) (D : ℕ) (X : MvPolynomial (Fin n) K) : Prop :=
  ∀ m ≤ D, ∀ Y ∈ Pol (Fin n) K 1, finrank K (E.map (con (Y ^ m))) ≤ finrank K (E.map (con (X ^ m)))

/-- The maximal ranks occur on a nonempty open set. -/
theorem exists_maximalRanks [FiniteDimensional K E] (D : ℕ) :
    ∃ Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧ ∀ a, eval a Q ≠ 0 → MaximalRanks E D (linForm a) := by
  have key : ∀ m : ℕ, ∃ Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧ ∀ a, eval a Q ≠ 0 →
      ∀ Y ∈ Pol (Fin n) K 1,
        finrank K (E.map (con (Y ^ m))) ≤ finrank K (E.map (con (linForm a ^ m))) := by
    intro m
    obtain ⟨a₀, h0⟩ : ∃ a₀ : Fin n → K, ∀ a : Fin n → K,
        finrank K (E.map (con (linForm a ^ m))) ≤ finrank K (E.map (con (linForm a₀ ^ m))) := by
      have hb : BddAbove (Set.range fun a : Fin n → K =>
          finrank K (E.map (con (linForm a ^ m)))) :=
        ⟨finrank K E, by rintro _ ⟨a, rfl⟩; exact Submodule.finrank_map_le _ _⟩
      obtain ⟨a₀, h0⟩ := Nat.sSup_mem (Set.range_nonempty _) hb
      exact ⟨a₀, fun a => (le_csSup hb ⟨a, rfl⟩).trans h0.ge⟩
    obtain ⟨y, hy, hli⟩ := exists_lift_basis E (con (linForm a₀ ^ m))
    obtain ⟨Q, hQ, hQa⟩ := exists_independent (w := fun i a => con (linForm a ^ m) (y i))
      (fun φ i => by
        obtain ⟨p, hp⟩ := exists_pow_eval (φ ∘ₗ con.flip (y i)) 0 (fun i : Fin n => X i) m 1
        refine ⟨p, fun a => ?_⟩
        rw [hp, zero_add, mul_one]
        rfl) hli
    refine ⟨Q, fun h => hQ (by rw [h, map_zero]), fun a ha Y hY => ?_⟩
    obtain ⟨a', rfl⟩ := exists_linForm hY
    refine (h0 a').trans ?_
    have h2 : LinearIndependent K fun i =>
        (⟨con (linForm a ^ m) (y i), y i, hy i, rfl⟩ : E.map (con (linForm a ^ m))) :=
      LinearIndependent.of_comp (E.map (con (linForm a ^ m))).subtype (hQa a ha)
    have h3 := h2.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h3
  choose Q hQ hQa using key
  refine ⟨∏ m ∈ Finset.range (D + 1), Q m, Finset.prod_ne_zero_iff.2 fun m _ => hQ m,
    fun a ha m hm => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  exact hQa m a (ha m (Finset.mem_range.2 (by omega)))

/-- **Differentiation of a kernel.** If `X ^ (m + 1)` has the maximal rank on `E` and annihilates
`f` in `E`, then the contraction of `X ^ m f` by any linear form belongs to `X ^ (m + 1) E`. -/
theorem con_mem_of_maximal [CharZero K] [FiniteDimensional K E] {X' Y : MvPolynomial (Fin n) K}
    {m : ℕ} (hX : X' ∈ Pol (Fin n) K 1) (hY : Y ∈ Pol (Fin n) K 1)
    (hmax : ∀ Z ∈ Pol (Fin n) K 1,
      finrank K (E.map (con (Z ^ (m + 1)))) ≤ finrank K (E.map (con (X' ^ (m + 1)))))
    {f : Fun (Fin n) K} (hf : f ∈ E) (hXf : con (X' ^ (m + 1)) f = 0) :
    con (Y * X' ^ m) f ∈ E.map (con (X' ^ (m + 1))) := by
  classical
  by_contra hno
  obtain ⟨y, hy, hli⟩ := exists_lift_basis E (con (X' ^ (m + 1)))
  have hsp : span K (Set.range fun i => con (X' ^ (m + 1)) (y i)) ≤ E.map (con (X' ^ (m + 1))) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, hy i, rfl⟩
  -- the pencil and its divided difference
  let Z : (Unit → K) → MvPolynomial (Fin n) K := fun a => X' + ∑ i, a i • Y
  have hZ : ∀ a, Z a = X' + a () • Y := fun a => by simp only [Z, Finset.univ_unique,
    Finset.sum_singleton, PUnit.default_eq_unit]
  let S : (Unit → K) → MvPolynomial (Fin n) K := fun a =>
    ∑ j ∈ Finset.range (m + 1), Z a ^ j * (X' ^ (m - j) * Y)
  have hS : ∀ a, a () • S a = Z a ^ (m + 1) - X' ^ (m + 1) := by
    intro a
    rw [← geom_sum₂_mul (Z a) X' (m + 1), hZ, add_sub_cancel_left, ← hZ, mul_smul_comm,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_cancel, mul_assoc]
  have hZ0 : Z 0 = X' := by rw [hZ, Pi.zero_apply, zero_smul, add_zero]
  have hS0 : S 0 = ((m + 1 : ℕ) : K) • (Y * X' ^ m) := by
    simp only [S, hZ0]
    rw [Finset.sum_congr rfl (g := fun _ => Y * X' ^ m), Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
    intro j hj
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hj)),
      mul_comm]
  let w : Option (Fin (finrank K (E.map (con (X' ^ (m + 1)))))) → (Unit → K) → Fun (Fin n) K :=
    fun o a => o.elim (con (S a) f) fun i => con (Z a ^ (m + 1)) (y i)
  have hw0 : LinearIndependent K fun o => w o 0 := by
    refine linearIndependent_option.2 ⟨?_, fun h => hno ?_⟩
    · change LinearIndependent K fun i => con (Z 0 ^ (m + 1)) (y i)
      rw [hZ0]
      exact hli
    · have h2 : con (S 0) f ∈ E.map (con (X' ^ (m + 1))) := by
        refine hsp ?_
        have h3 : (fun i => con (X' ^ (m + 1)) (y i)) = fun i => w (some i) 0 := by
          funext i
          change _ = con (Z 0 ^ (m + 1)) (y i)
          rw [hZ0]
        rw [h3]
        exact h
      rw [hS0, map_smul, LinearMap.smul_apply] at h2
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m.succ_ne_zero)).1 h2
  obtain ⟨Q, hQ, hQa⟩ := exists_independent (w := w) (fun φ o => by
    rcases o with _ | i
    · choose p hp using fun j => exists_pow_eval (φ ∘ₗ con.flip f) X' (fun _ : Unit => Y) j
        (X' ^ (m - j) * Y)
      refine ⟨∑ j ∈ Finset.range (m + 1), p j, fun a => ?_⟩
      have h1 : φ (con (S a) f) = ∑ j ∈ Finset.range (m + 1),
          (φ ∘ₗ con.flip f) (Z a ^ j * (X' ^ (m - j) * Y)) := by
        rw [← map_sum]
        rfl
      rw [map_sum]
      exact (Finset.sum_congr rfl fun j _ => hp j a).trans h1.symm
    · obtain ⟨p, hp⟩ := exists_pow_eval (φ ∘ₗ con.flip (y i)) X' (fun _ : Unit => Y) (m + 1) 1
      refine ⟨p, fun a => ?_⟩
      rw [hp, mul_one]
      rfl) hw0
  have hinf : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨a, ha⟩ := exists_eval_ne (Q := Q * X ()) (mul_ne_zero
    (fun h => hQ (by rw [h, map_zero])) (X_ne_zero _))
  rw [map_mul, eval_X] at ha
  have ha0 := right_ne_zero_of_mul ha
  have hZa : Z a ∈ Pol (Fin n) K 1 := by
    rw [hZ]
    exact add_mem hX (smul_mem _ _ hY)
  have hmem : ∀ o, w o a ∈ E.map (con (Z a ^ (m + 1))) := by
    rintro (_ | i)
    · refine ⟨(a ())⁻¹ • f, smul_mem _ _ hf, ?_⟩
      change _ = con (S a) f
      have h1 : Z a ^ (m + 1) = a () • S a + X' ^ (m + 1) := by rw [hS, sub_add_cancel]
      rw [map_smul, h1, map_add, LinearMap.add_apply, hXf, add_zero, map_smul,
        LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    · exact ⟨y i, hy i, rfl⟩
  have h1 : LinearIndependent K fun o => (⟨w o a, hmem o⟩ : E.map (con (Z a ^ (m + 1)))) :=
    LinearIndependent.of_comp (E.map (con (Z a ^ (m + 1)))).subtype
      (hQa a (left_ne_zero_of_mul ha))
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_fin] at h2
  have := hmax _ hZa
  omega

/-- Spaces of forms that are closed under contraction have the dimensions of a graded algebra. -/
theorem exists_ideal_of_closed {B : ℕ → Submodule K (Fun (Fin n) K)}
    (hB : ∀ l ≤ D, B l ≤ Form (Fin n) K l)
    (hcl : ∀ a l, l + a ≤ D → ∀ u ∈ Pol (Fin n) K a, ∀ G ∈ B (l + a), con u G ∈ B l) :
    ∃ I : Ideal (MvPolynomial (Fin n) K),
      I.IsHomogeneous (homogeneousSubmodule (Fin n) K) ∧
        ∀ l ≤ D, hilbertFunction I l = finrank K (B l) := by
  refine ⟨⨅ i : Fin (D + 1), ann (B i), Ideal.IsHomogeneous.iInf fun i =>
    ann_isHomogeneous (hB i (by omega)), fun l hl => ?_⟩
  have h1 := hilbertFunction_add (⨅ i : Fin (D + 1), ann (B i)) l
  have h2 := finrank_add_perp (hB l hl)
  have h3 : Pol (Fin n) K l ⊓ (⨅ i : Fin (D + 1), ann (B i)).restrictScalars K = perp l (B l) := by
    ext g
    refine and_congr_right fun hg => ?_
    change g ∈ (⨅ i : Fin (D + 1), ann (B i)) ↔ g ∈ (B l).dualCoannihilator
    rw [Ideal.mem_iInf, mem_dualCoannihilator]
    constructor
    · intro h G hG
      have := LinearMap.congr_fun (h ⟨l, by omega⟩ G hG) 1
      rwa [con_apply, mul_one] at this
    · intro h i G hG
      have hG' := hB i (by omega) hG
      rcases lt_or_ge (i : ℕ) l with hi | hi
      · exact con_eq_zero_of_lt hG' hi hg
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hi
        rw [ha] at hG hG'
        refine form_eq_zero (con_mem hG' hg rfl) fun u hu => ?_
        rw [con_apply, mul_comm]
        exact h _ (hcl a l (by omega) u hu G hG)
  rw [h3] at h1
  omega

/-- The partial sums of a Hilbert function form a Hilbert function: adjoin one free variable. -/
theorem exists_ideal_sum {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (D : ℕ) :
    ∃ (m : ℕ) (J : Ideal (MvPolynomial (Fin m) K)),
      J.IsHomogeneous (homogeneousSubmodule (Fin m) K) ∧
        ∀ l ≤ D, hilbertFunction J l = ∑ a ∈ Finset.range (l + 1), hilbertFunction I a := by
  classical
  have h0 : hilbertFunction I 0 ≤ 1 := by
    have := hilbertFunction_add I 0
    rw [finrank_pol, Nat.multichoose_zero_right] at this
    omega
  obtain ⟨V, O, hO, -, hc⟩ := exists_lowerSet (D := D) h0 fun l _ => shad_hilbertFunction_le hI l
  let O' : Finset (Fin (V + 1) → ℕ) :=
    ((Finset.range (D + 1) ×ˢ O).image fun x => Fin.cons x.1 x.2).filter fun m => deg m ≤ D
  have hdeg : ∀ (a : ℕ) (m : Fin V → ℕ), deg (Fin.cons a m : Fin (V + 1) → ℕ) = a + deg m :=
    fun a m => by rw [deg, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rfl
  have hO' : ∀ (a : ℕ) (m : Fin V → ℕ),
      (Fin.cons a m : Fin (V + 1) → ℕ) ∈ O' ↔ m ∈ O ∧ a + deg m ≤ D := by
    intro a m
    rw [Finset.mem_filter, hdeg]
    refine and_congr_left fun h => ?_
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, h1⟩
      obtain ⟨-, rfl⟩ := Fin.cons_injective2 h1
      exact (Finset.mem_product.1 hx).2
    · exact fun h1 => ⟨(a, m), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), h1⟩, rfl⟩
  have hlow : IsLowerSet (O' : Set (Fin (V + 1) → ℕ)) := by
    intro m' m hm hm'
    rw [← Fin.cons_self_tail m, ← Fin.cons_self_tail m'] at *
    rw [Finset.mem_coe, hO'] at hm' ⊢
    have h1 : Fin.tail m ≤ Fin.tail m' := fun i => by simpa using hm i.succ
    have h2 : m 0 ≤ m' 0 := by simpa using hm 0
    have h3 : deg (Fin.tail m) ≤ deg (Fin.tail m') := Finset.sum_le_sum fun i _ => h1 i
    exact ⟨hO h1 hm'.1, by omega⟩
  refine ⟨V + 1, outside K O', outside_isHomogeneous O', fun l hl => ?_⟩
  rw [hilbertFunction_outside hlow]
  have h1 : cnt O' l = (O.filter fun m => deg m < l + 1).card := by
    symm
    refine Finset.card_bij (fun m _ => Fin.cons (l - deg m) m) (fun m hm => ?_)
      (fun m _ m' _ h => (Fin.cons_injective2 h).2) fun m hm => ?_
    · rw [Finset.mem_filter] at hm
      rw [Finset.mem_filter, hO', hdeg]
      exact ⟨⟨hm.1, by omega⟩, by omega⟩
    · rw [← Fin.cons_self_tail m, Finset.mem_filter, hO', hdeg] at hm
      refine ⟨Fin.tail m, Finset.mem_filter.2 ⟨hm.1.1, by omega⟩, ?_⟩
      conv_rhs => rw [← Fin.cons_self_tail m]
      congr 1
      omega
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := deg) (t := Finset.range (l + 1))
    fun m hm => Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hm).2)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  rw [← hc a (by omega), cnt, Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun m _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- **The contraction observation.** Let `E` be a nonzero space of forms of degree `D` in finitely
many variables over a field of characteristic zero. There is a nonzero polynomial `Q` in the
coefficients of a linear form with the following property. If `Q` does not vanish at the linear form
`X`, then the dimensions of `X ^ (D - l) E` and of the kernel of `X` on this space are, for
`0 ≤ l ≤ D`, Hilbert functions of standard graded algebras, and both equal one for `l = 0`. -/
theorem contraction_observation [CharZero K] (hE : E ≤ Form (Fin n) K D) (h0 : E ≠ ⊥) :
    ∃ Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧ ∀ a, eval a Q ≠ 0 →
      finrank K (contractionKer E D (linForm a) 0) = 1 ∧
      finrank K (contractions E D (linForm a) 0) = 1 ∧
      (∃ I : Ideal (MvPolynomial (Fin n) K),
        I.IsHomogeneous (homogeneousSubmodule (Fin n) K) ∧
          ∀ l ≤ D, hilbertFunction I l = finrank K (contractionKer E D (linForm a) l)) ∧
      ∃ (m : ℕ) (J : Ideal (MvPolynomial (Fin m) K)),
        J.IsHomogeneous (homogeneousSubmodule (Fin m) K) ∧
          ∀ l ≤ D, hilbertFunction J l = finrank K (contractions E D (linForm a) l) := by
  have f0 := finite_of_le_form hE
  obtain ⟨Q, hQ, hQa⟩ := exists_maximalRanks (E := E) D
  refine ⟨Q, hQ, fun a ha => ?_⟩
  have hmax := hQa a ha
  have hX := linForm_mem a
  generalize linForm a = X' at hmax hX
  have hT : ∀ l ≤ D, contractions E D X' l ≤ Form (Fin n) K l := by
    rintro l hl _ ⟨f, hf, rfl⟩
    refine con_mem (hE hf) ?_ (Nat.sub_add_cancel hl)
    rw [← ZanelloLevelFirstHalf.pol_one_pow]
    exact Submodule.pow_mem_pow _ hX _
  have hB : ∀ l ≤ D, contractionKer E D X' l ≤ Form (Fin n) K l := fun l hl =>
    inf_le_left.trans (hT l hl)
  have hstep : ∀ l, l + 1 ≤ D → ∀ Y ∈ Pol (Fin n) K 1, ∀ G ∈ contractionKer E D X' (l + 1),
      con Y G ∈ contractionKer E D X' l := by
    rintro l hl Y hY _ ⟨⟨f, hf, rfl⟩, hG⟩
    obtain ⟨m, hm⟩ : ∃ m, D = l + 1 + m := Nat.exists_eq_add_of_le hl
    have h1 : D - (l + 1) = m := by omega
    have h2 : D - l = m + 1 := by omega
    rw [h1] at hG ⊢
    have hG' : con (X' ^ (m + 1)) f = 0 := by
      rw [pow_succ', con_mul]
      exact hG
    refine ⟨?_, ?_⟩
    · rw [contractions, h2, ← con_mul]
      exact con_mem_of_maximal hX hY (hmax (m + 1) (by omega)) hf hG'
    · change con X' (con Y (con (X' ^ m) f)) = 0
      rw [con_comm, ← con_mul X', ← pow_succ', hG', map_zero]
  have hcl : ∀ a l, l + a ≤ D → ∀ u ∈ Pol (Fin n) K a, ∀ G ∈ contractionKer E D X' (l + a),
      con u G ∈ contractionKer E D X' l := by
    intro a
    induction a with
    | zero =>
      intro l _ u hu G hG
      rw [pol_zero, Submodule.mem_one] at hu
      obtain ⟨b, rfl⟩ := hu
      rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        ZanelloLevelInterval.con_one]
      exact smul_mem _ _ hG
    | succ a ih =>
      intro l hl u hu G hG
      rw [← pol_mul_pol] at hu
      induction hu using Submodule.mul_induction_on' with
      | mem_mul_mem p hp q hq =>
        rw [con_mul]
        exact ih l (by omega) p hp _ (hstep (l + a) (by omega) q hq G hG)
      | add x _ y _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  have hsum : ∀ l ≤ D, finrank K (contractions E D X' l) =
      ∑ a ∈ Finset.range (l + 1), finrank K (contractionKer E D X' a) := by
    intro l
    induction l with
    | zero =>
      intro _
      have h1 : contractionKer E D X' 0 = contractions E D X' 0 :=
        inf_eq_left.2 fun G hG => con_eq_zero_of_lt (hT 0 (Nat.zero_le _) hG) Nat.zero_lt_one hX
      rw [zero_add, Finset.sum_range_one, h1]
    | succ l ih =>
      intro hl
      have f1 := finite_of_le_form (hT (l + 1) hl)
      have h1 := finrank_map_add (contractions E D X' (l + 1)) (con X')
      have h2 : (contractions E D X' (l + 1)).map (con X') = contractions E D X' l := by
        rw [contractions, contractions, ← Submodule.map_comp]
        congr 1
        refine LinearMap.ext fun f => ?_
        rw [LinearMap.comp_apply, ← con_mul, ← pow_succ', show D - (l + 1) + 1 = D - l by omega]
      rw [h2, ih (by omega)] at h1
      rw [Finset.sum_range_succ, ← h1]
      rfl
  have hone : finrank K (contractionKer E D X' 0) = 1 := by
    have h1 := finrank_add_perp (hB 0 (Nat.zero_le D))
    rw [finrank_pol, Nat.multichoose_zero_right] at h1
    have h2 : finrank K (contractionKer E D X' 0) ≠ 0 := by
      intro h2
      have f1 := finite_of_le_form (hB 0 (Nat.zero_le D))
      have h3 : ∀ l ≤ D, contractionKer E D X' l = ⊥ := by
        intro l
        induction l with
        | zero => exact fun _ => Submodule.finrank_eq_zero.1 h2
        | succ l ih =>
          intro hl
          rw [eq_bot_iff]
          intro G hG
          refine form_eq_zero (hB _ hl hG) fun g hg => ?_
          rw [← pol_mul_pol] at hg
          induction hg using Submodule.mul_induction_on' with
          | mem_mul_mem p _ q hq =>
            have h4 := hstep l hl q hq G hG
            rw [ih (by omega), Submodule.mem_bot] at h4
            have h5 := LinearMap.congr_fun h4 p
            rwa [con_apply, mul_comm] at h5
          | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
      have h4 := hsum D le_rfl
      rw [Finset.sum_eq_zero fun l hl => by
        rw [h3 l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)), finrank_bot]] at h4
      have h5 : contractions E D X' D = E := by
        rw [contractions, Nat.sub_self, pow_zero]
        convert Submodule.map_id E
        exact LinearMap.ext fun F => ZanelloLevelInterval.con_one F
      rw [h5] at h4
      exact h0 (Submodule.finrank_eq_zero.1 h4)
    omega
  obtain ⟨I, hI, hIB⟩ := exists_ideal_of_closed hB hcl
  obtain ⟨m, J, hJ, hJI⟩ := exists_ideal_sum hI D
  refine ⟨hone, ?_, ⟨I, hI, hIB⟩, m, J, hJ, fun l hl => ?_⟩
  · rw [hsum 0 (Nat.zero_le D), zero_add, Finset.sum_range_one, hone]
  · rw [hJI l hl, hsum l hl]
    exact Finset.sum_congr rfl fun a ha => hIB a (by have := Finset.mem_range.1 ha; omega)

end Contraction

end ZanelloGorensteinInterval
