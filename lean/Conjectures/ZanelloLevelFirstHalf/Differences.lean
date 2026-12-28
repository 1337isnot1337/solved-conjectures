import Conjectures.ZanelloLevelFirstHalf.Level
import Conjectures.GorensteinHilbertMinima.OrderIdeal

/-!
# The first differences in the first half

The first differences of the Hilbert function of a level algebra in three variables form an
O-sequence through degree `(e + 1) / 2`. The proof applies Theorem 1 with `t = 1` to the matrices of
the multiplication by the three variables.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol gradedPiece hilbertFunction IsLevelAlgebra)
open GorensteinHilbertMinima (E act cnt growth le_growth_iff shad_cnt_le stepMap Commuting Generated
  stdSet stdSet_isLowerSet cnt_stdSet linRange finrank_linRange_zero exists_injective_all)

/-- The integers `δ 0, …, δ m` count the monomials of degrees `0, …, m` in a finite set of monomials
closed under divisors. -/
def IsOSequence (δ : ℕ → ℤ) (m : ℕ) : Prop :=
  ∃ (r : ℕ) (O : Finset (Fin r → ℕ)), IsLowerSet (O : Set (Fin r → ℕ)) ∧
    ∀ l ≤ m, (cnt O l : ℤ) = δ l

/-- The first difference `h_l - h_(l-1)`, with `h_(-1) = 0`. -/
def firstDiff (h : ℕ → ℕ) : ℕ → ℤ
  | 0 => h 0
  | l + 1 => h (l + 1) - h l

/-- An O-sequence has nonnegative terms and satisfies the growth condition of Macaulay's theorem. -/
theorem IsOSequence.growth_le {δ : ℕ → ℤ} {m : ℕ} (h : IsOSequence δ m) {l : ℕ} (hl : 1 ≤ l)
    (hlm : l + 1 ≤ m) : 0 ≤ δ l ∧ δ (l + 1) ≤ growth l (δ l).toNat := by
  obtain ⟨r, O, hO, hc⟩ := h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [← hc (l + 1) (by omega), ← hc (l + 1 + 1) hlm, Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _,
    Int.ofNat_le.2 ((le_growth_iff l _ _).2 (shad_cnt_le r O hO (l + 1)))⟩

universe u

variable {K : Type u} [Field K]

/-- Let `T l a` be the matrices of the multiplication by the variables in a cyclic graded module with
components of dimensions `d l`. If multiplication by the span of the variables does not lower the
dimension of any subspace of the components of degree at most `L`, then the first differences of the
dimensions through degree `L + 1` count the monomials of a set closed under divisors. -/
theorem exists_orderIdeal {r : ℕ} {d : ℕ → ℕ} {T : ∀ l, ℕ → Fin (d l) → Fin (d (l + 1)) → K}
    (g : Fin (d 0) → K) (hT : Commuting T) (hg : Generated T g r) (L : ℕ)
    (hall : ∀ l ≤ L, ∀ U : Submodule K (Fin (d l) → K),
      finrank K U ≤ finrank K (⨆ a : Fin r, U.map (stepMap (T l a)) : Submodule K _)) :
    ∃ O : Finset (Fin r → ℕ), IsLowerSet (O : Set (Fin r → ℕ)) ∧ cnt O 0 = d 0 ∧
      ∀ l ≤ L, cnt O (l + 1) + d l = d (l + 1) := by
  obtain ⟨z, hz⟩ := exists_injective_all T r L hall
  refine ⟨stdSet (r := r) T g z (L + 1), stdSet_isLowerSet g hT z _, ?_, fun l hl => ?_⟩
  · have := cnt_stdSet g hT hg z (Nat.zero_le (L + 1))
    simpa [finrank_linRange_zero] using this
  · have h1 := cnt_stdSet g hT hg z (show l + 1 ≤ L + 1 by omega)
    rwa [linRange, LinearMap.finrank_range_of_inj (hz l hl), finrank_fin_fun] at h1

section Matrices

variable (I : Ideal (MvPolynomial (Fin 3) K))

/-- The variables, with zero for the indices from `3` on. -/
noncomputable def var (K : Type*) [Field K] (a : ℕ) : MvPolynomial (Fin 3) K :=
  if h : a < 3 then X ⟨a, h⟩ else 0

theorem var_mem (a : ℕ) : var K a ∈ Pol (Fin 3) K 1 := by
  rw [var]
  split_ifs
  · exact isHomogeneous_X K _
  · exact zero_mem _

instance finite_gradedPiece (l : ℕ) : FiniteDimensional K (gradedPiece I l) :=
  inferInstanceAs
    (FiniteDimensional K ((Pol (Fin 3) K l).map (Ideal.Quotient.mkₐ K I).toLinearMap))

/-- Multiplication by a variable between consecutive graded pieces. -/
noncomputable def mulVar (l a : ℕ) : gradedPiece I l →ₗ[K] gradedPiece I (l + 1) :=
  (quoMul I (var K a)).restrict fun u hu => by
    rw [add_comm, ← gradedPiece_mul]
    exact mul_mem_mul (mem_map_of_mem (var_mem a)) hu

theorem coe_mulVar (l a : ℕ) (u : gradedPiece I l) :
    (mulVar I l a u : MvPolynomial (Fin 3) K ⧸ I) = Ideal.Quotient.mk I (var K a) * u := rfl

/-- Coordinates of a graded piece. -/
noncomputable def coords (l : ℕ) :
    gradedPiece I l ≃ₗ[K] (Fin (hilbertFunction I l) → K) :=
  (finBasis K (gradedPiece I l)).equivFun

/-- The matrix of the multiplication by a variable. -/
noncomputable def varMatrix (l a : ℕ) : Fin (hilbertFunction I l) →
    Fin (hilbertFunction I (l + 1)) → K :=
  fun i => coords I (l + 1) (mulVar I l a ((coords I l).symm (Pi.single i 1)))

theorem stepMap_varMatrix (l a : ℕ) : stepMap (varMatrix I l a) =
    (coords I (l + 1)).toLinearMap ∘ₗ mulVar I l a ∘ₗ (coords I l).symm.toLinearMap := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  funext j
  simp [stepMap, varMatrix, Pi.single_apply]

theorem stepMap_varMatrix_coords (l a : ℕ) (u : gradedPiece I l) :
    stepMap (varMatrix I l a) (coords I l u) = coords I (l + 1) (mulVar I l a u) := by
  rw [stepMap_varMatrix]
  simp

theorem commuting_varMatrix : Commuting (varMatrix I) := by
  intro l a a' u
  obtain ⟨u, rfl⟩ := (coords I l).surjective u
  simp only [stepMap_varMatrix_coords]
  congr 1
  refine Subtype.ext ?_
  simp only [coe_mulVar]
  ring

/-- The products with the variables span the next graded piece. -/
theorem iSup_mulVar {l : ℕ} (U : Submodule K (gradedPiece I l)) :
    (⨆ a : Fin 3, U.map (mulVar I l a)).map (gradedPiece I (l + 1)).subtype =
      gradedPiece I 1 * U.map (gradedPiece I l).subtype := by
  have h1 : gradedPiece I 1 =
      span K (Set.range fun a : Fin 3 => Ideal.Quotient.mk I (var K a)) := by
    have h2 : Pol (Fin 3) K 1 = span K (Set.range fun a : Fin 3 => var K a) := by
      have h3 : (fun a : Fin 3 => var K a) = X := _root_.funext fun a => by simp [var]
      rw [h3]
      exact homogeneousSubmodule_one_eq_span_X
    change (Pol (Fin 3) K 1).map _ = _
    rw [h2, map_span, ← Set.range_comp]
    rfl
  rw [h1, Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h3 : Ideal.Quotient.mk I (var K a) ∈
        span K (Set.range fun a : Fin 3 => Ideal.Quotient.mk I (var K a)) := subset_span ⟨a, rfl⟩
    exact mul_mem_mul h3 (mem_map_of_mem hu)
  · rw [mul_le]
    intro x hx y hy
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨u, hu, rfl⟩ := hy
      exact mem_iSup_of_mem a ⟨_, mem_map_of_mem hu, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
    | smul c x _ hx => rw [smul_mul_assoc]; exact smul_mem _ _ hx

theorem iSup_stepMap {l : ℕ} (U : Submodule K (gradedPiece I l)) :
    ⨆ a : Fin 3, (U.map (coords I l).toLinearMap).map (stepMap (varMatrix I l a)) =
      (⨆ a : Fin 3, U.map (mulVar I l a)).map (coords I (l + 1)).toLinearMap := by
  rw [Submodule.map_iSup]
  refine iSup_congr fun a => ?_
  rw [← map_comp, ← map_comp]
  congr 1
  exact LinearMap.ext fun u => stepMap_varMatrix_coords I l a u

/-- The class of `1` in coordinates. -/
noncomputable def unitVector : Fin (hilbertFunction I 0) → K :=
  coords I 0 ⟨1, ⟨1, isHomogeneous_one _ _, rfl⟩⟩

theorem generated_varMatrix : Generated (varMatrix I) (unitVector I) 3 := by
  constructor
  · rw [eq_top_iff]
    intro x _
    obtain ⟨⟨_, g, hg, rfl⟩, rfl⟩ := (coords I 0).surjective x
    have hg' : g ∈ Pol (Fin 3) K 0 := hg
    rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
      totalDegree_eq_zero_iff_eq_C] at hg'
    refine mem_span_singleton.2 ⟨g.coeff 0, ?_⟩
    rw [unitVector, ← map_smul]
    congr 1
    refine Subtype.ext ?_
    change g.coeff 0 • (1 : MvPolynomial (Fin 3) K ⧸ I) = Ideal.Quotient.mk I g
    conv_rhs => rw [hg', C_eq_smul_one]
    rfl
  · intro l
    have h1 : ∀ a : Fin 3, LinearMap.range (stepMap (varMatrix I l a)) =
        ((⊤ : Submodule K (gradedPiece I l)).map (coords I l).toLinearMap).map
          (stepMap (varMatrix I l a)) := fun a => by
      rw [Submodule.map_top, LinearEquiv.range, Submodule.map_top]
    simp only [h1]
    rw [iSup_stepMap]
    have h2 : (⨆ a : Fin 3, (⊤ : Submodule K (gradedPiece I l)).map (mulVar I l a)) = ⊤ := by
      refine map_injective_of_injective (gradedPiece I (l + 1)).injective_subtype ?_
      rw [iSup_mulVar, map_subtype_top, map_subtype_top, gradedPiece_mul, add_comm]
    rw [h2, Submodule.map_top, LinearEquiv.range]

end Matrices

/-- The Hilbert function of a level algebra starts with `1`. -/
theorem hilbertFunction_zero {I : Ideal (MvPolynomial (Fin 3) K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) : hilbertFunction I 0 = 1 := by
  have h1 : (1 : MvPolynomial (Fin 3) K ⧸ I) ≠ 0 := by
    intro h
    refine hI.top_ne_bot (eq_bot_iff.2 fun x _ => ?_)
    rw [mem_bot, ← mul_one x, h, mul_zero]
  have h2 : gradedPiece I 0 = span K {1} := by
    have h := pol_zero (σ := Fin 3) (K := K)
    change (Pol (Fin 3) K 0).map _ = _
    rw [h]
    exact Submodule.map_one (Ideal.Quotient.mkₐ K I) |>.trans one_eq_span
  rw [hilbertFunction, h2, finrank_span_singleton h1]

/-- **Theorem 2, second part.** The first differences of the Hilbert function of a level algebra of
socle degree `e` in three variables form an O-sequence through degree `(e + 1) / 2`. -/
theorem isOSequence_firstDiff {I : Ideal (MvPolynomial (Fin 3) K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) :
    IsOSequence (firstDiff (hilbertFunction I)) ((e + 1) / 2) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h := hilbertFunction_zero hI
    refine ⟨0, {0}, fun a b _ ha => ?_, fun l hl => ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_singleton.2 (Subsingleton.elim b 0))
    · obtain rfl : l = 0 := by omega
      rw [firstDiff, h]
      rfl
  obtain ⟨O, hO, h0, hO'⟩ := exists_orderIdeal (unitVector I) (commuting_varMatrix I)
    (generated_varMatrix I) ((e + 1) / 2 - 1) fun l hl U => by
      let U' := U.comap (coords I l).toLinearMap
      have h1 : U'.map (coords I l).toLinearMap = U :=
        map_comap_eq_of_surjective (coords I l).surjective U
      rw [← h1, iSup_stepMap, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq,
        ← finrank_map_subtype_eq _ U', ← finrank_map_subtype_eq _ (⨆ a : Fin 3, _), iSup_mulVar]
      exact finrank_le_finrank_mul hI (by omega) (map_subtype_le _ _)
  refine ⟨3, O, hO, fun l hl => ?_⟩
  cases l with
  | zero => rw [h0, firstDiff]
  | succ l =>
    rw [firstDiff, ← hO' l (by omega)]
    push_cast
    ring

end ZanelloLevelFirstHalf
