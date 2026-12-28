import Conjectures.GorensteinHilbertMinima.OrderIdeal
import Mathlib.Algebra.Algebra.Operations

/-!
# Order ideals from algebras

Let `V` be a subspace of a finite-dimensional commutative algebra. The dimensions of the powers
`V ^ l` satisfy Macaulay's bound. If multiplication by `V` does not lower the dimension of any
subspace of the powers `V ^ l` for `l ≤ L`, they are the partial sums of a sequence that
satisfies Macaulay's bound.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

variable {k : Type u} [Field k] {B : Type*} [CommRing B] [Algebra k B] [Module.Finite k B] (V : Submodule k B)

/-- Multiplication by the member `a` of a basis of `V`, from `V ^ l` to `V ^ (l + 1)`. -/
noncomputable def mulVar (l a : ℕ) : ↥(V ^ l) →ₗ[k] ↥(V ^ (l + 1)) :=
  if h : a < finrank k V then
    ((LinearMap.mulLeft k (finBasis k V ⟨a, h⟩ : B)).comp (V ^ l).subtype).codRestrict _
      fun x ↦ by
        rw [pow_succ']
        exact mul_mem_mul (finBasis k V ⟨a, h⟩).2 x.2
  else 0

lemma mulVar_apply {l a : ℕ} (h : a < finrank k V) (x : ↥(V ^ l)) :
    (mulVar V l a x : B) = (finBasis k V ⟨a, h⟩ : B) * x := by
  rw [mulVar, dite_eq_left h]
  rfl

/-- Coordinates on `V ^ l`. -/
noncomputable def coord (l : ℕ) : ↥(V ^ l) ≃ₗ[k] (Fin (finrank k ↥(V ^ l)) → k) :=
  (finBasis k ↥(V ^ l)).equivFun

/-- The matrices of the multiplications. -/
noncomputable def mulT (l a : ℕ) (i : Fin (finrank k ↥(V ^ l)))
    (j : Fin (finrank k ↥(V ^ (l + 1)))) : k :=
  coord V (l + 1) (mulVar V l a ((coord V l).symm (Pi.single i 1))) j

lemma stepMap_mulT (l a : ℕ) (x : ↥(V ^ l)) :
    stepMap (mulT V l a) (coord V l x) = coord V (l + 1) (mulVar V l a x) := by
  have h : stepMap (mulT V l a) = (coord V (l + 1)).toLinearMap ∘ₗ mulVar V l a ∘ₗ
      (coord V l).symm.toLinearMap := by
    refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
    funext j
    simp [stepMap, mulT, Pi.single_apply]
  rw [h]
  simp

lemma mulT_commuting : Commuting (mulT V) := by
  intro l a a' u
  obtain ⟨x, rfl⟩ := (coord V l).surjective u
  rw [stepMap_mulT, stepMap_mulT, stepMap_mulT, stepMap_mulT]
  congr 1
  apply Subtype.ext
  by_cases h : a < finrank k V
  · by_cases h' : a' < finrank k V
    · rw [mulVar_apply V h', mulVar_apply V h, mulVar_apply V h, mulVar_apply V h', mul_left_comm]
    · simp [mulVar, h']
  · simp [mulVar, h]

/-- The products of a subspace of `V ^ l` with `V`. -/
lemma map_mulVar (l : ℕ) (U : Submodule k ↥(V ^ l)) :
    (⨆ a : Fin (finrank k V), U.map (mulVar V l a)).map (V ^ (l + 1)).subtype
      = V * U.map (V ^ l).subtype := by
  apply le_antisymm
  · rw [Submodule.map_iSup]
    refine iSup_le fun a ↦ ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [subtype_apply, mulVar_apply V a.2]
    exact mul_mem_mul (finBasis k V _).2 (mem_map_of_mem hu)
  · rw [mul_le]
    rintro m hm _ ⟨u, hu, rfl⟩
    have h1 := congrArg Subtype.val ((finBasis k V).sum_repr ⟨m, hm⟩)
    rw [← show _ = m from h1, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    refine sum_mem fun a _ ↦ ?_
    rw [Submodule.coe_smul, smul_mul_assoc]
    refine smul_mem _ _ ⟨mulVar V l a u, mem_iSup_of_mem a (mem_map_of_mem hu), ?_⟩
    rw [subtype_apply, mulVar_apply V a.2]
    rfl

omit [Module.Finite k B] in
lemma one_mem_pow_zero : (1 : B) ∈ V ^ 0 := by
  rw [pow_zero]
  exact Submodule.one_le.1 le_rfl

lemma mulT_generated : Generated (mulT V) (coord V 0 ⟨1, one_mem_pow_zero V⟩) (finrank k V) := by
  constructor
  · rw [eq_top_iff]
    intro u _
    obtain ⟨⟨x, hx⟩, rfl⟩ := (coord V 0).surjective u
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨c, rfl⟩ := hx
    refine mem_span_singleton.2 ⟨c, ?_⟩
    rw [← map_smul]
    congr 1
    exact Subtype.ext (Algebra.algebraMap_eq_smul_one c).symm
  · intro l
    have h := map_mulVar V l ⊤
    rw [map_subtype_top, ← pow_succ'] at h
    rw [eq_top_iff]
    intro u _
    obtain ⟨x, rfl⟩ := (coord V (l + 1)).surjective u
    have h2 : (x : B) ∈ (⨆ a : Fin (finrank k V), (⊤ : Submodule k ↥(V ^ l)).map
        (mulVar V l a)).map (V ^ (l + 1)).subtype := by rw [h]; exact x.2
    obtain ⟨y, hy, hyx⟩ := h2
    rw [← Subtype.ext hyx]
    have h3 := mem_map_of_mem (f := (coord V (l + 1)).toLinearMap) hy
    rw [Submodule.map_iSup] at h3
    refine IsConcreteLE.le_iff.1 (iSup_mono fun a ↦ ?_) h3
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    exact ⟨coord V l w, stepMap_mulT V l a w⟩

/-- **Order ideals from algebras.** If multiplication by `V` does not lower the dimension of a
subspace of `V ^ l` for `l ≤ L`, the dimensions of the powers `V ^ l` are at most the partial sums
of a sequence `x` that satisfies Macaulay's bound, with equality for `l ≤ L + 1`. -/
theorem exists_sequence (L D : ℕ) (hL : L < D)
    (hall : ∀ l ≤ L, ∀ U ≤ V ^ l, finrank k U ≤ finrank k (V * U : Submodule k B)) :
    ∃ x : ℕ → ℕ, (∀ l, shad l (x (l + 1)) ≤ x l) ∧
      (∀ l ≤ L + 1, ∑ j ∈ Finset.range (l + 1), x j = finrank k ↥(V ^ l)) ∧
      ∀ l ≤ D, finrank k ↥(V ^ l) ≤ ∑ j ∈ Finset.range (l + 1), x j := by
  refine exists_orderIdeal (T := mulT V) (r := finrank k V) (coord V 0 ⟨1, one_mem_pow_zero V⟩)
    (mulT_commuting V) (mulT_generated V) L D hL fun l hl U ↦ ?_
  let U' := U.map (coord V l).symm.toLinearMap
  have h1 : ∀ a, U.map (stepMap (mulT V l a)) = (U'.map (mulVar V l a)).map
      (coord V (l + 1)).toLinearMap := by
    intro a
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨x, rfl⟩ := (coord V l).surjective u
    rw [stepMap_mulT]
    simp
  have h2 := iSup_congr fun a : Fin (finrank k V) ↦ h1 a
  rw [h2, ← Submodule.map_iSup, LinearEquiv.finrank_map_eq, ← finrank_map_subtype_eq (V ^ (l + 1)),
    map_mulVar, ← LinearEquiv.finrank_map_eq (coord V l).symm U, ← finrank_map_subtype_eq (V ^ l)]
  exact hall l hl _ (map_subtype_le _ _)

/-- **Macaulay's theorem** for the powers of a subspace of a commutative algebra. -/
theorem shad_finrank_pow_le (l : ℕ) : shad l (finrank k ↥(V ^ (l + 1))) ≤ finrank k ↥(V ^ l) :=
  shad_dim_le (d := fun l ↦ finrank k ↥(V ^ l)) _ (mulT_commuting V) (mulT_generated V) l

end GorensteinHilbertMinima
