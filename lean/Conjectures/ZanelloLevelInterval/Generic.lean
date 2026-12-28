import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Generic rank in a linear family of maps

Over an infinite field a linear space of maps has a basis whose members all have the maximal rank.
If `f` has maximal rank in the pencil spanned by `f` and `g`, then `g` sends the kernel of `f` into
the range of `f`.
-/

namespace ZanelloLevelInterval

open Module Polynomial

variable {K V D : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]

/-- Linear independence persists under all but finitely many perturbations in a direction. -/
theorem linearIndependent_perturb {ι : Type*} [Finite ι] {u : ι → V} (hu : LinearIndependent K u)
    (w : ι → V) : {c : K | ¬ LinearIndependent K (fun i => u i + c • w i)}.Finite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 hu.fintypeLinearCombination_injective)
  have hgu : ∀ i, g (u i) = Pi.single i 1 := by
    intro i
    have := LinearMap.congr_fun hg (Pi.single i 1)
    simpa using this
  let M : Matrix ι ι K := Matrix.of fun i => g (w i)
  let p : K[X] := (1 + (X : K[X]) • M.map C).det
  have hp : ∀ c, p.eval c = (1 + c • M).det := by
    intro c
    simp only [p]
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply]
    split_ifs <;> simp [mul_comm (M i j)]
  have hp0 : p ≠ 0 := by
    intro h
    have := hp 0
    simp [h] at this
  refine p.roots.toFinset.finite_toSet.subset fun c hc => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp]
  by_contra hdet
  refine hc ?_
  have h1 : LinearIndependent K (1 + c • M).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  refine LinearIndependent.of_comp g ?_
  convert h1 using 1
  funext i j
  simp [hgu, M, Matrix.row, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The rank of `f` on a finite-dimensional subspace does not drop for generic perturbations. -/
theorem finrank_map_perturb (P : Submodule K V) [FiniteDimensional K P] (f g : V →ₗ[K] D) :
    {c : K | finrank K (P.map (f + c • g)) < finrank K (P.map f)}.Finite := by
  let b := finBasis K (P.map f)
  choose x hx hxb using fun i => (b i).2
  have hli : LinearIndependent K fun i => f (x i) := by
    have : (fun i => f (x i)) = (P.map f).subtype ∘ b := funext hxb
    rw [this]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  refine (linearIndependent_perturb hli fun i => g (x i)).subset fun c hc h => ?_
  have h1 : LinearIndependent K fun i =>
      (⟨(f + c • g) (x i), x i, hx i, rfl⟩ : P.map (f + c • g)) :=
    LinearIndependent.of_comp (P.map (f + c • g)).subtype h
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  exact absurd hc (not_lt.2 h2)

/-- If `f` has maximal rank among `f + c • g`, then `g` maps the kernel of `f` into its range. -/
theorem map_ker_le_of_maximal [Infinite K] (P : Submodule K V) [FiniteDimensional K P]
    (f g : V →ₗ[K] D) (hmax : ∀ c : K, finrank K (P.map (f + c • g)) ≤ finrank K (P.map f))
    {x : V} (hx : x ∈ P) (hfx : f x = 0) : g x ∈ P.map f := by
  by_contra hgx
  let b := finBasis K (P.map f)
  choose y hy hyb using fun i => (b i).2
  have hli : LinearIndependent K fun i => f (y i) := by
    have : (fun i => f (y i)) = (P.map f).subtype ∘ b := funext hyb
    rw [this]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hsp : Submodule.span K (Set.range fun i => f (y i)) ≤ P.map f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, hy i, rfl⟩
  let u : Option (Fin (finrank K (P.map f))) → D := fun o => o.elim (g x) fun i => f (y i)
  let w : Option (Fin (finrank K (P.map f))) → D := fun o => o.elim 0 fun i => g (y i)
  have hu : LinearIndependent K u :=
    linearIndependent_option.2 ⟨hli, fun h => hgx (hsp h)⟩
  have hfin := (linearIndependent_perturb hu w).union (Set.finite_singleton (0 : K))
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
    Set.mem_singleton_iff] at hc
  obtain ⟨hc, hc0⟩ := hc
  have hmem : ∀ o, u o + c • w o ∈ P.map (f + c • g) := by
    rintro (_ | i)
    · refine ⟨c⁻¹ • x, P.smul_mem _ hx, ?_⟩
      simp [u, w, hfx, smul_smul, hc0]
    · exact ⟨y i, hy i, rfl⟩
  have h1 : LinearIndependent K fun o => (⟨_, hmem o⟩ : P.map (f + c • g)) :=
    LinearIndependent.of_comp (P.map (f + c • g)).subtype hc
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_fin] at h2
  have := hmax c
  omega

/-- A linear space of maps has a basis whose members have the maximal rank on `P`. -/
theorem exists_basis_maximal [Infinite K] {E : Type*} [AddCommGroup E] [Module K E]
    (P : Submodule K V) [FiniteDimensional K P] (T : E →ₗ[K] V →ₗ[K] D)
    (W : Submodule K E) [FiniteDimensional K W] :
    ∃ (b : ℕ) (F : Fin (finrank K W) → E), LinearIndependent K F ∧
      Submodule.span K (Set.range F) = W ∧ (∀ i, finrank K (P.map (T (F i))) = b) ∧
      ∀ G ∈ W, finrank K (P.map (T G)) ≤ b := by
  classical
  have hbd : ∃ m, ∀ G ∈ W, finrank K (P.map (T G)) ≤ m :=
    ⟨finrank K P, fun G _ => Submodule.finrank_map_le _ _⟩
  let b := Nat.find hbd
  have hb : ∀ G ∈ W, finrank K (P.map (T G)) ≤ b := Nat.find_spec hbd
  obtain ⟨F₀, hF₀, hF₀b⟩ : ∃ F ∈ W, finrank K (P.map (T F)) = b := by
    by_contra! h
    have hlt : ∀ G ∈ W, finrank K (P.map (T G)) < b := fun G hG =>
      lt_of_le_of_ne (hb G hG) (h G hG)
    have h0 := hlt 0 W.zero_mem
    have : b ≤ b - 1 := Nat.find_min' hbd fun G hG => Nat.le_sub_one_of_lt (hlt G hG)
    omega
  let U : Set E := {F | F ∈ W ∧ finrank K (P.map (T F)) = b}
  have hU : Submodule.span K U = W := by
    apply le_antisymm (Submodule.span_le.2 fun F hF => hF.1)
    intro G hG
    have hfin := (finrank_map_perturb P (T F₀) (T G)).union (Set.finite_singleton (0 : K))
    obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
    simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt,
      Set.mem_singleton_iff] at hc
    obtain ⟨hc, hc0⟩ := hc
    have hmem : F₀ + c • G ∈ U := by
      have hW := W.add_mem hF₀ (W.smul_mem c hG)
      refine ⟨hW, le_antisymm (hb _ hW) ?_⟩
      rw [map_add, map_smul, ← hF₀b]
      exact hc
    have : G = c⁻¹ • ((F₀ + c • G) - F₀) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span hmem) (Submodule.subset_span ⟨hF₀, hF₀b⟩))
  obtain ⟨B, hBU, hspan, hli⟩ := exists_linearIndependent K U
  rw [hU] at hspan
  have hBfin : Finite B := by
    have h1 : LinearIndependent K fun x : B => (⟨x.1, (hBU x.2).1⟩ : W) :=
      LinearIndependent.of_comp W.subtype hli
    exact h1.finite_of_isNoetherian
  have := Fintype.ofFinite B
  have hcard : Fintype.card B = finrank K W := by
    rw [← hspan, ← finrank_span_eq_card hli, Subtype.range_coe]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨b, fun i => (e i).1, hli.comp e e.injective, ?_, fun i => (hBU (e i).2).2, hb⟩
  refine Eq.trans (congrArg _ (Set.ext fun x => ?_)) hspan
  constructor
  · rintro ⟨i, rfl⟩; exact (e i).2
  · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩

end ZanelloLevelInterval
