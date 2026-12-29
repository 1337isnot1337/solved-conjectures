import Conjectures.FreeGroupsSuitableSets.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UrysohnsLemma

/-!
# The free topological groups on a compact Hausdorff space are Hausdorff

A word `w ≠ 1` acts nontrivially in a finite permutation representation of the free group. The
permutation matrices are joined to the identity by paths of invertible complex matrices. With
Urysohn functions this gives a continuous map from `X` to a matrix group whose extension to `F(X)`
does not kill `w`. For `A(X)` continuous functions to `ℝ` are enough.
-/

universe u

open Set Filter Topology

namespace FreeGroupsSuitableSets

/-! ## A finite permutation representation -/

section Perm

variable {X : Type u}

open Classical in
/-- Left multiplication by a letter on a finite set `P` of words, where it stays in `P`, extends to
a permutation of `P`. -/
theorem exists_perm (P : Finset (FreeGroup X)) (g : FreeGroup X) :
    ∃ π : Equiv.Perm P, ∀ p q : P, g * p = q → π p = q := by
  let e : {p : P // g * p ∈ P} ≃ {q : P // g⁻¹ * q ∈ P} :=
    { toFun := fun p => ⟨⟨g * p.1, p.2⟩, by simp⟩
      invFun := fun q => ⟨⟨g⁻¹ * q.1, q.2⟩, by simp⟩
      left_inv := fun p => by ext; simp
      right_inv := fun q => by ext; simp }
  refine ⟨e.extendSubtype, fun p q h => ?_⟩
  have hp : g * p ∈ P := h ▸ q.2
  rw [e.extendSubtype_apply_of_mem p hp]
  exact Subtype.ext h

/-- Every nontrivial element of a free group acts nontrivially in some permutation representation
on a finite set. -/
theorem exists_perm_rep (w : FreeGroup X) (hw : w ≠ 1) :
    ∃ (P : Finset (FreeGroup X)) (π : X → Equiv.Perm P), FreeGroup.lift π w ≠ 1 := by
  classical
  let P : Finset (FreeGroup X) := (w.toWord.tails.map FreeGroup.mk).toFinset
  have hP (M : List (X × Bool)) (hM : M <:+ w.toWord) : FreeGroup.mk M ∈ P := by
    simp only [P, List.mem_toFinset, List.mem_map, List.mem_tails]
    exact ⟨M, hM, rfl⟩
  choose π hπ using fun x : X => exists_perm P (FreeGroup.of x)
  refine ⟨P, π, fun h => ?_⟩
  have h1 : (1 : FreeGroup X) ∈ P := hP [] (List.nil_suffix)
  have key (M : List (X × Bool)) (hM : M <:+ w.toWord) :
      (FreeGroup.lift π (FreeGroup.mk M) ⟨1, h1⟩ : FreeGroup X) = FreeGroup.mk M := by
    induction M with
    | nil => rw [← FreeGroup.one_eq_mk, map_one]; rfl
    | cons a M ih =>
      have hM' : M <:+ w.toWord := (List.suffix_cons a M).trans hM
      have h2 : FreeGroup.mk (a :: M) = FreeGroup.mk [a] * FreeGroup.mk M := by
        rw [FreeGroup.mul_mk]; rfl
      have h3 : FreeGroup.lift π (FreeGroup.mk (a :: M)) ⟨1, h1⟩ =
          FreeGroup.lift π (FreeGroup.mk [a]) ⟨FreeGroup.mk M, hP M hM'⟩ := by
        rw [h2, map_mul, Equiv.Perm.mul_apply]
        exact congrArg _ (Subtype.ext (ih hM'))
      rw [h3]
      refine congrArg Subtype.val (a₂ := (⟨FreeGroup.mk (a :: M), hP _ hM⟩ : P)) ?_
      rcases a with ⟨x, _ | _⟩
      · have h4 : (FreeGroup.mk [(x, false)] : FreeGroup X) = (FreeGroup.of x)⁻¹ := by
          rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
        rw [h4, map_inv, FreeGroup.lift_apply_of, Equiv.Perm.inv_eq_iff_eq]
        refine (hπ x _ _ ?_).symm
        change FreeGroup.of x * FreeGroup.mk ((x, false) :: M) = FreeGroup.mk M
        rw [h2, h4, mul_inv_cancel_left]
      · change FreeGroup.lift π (FreeGroup.of x) _ = _
        rw [FreeGroup.lift_apply_of]
        refine hπ x _ _ ?_
        change FreeGroup.of x * FreeGroup.mk M = FreeGroup.mk ((x, true) :: M)
        rw [h2]; rfl
  have h5 := key w.toWord (List.suffix_refl _)
  rw [FreeGroup.mk_toWord, h] at h5
  exact hw h5.symm

end Perm

/-! ## Paths of invertible matrices -/

section Path

variable {P : Type u} [Fintype P] [DecidableEq P]

theorem exists_path (A : (Matrix P P ℂ)ˣ) :
    ∃ γ : ℝ → (Matrix P P ℂ)ˣ, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = A := by
  let q : ℂ → ℂ := fun z => Matrix.det ((1 : Matrix P P ℂ) + z • (A.1 - 1))
  let p : Polynomial ℂ :=
    Matrix.det ((1 : Matrix P P (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • (A.1 - 1).map (Polynomial.C (R := ℂ)))
  have hp z : p.eval z = q z := by
    change Polynomial.evalRingHom z p = q z
    simp only [p, q, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]; ring
  have hp0 : p ≠ 0 := by
    intro h
    have := hp 0
    simp [h, q] at this
  let U : Set ℂ := {z | q z = 0}ᶜ
  have hU : IsPathConnected U := by
    refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ ?_
    · rw [Complex.rank_real_complex]; norm_num
    · refine (Set.Finite.subset (p.roots.toFinset.finite_toSet) fun z hz => ?_).countable
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
        Polynomial.IsRoot.def, hp]
      exact hz
  have h0 : (0 : ℂ) ∈ U := by simp [U, q]
  have h1 : (1 : ℂ) ∈ U := by
    have : IsUnit (Matrix.det A.1) := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
    simpa [U, q] using this.ne_zero
  obtain ⟨c, hc⟩ := hU.joinedIn 0 h0 1 h1
  have hc' (t : ℝ) : c.extend t ∈ U := hc _
  have hcont : Continuous fun t : ℝ => (1 : Matrix P P ℂ) + c.extend t • (A.1 - 1) := by
    have := c.continuous_extend
    fun_prop
  let γ : ℝ → (Matrix P P ℂ)ˣ := fun t =>
    Matrix.nonsingInvUnit ((1 : Matrix P P ℂ) + c.extend t • (A.1 - 1)) (IsUnit.mk0 _ (hc' t))
  refine ⟨γ, Units.continuous_iff.2 ⟨hcont, ?_⟩, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    change ContinuousAt (fun t : ℝ => ((1 : Matrix P P ℂ) + c.extend t • (A.1 - 1))⁻¹) t
    have h2 : (fun t : ℝ => ((1 : Matrix P P ℂ) + c.extend t • (A.1 - 1))⁻¹) = fun t =>
        (q (c.extend t))⁻¹ • ((1 : Matrix P P ℂ) + c.extend t • (A.1 - 1)).adjugate := by
      ext1 t
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [h2]
    exact (hcont.matrix_det.continuousAt.inv₀ (hc' t)).smul hcont.matrix_adjugate.continuousAt
  · refine Units.ext ?_
    change (1 : Matrix P P ℂ) + c.extend 0 • (A.1 - 1) = 1
    simp
  · refine Units.ext ?_
    change (1 : Matrix P P ℂ) + c.extend 1 • (A.1 - 1) = A.1
    simp

/-- The representation of a permutation by a matrix. -/
def permHom : Equiv.Perm P →* Matrix P P ℂ where
  toFun σ := (σ⁻¹).permMatrix ℂ
  map_one' := by simp
  map_mul' σ τ := by rw [mul_inv_rev, Matrix.permMatrix_mul]

theorem permHom_injective : Function.Injective (permHom (P := P)) := by
  intro σ τ h
  have h1 := PEquiv.toMatrix_injective (α := ℂ) h
  refine inv_injective (Equiv.ext fun i => ?_)
  exact Option.some_injective _ (congrArg (fun e => e i) h1)

end Path

/-! ## The groups are Hausdorff -/

section T2

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A continuous function which is `1` at `a` and `0` at the other points of a finite set. -/
theorem exists_function (a : X) (l : Set X) (hl : l.Finite) :
    ∃ f : X → ℝ, Continuous f ∧ f a = 1 ∧ ∀ b ∈ l, b ≠ a → f b = 0 := by
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (hl.subset sdiff_subset : (l \ {a}).Finite).isClosed (isClosed_singleton (x := a))
    (by simp)
  exact ⟨f, f.continuous, h1 rfl, fun b hb hba => h0 ⟨hb, hba⟩⟩

/-- Every element `w ≠ 1` of `F(X)` survives in a Hausdorff group. -/
theorem FreeTopGroup.exists_separating (w : FreeTopGroup X) (hw : w ≠ 1) :
    ∃ U ∈ 𝓝 (1 : FreeTopGroup X), w ∉ U := by
  classical
  change FreeGroup X at w
  obtain ⟨P, π, hπ⟩ := exists_perm_rep w hw
  let l : List X := (w.toWord.map Prod.fst).dedup
  let u : X → (Matrix P P ℂ)ˣ := fun a => permHom.toHomUnits (π a)
  choose γ hγ hγ0 hγ1 using fun a => exists_path (u a)
  choose φ hφ hφ1 hφ0 using fun a : X => exists_function a {b | b ∈ l} l.finite_toSet
  let f : X → (Matrix P P ℂ)ˣ := fun x => (l.map fun a => γ a (φ a x)).prod
  have hf : Continuous f := continuous_list_prod l fun a _ => (hγ a).comp (hφ a)
  have hfu (b : X) (hb : b ∈ l) : f b = u b := by
    change (l.map fun a => γ a (φ a b)).prod = u b
    rw [List.prod_map_eq_pow_single b _ fun a hab _ => by rw [hφ0 a b hb (Ne.symm hab), hγ0],
      List.count_eq_one_of_mem (List.nodup_dedup _) hb, pow_one, hφ1, hγ1]
  have hlift : FreeTopGroup.lift f w = permHom.toHomUnits (FreeGroup.lift π w) := by
    have h3 : permHom.toHomUnits (FreeGroup.lift π w) = FreeGroup.lift u w := by
      have : permHom.toHomUnits.comp (FreeGroup.lift π) = FreeGroup.lift u :=
        FreeGroup.ext_hom _ _ fun x => by simp [u]
      exact congrArg (fun φ => φ w) this
    rw [h3]
    change FreeGroup.lift f w = FreeGroup.lift u w
    rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk, FreeGroup.lift_mk]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [hfu a.1 (List.mem_dedup.2 (List.mem_map_of_mem ha))]
  have hne : FreeTopGroup.lift f w ≠ 1 := by
    rw [hlift]
    intro h
    refine hπ (permHom_injective ?_)
    have := congrArg Units.val h
    simpa using this
  refine ⟨FreeTopGroup.lift f ⁻¹' {FreeTopGroup.lift f w}ᶜ, ?_, fun h => h rfl⟩
  refine (FreeTopGroup.continuous_lift hf).continuousAt.preimage_mem_nhds ?_
  rw [map_one]
  exact isOpen_compl_singleton.mem_nhds (Ne.symm hne)

instance : T2Space (FreeTopGroup X) :=
  IsTopologicalGroup.t2Space_of_one_sep FreeTopGroup.exists_separating

end T2

/-! ## The real-valued homomorphisms of `A(X)` -/

section Pair

variable {X : Type u}

/-- The sum `∑ s(x) f(x)`, the value at `s` of the extension of `f : X → ℝ` to `A(X)`. -/
noncomputable def pair (f : X → ℝ) (s : FreeTopAbGroup X) : ℝ :=
  s.coeff.sum fun x k => (k : ℝ) * f x

theorem pair_mul (f : X → ℝ) (s t : FreeTopAbGroup X) :
    pair f (s * t) = pair f s + pair f t := by
  rw [pair, FreeTopAbGroup.coeff_mul, Finsupp.sum_add_index'] <;> simp [pair, add_mul]

/-- The homomorphism `s ↦ ∑ s(x) f(x)`. -/
noncomputable def pairHom (f : X → ℝ) : FreeTopAbGroup X →* Multiplicative ℝ where
  toFun s := .ofAdd (pair f s)
  map_one' := by simp [pair]
  map_mul' s t := by rw [pair_mul]; rfl

@[simp] theorem pair_of (f : X → ℝ) (x : X) : pair f (.of x) = f x := by simp [pair]

theorem continuous_pairHom [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (pairHom f) := by
  have : pairHom f = FreeTopAbGroup.lift fun x => .ofAdd (f x) :=
    FreeTopAbGroup.hom_ext fun x => by simp [pairHom]
  rw [this]
  exact FreeTopAbGroup.continuous_lift (continuous_ofAdd.comp hf)

theorem continuous_pair [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (pair f) := continuous_toAdd.comp (continuous_pairHom hf)

variable [TopologicalSpace X] [CompactSpace X] [T2Space X]

instance : T2Space (FreeTopAbGroup X) := by
  refine IsTopologicalGroup.t2Space_of_one_sep fun s hs => ?_
  have h0 : s.coeff ≠ 0 := fun h => hs (FreeTopAbGroup.coeff_injective (by simpa using h))
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h0
  obtain ⟨f, hf, h1, h2⟩ := exists_function x _ s.coeff.support.finite_toSet
  have h3 : pair f s = s.coeff x := by
    rw [pair, Finsupp.sum, Finset.sum_eq_single x]
    · rw [h1, mul_one]
    · intro b hb hbx; rw [h2 b hb hbx, mul_zero]
    · intro h; rw [Finsupp.notMem_support_iff.1 h]; simp
  refine ⟨pair f ⁻¹' {pair f s}ᶜ, (continuous_pair hf).continuousAt.preimage_mem_nhds ?_, by simp⟩
  refine isOpen_compl_singleton.mem_nhds ?_
  change pair f 1 ≠ pair f s
  rw [h3, show pair f 1 = 0 by simp [pair]]
  exact_mod_cast Ne.symm hx

end Pair

end FreeGroupsSuitableSets
