import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Set.Card

/-!
# Hyperbolic surfaces, closed geodesics and self-crossings

The surface is `Γ \ ℍ`, for a discrete subgroup `Γ` of `SL(2, ℝ)` acting freely on the upper
half-plane. An oriented closed geodesic is the conjugacy class of a hyperbolic element. Its length
is the translation length, and its lifts are the axes of the elements of the class. An unordered
transverse parameter pair of a multicurve corresponds to an orbit of unordered pairs of distinct
lifts that meet, which is how crossings are counted below.
-/

open scoped MatrixGroups Pointwise UpperHalfPlane

namespace GeodesicIntersectionEntropy

/-- `Γ \ ℍ` is an orientable hyperbolic surface of finite type with fundamental group `Γ`:
the group is finitely generated and discrete and acts freely. -/
structure IsSurfaceGroup (Γ : Subgroup SL(2, ℝ)) : Prop where
  discrete : DiscreteTopology Γ
  free : ∀ (g : Γ) (z : ℍ), g • z = z → g = 1
  fg : Γ.FG

/-- The surface `Γ \ ℍ` is closed: a compact set meets every orbit. -/
def IsClosedSurface (Γ : Subgroup SL(2, ℝ)) : Prop :=
  ∃ C : Set ℍ, IsCompact C ∧ ∀ z : ℍ, ∃ g : Γ, g • z ∈ C

open Classical in
/-- `q = -χ`, computed from Betti numbers as `b₁ - b₀ - b₂`, where `b₀ = 1` and `b₂` is one for a
closed surface and zero otherwise. -/
noncomputable def negEuler (Γ : Subgroup SL(2, ℝ)) : ℝ :=
  (Module.finrank ℤ (Additive (Abelianization Γ)) : ℝ) - 1 - if IsClosedSurface Γ then 1 else 0

/-- Translation length of an isometry. -/
noncomputable def trLength (g : SL(2, ℝ)) : ℝ := ⨅ z : ℍ, dist z (g • z)

/-- The points that are moved by the least distance. For a hyperbolic element this is its axis. -/
def axis (g : SL(2, ℝ)) : Set ℍ := {z | dist z (g • z) = trLength g}

/-- Hyperbolic elements of `SL(2, ℝ)`. -/
def IsHyp (g : SL(2, ℝ)) : Prop := 2 < |g.val.trace|

/-- Two geodesic lines cross if they are distinct and meet. -/
def Crosses (a b : Set ℍ) : Prop := a ≠ b ∧ (a ∩ b).Nonempty

variable (Γ : Subgroup SL(2, ℝ))

/-- `g` represents a primitive, essential, nonperipheral closed geodesic. Elements around a cusp
are not hyperbolic. On a closed surface nothing is peripheral. Otherwise a boundary geodesic of the
Nielsen core is crossed by no closed geodesic, while every other closed geodesic is crossed by
one. -/
structure IsGeod (g : Γ) : Prop where
  hyp : IsHyp g
  primitive : ∀ (h : Γ) (n : ℕ), h ^ n = g → n = 1
  nonperipheral : IsClosedSurface Γ ∨ ∃ h : Γ, IsHyp h ∧ Crosses (axis g) (axis h)

/-- Length of a free homotopy class. -/
noncomputable def classLength (c : ConjClasses Γ) : ℝ := ⨅ g : {g : Γ // ConjClasses.mk g = c},
  trLength g.1

/-- All lifts to the upper half-plane of the closed geodesics in `M`. -/
def lifts (M : Set (ConjClasses Γ)) : Set (Set ℍ) := {a | ∃ g : Γ, ConjClasses.mk g ∈ M ∧ a = axis g}

/-- Unordered pairs of crossing lifts. -/
def crossingPairs (M : Set (ConjClasses Γ)) : Set (Set (Set ℍ)) :=
  {P | ∃ a ∈ lifts Γ M, ∃ b ∈ lifts Γ M, Crosses a b ∧ P = {a, b}}

/-- The number `J` of unordered transverse parameter pairs, within and between components. -/
noncomputable def crossings (M : Set (ConjClasses Γ)) : ℕ∞ :=
  ((Quotient.mk (MulAction.orbitRel Γ (Set (Set ℍ)))) '' crossingPairs Γ M).encard

/-- The crossing number is finite and at most the real number `K`. -/
def CrossLE (M : Set (ConjClasses Γ)) (K : ℝ) : Prop := ∃ n : ℕ, crossings Γ M = n ∧ (n : ℝ) ≤ K

/-- Oriented multicurves: finite sets of oriented primitive essential nonperipheral closed
geodesics, never containing a geodesic together with its reverse. -/
structure IsMulticurve (M : Finset (ConjClasses Γ)) : Prop where
  geod : ∀ g : Γ, ConjClasses.mk g ∈ M → IsGeod Γ g
  reverse : ∀ g : Γ, ConjClasses.mk g ∈ M → ConjClasses.mk g⁻¹ ∉ M

/-- The multicurves counted by `N_X(L, K)`. -/
def multicurves (L K : ℝ) : Set (Finset (ConjClasses Γ)) :=
  {M | IsMulticurve Γ M ∧ ∑ c ∈ M, classLength Γ c ≤ L ∧ CrossLE Γ M K}

/-- `N_X(L, K)`. -/
noncomputable def countN (L K : ℝ) : ℕ := (multicurves Γ L K).ncard

/-- The unoriented geodesic of `g`: its class and the reversed class. -/
def unoriented (g : Γ) : Set (ConjClasses Γ) := {ConjClasses.mk g, ConjClasses.mk g⁻¹}

/-- `g` represents a geodesic satisfying the two bounds. -/
def Admissible (L K : ℝ) (g : Γ) : Prop :=
  IsGeod Γ g ∧ classLength Γ (ConjClasses.mk g) ≤ L ∧ CrossLE Γ {ConjClasses.mk g} K

/-- `G_X(L, K)`, the number of unoriented primitive geodesics within the two bounds. -/
noncomputable def countG (L K : ℝ) : ℕ := (unoriented Γ '' {g | Admissible Γ L K g}).ncard

/-- Two elements represent unoriented curves of the same topological type: some homeomorphism of
`Γ \ ℍ`, given by a lift `f` and the automorphism `φ` that it induces, takes one curve to the
other or to its reverse. -/
def SameType (g h : Γ) : Prop :=
  ∃ (f : ℍ ≃ₜ ℍ) (φ : Γ ≃* Γ), (∀ (k : Γ) (z : ℍ), f (k • z) = φ k • f z) ∧
    ConjClasses.mk (φ g) ∈ unoriented Γ h

/-- `P_X(L, K)`, the number of topological types represented within the two bounds. -/
noncomputable def countP (L K : ℝ) : ℕ :=
  ((fun g : Γ => {h : Γ | SameType Γ g h}) '' {g | Admissible Γ L K g}).ncard

/-! ## Invariance -/

theorem trLength_bddBelow (g : SL(2, ℝ)) : BddBelow (Set.range fun z : ℍ => dist z (g • z)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩

theorem trLength_nonneg (g : SL(2, ℝ)) : 0 ≤ trLength g := Real.iInf_nonneg fun _ => dist_nonneg

theorem trLength_le (g : SL(2, ℝ)) (z : ℍ) : trLength g ≤ dist z (g • z) :=
  ciInf_le (trLength_bddBelow g) z

theorem dist_conj (g h : SL(2, ℝ)) (z : ℍ) :
    dist (h • z) ((h * g * h⁻¹) • h • z) = dist z (g • z) := by
  rw [← dist_smul h z (g • z)]; simp [smul_smul]

theorem trLength_conj (g h : SL(2, ℝ)) : trLength (h * g * h⁻¹) = trLength g := by
  unfold trLength
  rw [← (MulAction.toPerm h : Equiv.Perm ℍ).iInf_comp]
  exact iInf_congr fun z => dist_conj g h z

theorem dist_inv (g : SL(2, ℝ)) (z : ℍ) : dist z (g⁻¹ • z) = dist z (g • z) := by
  rw [← dist_smul g z (g⁻¹ • z), smul_inv_smul, dist_comm]

theorem trLength_inv (g : SL(2, ℝ)) : trLength g⁻¹ = trLength g :=
  iInf_congr fun z => dist_inv g z

theorem axis_inv (g : SL(2, ℝ)) : axis g⁻¹ = axis g := by
  ext z; simp only [axis, Set.mem_ofPred_eq, dist_inv, trLength_inv]

theorem axis_conj (g h : SL(2, ℝ)) : axis (h * g * h⁻¹) = h • axis g := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have := dist_conj g h (h⁻¹ • z)
  rw [smul_inv_smul] at this
  simp only [axis, Set.mem_ofPred_eq, trLength_conj, this]

theorem isHyp_conj (g h : SL(2, ℝ)) : IsHyp (h * g * h⁻¹) ↔ IsHyp g := by
  unfold IsHyp
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul]
  simp

theorem isHyp_inv (g : SL(2, ℝ)) : IsHyp g⁻¹ ↔ IsHyp g := by
  unfold IsHyp
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, add_comm]

theorem crosses_smul (h : SL(2, ℝ)) (a b : Set ℍ) : Crosses (h • a) (h • b) ↔ Crosses a b := by
  unfold Crosses
  rw [← Set.smul_set_inter, Set.smul_set_nonempty, Ne, Ne, smul_left_cancel_iff]

variable {Γ}

/-- The length of the class of `g` is the translation length of `g`. -/
theorem classLength_mk (g : Γ) : classLength Γ (ConjClasses.mk g) = trLength g := by
  have h : ∀ k : {k : Γ // ConjClasses.mk k = ConjClasses.mk g}, trLength k.1 = trLength g := by
    rintro ⟨k, hk⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hk)
    rw [← trLength_conj k c, ← hc]; simp
  have : Nonempty {k : Γ // ConjClasses.mk k = ConjClasses.mk g} := ⟨⟨g, rfl⟩⟩
  unfold classLength
  rw [iInf_congr h, ciInf_const]

theorem classLength_nonneg (c : ConjClasses Γ) : 0 ≤ classLength Γ c :=
  Real.iInf_nonneg fun _ => trLength_nonneg _

/-- Being a counted geodesic depends only on the conjugacy class. -/
theorem IsGeod.conj {g : Γ} (hg : IsGeod Γ g) (c : Γ) : IsGeod Γ (c * g * c⁻¹) where
  hyp := by simpa using (isHyp_conj (g : SL(2, ℝ)) c).2 hg.hyp
  primitive h n hn := by
    refine hg.primitive (c⁻¹ * h * c) n ?_
    have := conj_pow (i := n) (a := c⁻¹) (b := h)
    rw [inv_inv] at this
    rw [this, hn]; group
  nonperipheral := by
    refine hg.nonperipheral.imp id ?_
    rintro ⟨h, hh, hx⟩
    refine ⟨c * h * c⁻¹, by simpa using (isHyp_conj (h : SL(2, ℝ)) c).2 hh, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, axis_conj]
    exact (crosses_smul _ _ _).2 hx

/-- Reversal preserves the counted geodesics. -/
theorem IsGeod.inv {g : Γ} (hg : IsGeod Γ g) : IsGeod Γ g⁻¹ where
  hyp := by simpa using (isHyp_inv (g : SL(2, ℝ))).2 hg.hyp
  primitive h n hn := hg.primitive h⁻¹ n (by rw [inv_pow, hn, inv_inv])
  nonperipheral := by
    refine hg.nonperipheral.imp id ?_
    rintro ⟨h, hh, hx⟩
    exact ⟨h, hh, by simpa only [Subgroup.coe_inv, axis_inv] using hx⟩

theorem IsGeod.of_mk {g h : Γ} (hg : IsGeod Γ g) (e : ConjClasses.mk g = ConjClasses.mk h) :
    IsGeod Γ h := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  exact hg.conj c

theorem mk_inv_eq {g h : Γ} (e : ConjClasses.mk g = ConjClasses.mk h) :
    ConjClasses.mk g⁻¹ = ConjClasses.mk h⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨c, by group⟩)

/-- The lifts of a class and of its reverse are the same lines. -/
theorem lifts_inv (g : Γ) : lifts Γ {ConjClasses.mk g⁻¹} = lifts Γ {ConjClasses.mk g} := by
  ext a
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, by simpa using mk_inv_eq (Set.mem_singleton_iff.1 hh),
      by rw [Subgroup.coe_inv, axis_inv]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h⁻¹, mk_inv_eq (Set.mem_singleton_iff.1 hh), by rw [Subgroup.coe_inv, axis_inv]⟩

theorem crossings_inv (g : Γ) :
    crossings Γ {ConjClasses.mk g⁻¹} = crossings Γ {ConjClasses.mk g} := by
  unfold crossings crossingPairs; rw [lifts_inv]

end GeodesicIntersectionEntropy
