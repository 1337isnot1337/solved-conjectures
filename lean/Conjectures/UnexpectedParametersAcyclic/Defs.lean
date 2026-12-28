import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Conjectures.HollebenSkeletonQuestions.Topology

/-!
# Unexpected systems of parameters: definitions

Simplicial complexes are Mathlib's `PreAbstractSimplicialComplex` on a finite vertex type. Their
faces are nonempty, and `HollebenSkeletonQuestions.IsFace` adds the empty face. The Stanley–Reisner
ideal, the graded pieces of a quotient, the sum of the variables, the dimension and the geometric
realization are those of `HollebenSkeletonQuestions`.
-/

namespace UnexpectedParametersAcyclic

open Finset MvPolynomial HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Reduced simplicial homology -/

/-- The sign of the face `s` in the boundary of the face `insert v s`: it is `(-1) ^ i`, where `i`
is the number of vertices of `s` before `v` in the order `o`. -/
def orderSign (K : Type*) [Field K] (o : LinearOrder V) (v : V) (s : Finset V) : K :=
  letI := o
  (-1) ^ #{u ∈ s | u < v}

/-- The boundary map with signs `ε`. A chain is a function on finite sets of vertices. -/
def boundary {K : Type*} [Field K] (ε : V → Finset V → K) :
    (Finset V → K) →ₗ[K] (Finset V → K) where
  toFun f s := ∑ v ∈ sᶜ, ε v s * f (insert v s)
  map_add' f g := by funext s; simp [mul_add, sum_add_distrib]
  map_smul' c f := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- The function `f` is a chain on the faces with `j` vertices of the family `D`. -/
def IsChainOn {K : Type*} [Field K] (D : Set (Finset V)) (j : ℕ) (f : Finset V → K) : Prop :=
  ∀ s, f s ≠ 0 → s ∈ D ∧ #s = j

/-- Every cycle on the faces with `j` vertices is a boundary. -/
def ExactAt {K : Type*} [Field K] (ε : V → Finset V → K) (D : Set (Finset V)) (j : ℕ) : Prop :=
  ∀ f, IsChainOn D j f → boundary ε f = 0 → ∃ g, IsChainOn D (j + 1) g ∧ boundary ε g = f

/-- The reduced simplicial homology of `Δ` over `K` vanishes in dimension `j - 1`, the dimension of
the faces with `j` vertices. The empty face is included, with `j = 0`. The condition is stated for
every order of the vertices. By `homologyVanishes_iff` one order is enough. -/
def HomologyVanishes (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) (j : ℕ) : Prop :=
  ∀ o : LinearOrder V, ExactAt (orderSign K o) {s | IsFace Δ s} j

/-- The complex is acyclic over `K`: its reduced homology vanishes in all dimensions `≥ -1`. -/
def Acyclic (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) : Prop :=
  ∀ j, HomologyVanishes K Δ j

omit [Fintype V] in
/-- The link of `σ`: the nonempty faces `τ` disjoint from `σ` such that `τ ∪ σ` is a face. -/
def link (Δ : PreAbstractSimplicialComplex V) (σ : Finset V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ.Nonempty ∧ Disjoint τ σ ∧ τ ∪ σ ∈ Δ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.1.mono_left hts,
    (Δ.isRelLowerSet_faces hs.2.2).2 (union_subset_union_left hts) (ht.mono subset_union_left)⟩⟩

/-- The complex is Cohen–Macaulay over `K`: for every face `σ`, also the empty one, the reduced
homology of the link of `σ` vanishes in all dimensions below the dimension of the link. -/
def CohenMacaulay (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) : Prop :=
  ∀ σ, IsFace Δ σ → ∀ j, (∃ τ, IsFace (link Δ σ) τ ∧ j < #τ) → HomologyVanishes K (link Δ σ) j

/-! ### Unexpected systems of parameters -/

/-- The number of faces with `j` elements. This is `f_{j-1}`, and it is `1` for `j = 0`. -/
noncomputable def faceCount (Δ : PreAbstractSimplicialComplex V) (j : ℕ) : ℕ :=
  {s : Finset V | IsFace Δ s ∧ #s = j}.ncard

/-- The `h`-polynomial `∑_j f_{j-1} q^j (1-q)^(d+1-j)` of a `d`-dimensional complex. By
`hilbertSeries_mul_one_sub_pow` it is the numerator of the Hilbert series. -/
noncomputable def hPolynomial (Δ : PreAbstractSimplicialComplex V) (d : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range (d + 2), (faceCount Δ j : Polynomial ℤ) * Polynomial.X ^ j *
    (1 - Polynomial.X) ^ (d + 1 - j)

/-- The ideal `(I_Δ, x_1^a, …, x_n^a)`, which defines the algebra `A(a)`. -/
noncomputable def powerIdeal (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) (a : ℕ) :
    Ideal (MvPolynomial V K) :=
  stanleyReisnerIdeal K Δ ⊔ Ideal.span (Set.range fun v => (X v : MvPolynomial V K) ^ a)

/-- The dimension of the part of degree `t` of `A(a)`. -/
noncomputable def powerDim (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V)
    (a t : ℕ) : ℕ := Module.finrank K (gradedPiece (powerIdeal K Δ a) t)

/-- The ideal `(I_Δ, θ_1, …, θ_{d+1})`. -/
noncomputable def parameterIdeal {K : Type*} [Field K] (Δ : PreAbstractSimplicialComplex V) {d : ℕ}
    (θ : Fin (d + 1) → MvPolynomial V K) : Ideal (MvPolynomial V K) :=
  stanleyReisnerIdeal K Δ ⊔ Ideal.span (Set.range θ)

/-- `θ` is an `a`-unexpected system of parameters of total degree `t` of the `d`-dimensional
complex `Δ`, where `θ i` is homogeneous of degree `δ i`. -/
structure IsUnexpected {K : Type*} [Field K] (Δ : PreAbstractSimplicialComplex V) (d a t : ℕ)
    (δ : Fin (d + 1) → ℕ) (θ : Fin (d + 1) → MvPolynomial V K) : Prop where
  /-- (U1) The `θ i` are homogeneous of positive degree. -/
  homogeneous : ∀ i, (θ i).IsHomogeneous (δ i) ∧ 0 < δ i
  /-- (U1) The quotient of the face ring by the `d + 1` elements has finite length. -/
  finite : Module.Finite K (MvPolynomial V K ⧸ parameterIdeal Δ θ)
  /-- (U2) `∑ deg θ_i + deg h_Δ - d - 1 = t`. -/
  total : ∑ i, δ i + (hPolynomial Δ d).natDegree = t + (d + 1)
  /-- (U3) The sum of the variables lies in the ideal. -/
  sum_mem : sumX V K ∈ parameterIdeal Δ θ
  /-- (U4) The `a`-th power of each variable lies in the ideal. -/
  pow_mem : ∀ v, X v ^ a ∈ parameterIdeal Δ θ
  /-- (U5) `dim A(a)_t ≤ dim A(a)_{t-1}`, where the part of degree `-1` is zero. -/
  dim_le : powerDim K Δ a t ≤ if t = 0 then 0 else powerDim K Δ a (t - 1)

/-- The complex `Δ` of dimension `d` has an `a`-unexpected system of parameters of total degree `t`
over the field `K`. -/
def HasUnexpected (K : Type*) [Field K] (Δ : PreAbstractSimplicialComplex V) (d a t : ℕ) : Prop :=
  ∃ δ, ∃ θ : Fin (d + 1) → MvPolynomial V K, IsUnexpected Δ d a t δ θ

/-! ### Barycentric subdivision -/

noncomputable instance (Γ : PreAbstractSimplicialComplex V) : Fintype Γ := Fintype.ofFinite Γ

omit [Fintype V] in
/-- The barycentric subdivision. Its vertices are the nonempty faces of `Γ`, and its faces are the
nonempty sets of such faces that are totally ordered by inclusion. -/
def subdivision (Γ : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex Γ where
  faces := {c | c.Nonempty ∧ ∀ G ∈ c, ∀ H ∈ c, G.1 ⊆ H.1 ∨ H.1 ⊆ G.1}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun G hG H hH => hs.2 G (hts hG) H (hts hH)⟩⟩

/-- The sum of the vertices of colour `i` of the barycentric subdivision. The colour of a face is
its dimension. -/
noncomputable def colourSum (K : Type*) [Field K] (Γ : PreAbstractSimplicialComplex V) (i : ℕ) :
    MvPolynomial Γ K := ∑ G : Γ with #G.1 = i + 1, X G

/-! ### Balls, cones and collapses -/

omit [DecidableEq V] in
/-- The geometric realization is homeomorphic to the closed unit ball of dimension `d`. -/
def IsBall (Δ : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  Nonempty (realization Δ ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

omit [Fintype V] in
/-- The complex is a cone with apex `v`. -/
def IsCone (Δ : PreAbstractSimplicialComplex V) (v : V) : Prop :=
  {v} ∈ Δ ∧ ∀ s ∈ Δ, insert v s ∈ Δ

omit [Fintype V] [DecidableEq V] in
/-- An elementary collapse: `τ` is the only other face that contains the face `σ`, and `Δ'` is
`Δ` without `σ` and `τ`. -/
def ElementaryCollapse (Δ Δ' : PreAbstractSimplicialComplex V) : Prop :=
  ∃ σ ∈ Δ, ∃ τ ∈ Δ, σ ⊂ τ ∧ (∀ ρ ∈ Δ, σ ⊆ ρ → ρ = σ ∨ ρ = τ) ∧
    ∀ ρ, ρ ∈ Δ' ↔ ρ ∈ Δ ∧ ρ ≠ σ ∧ ρ ≠ τ

omit [Fintype V] [DecidableEq V] in
/-- The complex is collapsible: elementary collapses lead to a complex with a single vertex. -/
def Collapsible (Δ : PreAbstractSimplicialComplex V) : Prop :=
  ∃ (v : V) (P : PreAbstractSimplicialComplex V), (∀ s, s ∈ P ↔ s = {v}) ∧
    Relation.ReflTransGen ElementaryCollapse Δ P

end UnexpectedParametersAcyclic
