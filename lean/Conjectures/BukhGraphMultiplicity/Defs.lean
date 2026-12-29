import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Eigenvalue multiplicities of graphs: definitions
-/

namespace BukhGraphMultiplicity

open Matrix Polynomial

/-- The multiplicity of the real number `μ` as an eigenvalue of a real matrix `A`: the dimension
of its eigenspace. (All matrices used below are symmetric, so this is also the algebraic
multiplicity.) -/
noncomputable def mult {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (μ : ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ)

open Classical in
/-- The multiplicity of `μ` as an adjacency eigenvalue of a finite simple graph. -/
noncomputable def graphMult {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) : ℕ :=
  mult (G.adjMatrix ℝ) μ

/-- `Es n μ` is the largest multiplicity of `μ` as an adjacency eigenvalue of a simple graph on
`n` vertices. -/
noncomputable def Es (n : ℕ) (μ : ℝ) : ℕ :=
  Finset.univ.sup fun G : SimpleGraph (Fin n) => graphMult G μ

/-- A totally real algebraic integer, given as a real number: all complex conjugates are real. -/
def TotallyRealInt (μ : ℝ) : Prop :=
  IsIntegral ℤ μ ∧ ∀ z : ℂ, aeval z (minpoly ℚ μ) = 0 → z.im = 0

/-- The degree of an algebraic number. -/
noncomputable def deg (μ : ℝ) : ℕ := (minpoly ℚ μ).natDegree

/-- `μ` is representable if some nonempty symmetric integer matrix has only conjugates of `μ` as
eigenvalues. -/
def Representable (μ : ℝ) : Prop :=
  ∃ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ), 0 < n ∧ H.IsSymm ∧
    ∀ z : ℝ, 0 < mult (H.map (Int.cast : ℤ → ℝ)) z → aeval z (minpoly ℚ μ) = 0

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem mem_eigenspace {A : Matrix n n ℝ} {μ : ℝ} {x : n → ℝ} :
    x ∈ Module.End.eigenspace (Matrix.toLin' A) μ ↔ A *ᵥ x = μ • x := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

/-- An injective linear map into eigenvectors bounds the multiplicity from below. -/
theorem le_mult_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Matrix n n ℝ} {μ : ℝ} (L : V →ₗ[ℝ] (n → ℝ)) (hL : Function.Injective L)
    (h : ∀ v, A *ᵥ L v = μ • L v) : Module.finrank ℝ V ≤ mult A μ :=
  LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict _ L fun v => mem_eigenspace.2 (h v))
    fun _ _ hab => hL (congrArg Subtype.val hab)

theorem mult_le_mult_reindex (e : n ≃ m) (A : Matrix n n ℝ) (μ : ℝ) :
    mult A μ ≤ mult (A.submatrix e.symm e.symm) μ := by
  refine le_mult_of_injective ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap ∘ₗ
    (Module.End.eigenspace (Matrix.toLin' A) μ).subtype)
    ((LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective.comp Subtype.val_injective) fun v => ?_
  have h := mem_eigenspace.1 v.2
  change A.submatrix e.symm e.symm *ᵥ (v.1 ∘ e.symm) = μ • (v.1 ∘ e.symm)
  rw [submatrix_mulVec_equiv]
  simp only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, h]
  rfl

theorem mult_reindex (e : n ≃ m) (A : Matrix n n ℝ) (μ : ℝ) :
    mult (A.submatrix e.symm e.symm) μ = mult A μ := by
  refine le_antisymm ?_ (mult_le_mult_reindex e A μ)
  have := mult_le_mult_reindex e.symm (A.submatrix e.symm e.symm) μ
  simpa using this

theorem graphMult_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) : graphMult G μ = mult (G.adjMatrix ℝ) μ := by
  unfold graphMult
  congr!

theorem graphMult_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (μ : ℝ) : graphMult G μ = graphMult H μ := by
  classical
  unfold graphMult
  have := mult_reindex e.toEquiv (G.adjMatrix ℝ) μ
  rw [← this]
  congr 1
  ext a b
  simp only [submatrix_apply, SimpleGraph.adjMatrix_apply]
  congr 1
  exact propext (e.symm.map_adj_iff (v := a) (w := b))

theorem graphMult_le_Es {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    graphMult G μ ≤ Es (Fintype.card V) μ := by
  classical
  let e := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have h : graphMult G μ = graphMult G' μ := graphMult_iso (SimpleGraph.Iso.map e G) μ
  rw [h]
  exact Finset.le_sup (f := fun G : SimpleGraph (Fin (Fintype.card V)) => graphMult G μ)
    (Finset.mem_univ G')

theorem Es_le {n : ℕ} {μ : ℝ} {b : ℕ} (h : ∀ G : SimpleGraph (Fin n), graphMult G μ ≤ b) :
    Es n μ ≤ b := Finset.sup_le fun G _ => h G

theorem exists_graph_Es (n : ℕ) (μ : ℝ) :
    ∃ G : SimpleGraph (Fin n), graphMult G μ = Es n μ := by
  obtain ⟨G, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (SimpleGraph (Fin n)))
    Finset.univ_nonempty fun G => graphMult G μ
  exact ⟨G, h.symm⟩

end BukhGraphMultiplicity
