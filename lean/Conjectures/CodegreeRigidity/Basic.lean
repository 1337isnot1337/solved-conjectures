import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Conjectures.BukhIndependentDistances.Indep

/-!
# Generic rigidity: definitions and the rank of the rigidity matrix

A configuration of a finite vertex set `V` in `ℝ^d` is a map `p : V → Fin d → ℝ`.  It is generic if
its coordinates are algebraically independent over `ℚ`.  Edges are elements of `Sym2 V`, and
`row p e` is the row of the rigidity matrix that belongs to `e` (it is `0` for a loop).
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

/-- A configuration of the vertices in `ℝ^d`. -/
abbrev Cfg (d : ℕ) (V : Type*) := V → Fin d → ℝ

/-- The squared Euclidean distance of the points `p u` and `p v`. -/
def sqDist {d : ℕ} {V : Type*} (p : Cfg d V) (u v : V) : ℝ := (p u - p v) ⬝ᵥ (p u - p v)

/-- The coordinates of the configuration are algebraically independent over `ℚ`. -/
def IsGen {d : ℕ} {V : Type*} (p : Cfg d V) : Prop :=
  AlgebraicIndependent ℚ (fun x : V × Fin d => p x.1 x.2)

/-- The framework `(G,p)` is infinitesimally rigid: every assignment `m` of velocities that
preserves the lengths of the edges to first order preserves all distances to first order. -/
def InfRigid {d : ℕ} {V : Type*} (G : SimpleGraph V) (p : Cfg d V) : Prop :=
  ∀ m : Cfg d V, (∀ u v, G.Adj u v → (p u - p v) ⬝ᵥ (m u - m v) = 0) →
    ∀ u v, (p u - p v) ⬝ᵥ (m u - m v) = 0

/-- `G` is `d`-rigid: every generic framework of `G` in `ℝ^d` is infinitesimally rigid. -/
def IsRigid {V : Type*} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ p : Cfg d V, IsGen p → InfRigid G p

/-- `G` is globally `d`-rigid: every configuration with the same edge lengths as a generic
configuration has the same distances between all pairs of vertices. -/
def GloballyRigid {V : Type*} (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ p : Cfg d V, IsGen p → ∀ q : Cfg d V,
    (∀ u v, G.Adj u v → sqDist q u v = sqDist p u v) → ∀ u v, sqDist q u v = sqDist p u v

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_isGen (d : ℕ) (V : Type*) [Fintype V] : ∃ p : Cfg d V, IsGen p := by
  obtain ⟨x, hx, -⟩ := BukhIndependentDistances.exists_algIndep (ι := V × Fin d)
    (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)
  exact ⟨fun v i => x (v, i), hx⟩

/-! ## Linear independence at generic points -/

theorem linearIndependent_iff_det {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : LinearIndependent ℝ (fun i => A i) ↔ (A * Aᵀ).det ≠ 0 := by
  have key : ∀ c : ι → ℝ, c ᵥ* (A * Aᵀ) = 0 ↔ c ᵥ* A = 0 := by
    intro c
    constructor
    · intro h
      have h2 : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = 0 := by
        have : (c ᵥ* (A * Aᵀ)) ⬝ᵥ c = 0 := by rw [h, zero_dotProduct]
        rw [← vecMul_vecMul, ← Matrix.mulVec_transpose, transpose_transpose,
          dotProduct_comm, Matrix.dotProduct_mulVec] at this
        exact this
      exact dotProduct_self_eq_zero.1 h2
    · intro h
      rw [← vecMul_vecMul, h, zero_vecMul]
  have hs : ∀ c : ι → ℝ, c ᵥ* A = ∑ i, c i • A i := by
    intro c
    ext k
    simp [Matrix.vecMul, dotProduct]
  rw [← not_iff_not, not_not, ← Matrix.exists_vecMul_eq_zero_iff,
    Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨c, h, i, hi⟩
    exact ⟨c, fun h0 => hi (by rw [h0]; rfl), (key c).2 (by rw [hs]; exact h)⟩
  · rintro ⟨c, h0, h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    exact ⟨c, by rw [← hs]; exact (key c).1 h, i, hi⟩

/-- Vectors with polynomial entries that are linearly independent at some real point are linearly
independent at every generic point. -/
theorem linearIndependent_generic {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → κ → MvPolynomial σ ℚ) (q p : σ → ℝ) (hp : AlgebraicIndependent ℚ p)
    (h : LinearIndependent ℝ (fun i k => MvPolynomial.aeval q (F i k))) :
    LinearIndependent ℝ (fun i k => MvPolynomial.aeval p (F i k)) := by
  classical
  have key : ∀ x : σ → ℝ, (Matrix.of (fun i k => MvPolynomial.aeval x (F i k)) *
      (Matrix.of (fun i k => MvPolynomial.aeval x (F i k)))ᵀ).det =
      MvPolynomial.aeval x ((Matrix.of F * (Matrix.of F)ᵀ).det) := by
    intro x
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mul_apply]
  have h1 := (linearIndependent_iff_det (Matrix.of fun i k => MvPolynomial.aeval q (F i k))).1 h
  refine (linearIndependent_iff_det (Matrix.of fun i k => MvPolynomial.aeval p (F i k))).2 ?_
  rw [key] at h1 ⊢
  intro h0
  apply h1
  have h2 : (Matrix.of F * (Matrix.of F)ᵀ).det = 0 := (injective_iff_map_eq_zero _).1 hp _ h0
  rw [h2, map_zero]

/-! ## Rows of the rigidity matrix -/

/-- The row of the rigidity matrix of the pair `u, v`. -/
def rowFun (p : Cfg d V) (u v : V) : V × Fin d → ℝ :=
  fun x => ((if x.1 = u then 1 else 0) - (if x.1 = v then 1 else 0)) * (p u x.2 - p v x.2)

/-- The row of the rigidity matrix of an unordered pair. -/
def row (p : Cfg d V) : Sym2 V → (V × Fin d → ℝ) :=
  Sym2.lift ⟨rowFun p, fun u v => by ext x; simp only [rowFun]; ring⟩

@[simp] theorem row_mk (p : Cfg d V) (u v : V) : row p s(u, v) = rowFun p u v := rfl

theorem rowFun_self (p : Cfg d V) (u : V) : rowFun p u u = 0 := by ext x; simp [rowFun]

theorem rowFun_dot (p : Cfg d V) (u v : V) (m : V × Fin d → ℝ) :
    rowFun p u v ⬝ᵥ m = (p u - p v) ⬝ᵥ ((fun i => m (u, i)) - fun i => m (v, i)) := by
  simp only [dotProduct, rowFun, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
  ring

/-- A vector lies in a span iff every functional that vanishes on the set vanishes on it. -/
theorem mem_span_iff_dot {κ : Type*} [Fintype κ] (s : Set (κ → ℝ)) (x : κ → ℝ) :
    x ∈ span ℝ s ↔ ∀ m : κ → ℝ, (∀ y ∈ s, y ⬝ᵥ m = 0) → x ⬝ᵥ m = 0 := by
  classical
  constructor
  · intro hx m hm
    induction hx using Submodule.span_induction with
    | mem y hy => exact hm y hy
    | zero => simp
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  · intro h
    by_contra hx
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hx
    have hf' : ∀ y, f y = y ⬝ᵥ (fun k => f (Pi.single k 1)) := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ f y]
      simp only [dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    apply hf
    rw [hf']
    apply h
    intro y hy
    rw [← hf']
    exact hle (subset_span hy)

/-! ## The rank of an edge set -/

/-- The span of the rows of an edge set. -/
def rs (p : Cfg d V) (E : Set (Sym2 V)) : Submodule ℝ (V × Fin d → ℝ) := span ℝ (row p '' E)

/-- The rank of an edge set in the framework `p`. -/
noncomputable def rk (p : Cfg d V) (E : Set (Sym2 V)) : ℕ := finrank ℝ (rs p E)

theorem rs_mono (p : Cfg d V) {E F : Set (Sym2 V)} (h : E ⊆ F) : rs p E ≤ rs p F :=
  span_mono (Set.image_mono h)

theorem rk_mono (p : Cfg d V) {E F : Set (Sym2 V)} (h : E ⊆ F) : rk p E ≤ rk p F :=
  Submodule.finrank_mono (rs_mono p h)

theorem rs_union (p : Cfg d V) (E F : Set (Sym2 V)) : rs p (E ∪ F) = rs p E ⊔ rs p F := by
  rw [rs, Set.image_union, span_union]; rfl

theorem row_mem {p : Cfg d V} {E : Set (Sym2 V)} {e : Sym2 V} (h : e ∈ E) : row p e ∈ rs p E :=
  subset_span ⟨e, h, rfl⟩

theorem rs_le {p : Cfg d V} {E : Set (Sym2 V)} {L : Submodule ℝ (V × Fin d → ℝ)} :
    rs p E ≤ L ↔ ∀ e ∈ E, row p e ∈ L := by
  rw [rs, span_le]
  exact ⟨fun h e he => h ⟨e, he, rfl⟩, by rintro h _ ⟨e, he, rfl⟩; exact h e he⟩

theorem rk_submod (p : Cfg d V) (E F : Set (Sym2 V)) :
    rk p (E ∪ F) + rk p (E ∩ F) ≤ rk p E + rk p F := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (rs p E) (rs p F)
  have h2 : rk p (E ∩ F) ≤ finrank ℝ ↥(rs p E ⊓ rs p F) :=
    Submodule.finrank_mono (le_inf (rs_mono p Set.inter_subset_left)
      (rs_mono p Set.inter_subset_right))
  unfold rk at *
  rw [rs_union]
  omega

theorem rs_eq_of_rk {p : Cfg d V} {E F : Set (Sym2 V)} (h : E ⊆ F) (hr : rk p F ≤ rk p E) :
    rs p E = rs p F :=
  Submodule.eq_of_le_of_finrank_le (rs_mono p h) hr

/-- The entries of a row are polynomials in the coordinates. -/
noncomputable def rowPoly (u v : V) : V × Fin d → MvPolynomial (V × Fin d) ℚ :=
  fun x => ((if x.1 = u then 1 else 0) - (if x.1 = v then 1 else 0)) *
    (MvPolynomial.X (u, x.2) - MvPolynomial.X (v, x.2))

theorem aeval_rowPoly (p : Cfg d V) (u v : V) (x : V × Fin d) :
    MvPolynomial.aeval (fun y : V × Fin d => p y.1 y.2) (rowPoly u v x) = rowFun p u v x := by
  simp only [rowPoly, rowFun, map_mul, map_sub, MvPolynomial.aeval_X]
  congr 2 <;> split_ifs <;> simp

/-- The rank is largest at generic configurations. -/
theorem rk_le_gen {p : Cfg d V} (hp : IsGen p) (q : Cfg d V) (E : Set (Sym2 V)) :
    rk q E ≤ rk p E := by
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (row q '' E)
  choose e he hee using hf
  have h1 : LinearIndependent ℝ (fun i x => MvPolynomial.aeval (fun y : V × Fin d => q y.1 y.2)
      (rowPoly (e i).out.1 (e i).out.2 x)) := by
    convert hli using 1
    funext i x
    rw [aeval_rowPoly, ← hee i]
    conv_rhs => rw [← Quot.out_eq (e i)]
    rfl
  have h2 := linearIndependent_generic _ _ _ hp h1
  have h3 : LinearIndependent ℝ (fun i => row p (e i)) := by
    convert h2 using 1
    funext i x
    rw [aeval_rowPoly]
    conv_lhs => rw [← Quot.out_eq (e i)]
    rfl
  have h4 : span ℝ (Set.range fun i => row p (e i)) ≤ rs p E := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact row_mem (he i)
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h3, Fintype.card_fin] at h5
  exact h5

theorem rk_gen_eq {p q : Cfg d V} (hp : IsGen p) (hq : IsGen q) (E : Set (Sym2 V)) :
    rk p E = rk q E := le_antisymm (rk_le_gen hq p E) (rk_le_gen hp q E)

end CodegreeRigidity
