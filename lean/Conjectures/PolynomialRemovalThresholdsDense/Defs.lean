import Conjectures.HomomorphismThresholdPositivity.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.ZMod.Basic

/-!
# Polynomial removal thresholds: definitions

The polynomial removal threshold of Fox and Wigderson, as stated by Gishboliner, Jin and Sudakov,
circular colourings, the circular chromatic number, the graphs `K_{p/q}`, the categorical product
of graphs and the family `𝓘_H` of minimal homomorphic images.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph

/-- The set of edges of a copy of `H` in `G`. -/
def copyEdges {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G) :
    Set (Sym2 V) := Sym2.map f '' H.edgeSet

/-- `G` contains at least `t` pairwise edge-disjoint copies of `H`. -/
def HasDisjointCopies {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ 𝒞 : Finset (Copy H G), (𝒞 : Set (Copy H G)).PairwiseDisjoint copyEdges ∧ t ≤ 𝒞.card

open Classical in
/-- The numbers `δ ∈ [0, 1]` such that every graph with `n` vertices, minimum degree at least
`γ n` and `ε n²` edge-disjoint copies of `H` contains at least `δ n^h` copies of `H`. A copy is an
injective homomorphism, so `labelledCopyCount` counts copies. -/
def removalSet {W : Type*} [Fintype W] (ε : ℝ) (H : SimpleGraph W) (γ : ℝ) : Set ℝ :=
  {δ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), γ * n ≤ G.minDegree →
    HasDisjointCopies H G (ε * (n : ℝ) ^ 2) →
      δ * (n : ℝ) ^ Fintype.card W ≤ G.labelledCopyCount H}

/-- The function `δ(ε, H; γ)`: the largest element of `removalSet ε H γ`. -/
noncomputable def removalDensity {W : Type*} [Fintype W] (ε : ℝ) (H : SimpleGraph W) (γ : ℝ) :
    ℝ := sSup (removalSet ε H γ)

/-- The numbers `γ ∈ [0, 1]` for which `δ(ε, H; γ)` is at least a polynomial in `ε`. -/
def polyRemovalSet {W : Type*} [Fintype W] (H : SimpleGraph W) : Set ℝ :=
  {γ | 0 ≤ γ ∧ γ ≤ 1 ∧ ∃ μ : ℝ, 0 < μ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → μ * ε ^ (1 / μ) ≤ removalDensity ε H γ}

/-- The polynomial removal threshold `δ_poly(H)`. -/
noncomputable def polyRemovalThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  sInf (polyRemovalSet H)

/-- `θ` is an `r`-circular colouring of `H`: adjacent vertices have distance at least `1/r` on the
circle of length one. -/
def IsCircularColouring {W : Type*} (H : SimpleGraph W) (r : ℝ) (θ : W → UnitAddCircle) : Prop :=
  ∀ u v, H.Adj u v → 1 / r ≤ ‖θ v - θ u‖

/-- `H` has an `r`-circular colouring. -/
def CircularColourable {W : Type*} (H : SimpleGraph W) (r : ℝ) : Prop :=
  ∃ θ, IsCircularColouring H r θ

/-- The circular chromatic number: the least `r ≥ 2` for which there is an `r`-circular
colouring. It is attained for finite graphs, see `circularColourable_circularChromaticNumber`. -/
noncomputable def circularChromaticNumber {W : Type*} (H : SimpleGraph W) : ℝ :=
  sInf {r | 2 ≤ r ∧ CircularColourable H r}

/-- The graph `K_{p/q}` on `ℤ_p`: `x` and `y` are adjacent if `y - x ∈ {q, …, p - q}`. (The
condition `x ≠ y` follows from the other two if `q > 0`.) -/
def circularClique (p q : ℕ) [NeZero p] : SimpleGraph (ZMod p) where
  Adj x y := x ≠ y ∧ q ≤ (y - x).val ∧ (y - x).val ≤ p - q
  symm.symm x y := by
    rintro ⟨h, h1, h2⟩
    have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h3 : (x - y).val = p - (y - x).val := by
      rw [← neg_sub y x, ZMod.neg_val, ite_eq_right hne]
    have h4 := ZMod.val_lt (y - x)
    have h5 : 0 < (y - x).val := Nat.pos_of_ne_zero fun h => hne ((ZMod.val_eq_zero _).1 h)
    exact ⟨h.symm, by omega, by omega⟩
  loopless.irrefl x h := h.1 rfl

theorem circularClique_adj {p q : ℕ} [NeZero p] (hq : 0 < q) {x y : ZMod p} :
    (circularClique p q).Adj x y ↔ q ≤ (y - x).val ∧ (y - x).val ≤ p - q := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp at h
  omega

/-- The categorical product of two graphs. -/
def catProd {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A × B) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

/-- The family `𝓘_H` of the minimal finite graphs `H'` with `H → H'`: no proper subgraph of `H'`
receives a homomorphism from `H`. -/
def minimalImages {W : Type} (H : SimpleGraph W) : HomomorphismThresholdPositivity.Family :=
  {K | Finite K.1 ∧ Nonempty (H →g K.2) ∧ ∀ S : K.2.Subgraph, Nonempty (H →g S.coe) → S = ⊤}

end PolynomialRemovalThresholdsDense
