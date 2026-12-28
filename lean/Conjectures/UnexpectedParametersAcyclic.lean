import Conjectures.UnexpectedParametersAcyclic.Balls
import Conjectures.UnexpectedParametersAcyclic.SubdivisionHomeomorph
import Conjectures.UnexpectedParametersAcyclic.TheoremThree
import Conjectures.UnexpectedParametersAcyclic.TheoremTwo
import Mathlib.Analysis.Convex.Contractible

/-!
# Unexpected systems of parameters of acyclic complexes

Question 7.2 of Holleben (arXiv:2510.10884) asks whether a contractible or acyclic Cohen–Macaulay
complex can have an `a`-unexpected system of parameters. This file proves the three main theorems.

* `theorem_one`: in every dimension `d ≥ 2` there is a ball that is a cone, hence collapsible, and
  that has such a system over every field. `theorem_one_disc` and `theorem_one_join` give the two
  explicit families.
* `theorem_two`: for `d ≥ 6` the barycentric subdivision of every acyclic Cohen–Macaulay complex of
  dimension `d` has a 2-unexpected system of linear forms. For `d = 5` this holds if every face of
  dimension four lies in at most three facets.
* `exists_contractible_hasUnexpected`: the examples in dimension `d ≥ 2` can be taken with a
  contractible realization.
* `theorem_three`: acyclic complexes of dimension zero or one have no such system.

The definitions are in `Conjectures.UnexpectedParametersAcyclic.Defs`. The Cohen–Macaulay property
is defined by the homology of links.
-/

namespace UnexpectedParametersAcyclic

open HollebenSkeletonQuestions

universe u

/-- **Theorem 1 (1).** The cone over the cycle with `2 m` vertices, `m ≥ 2`, is a disc and a
collapsible cone. Over every field it is acyclic and Cohen–Macaulay and has a 3-unexpected system of
parameters of total degree 4, namely `L`, `u_1 ^ 2` and `u_2 ^ 2`. -/
theorem theorem_one_disc (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m)] :
    dim (cycleCone (2 * m)) = 2 ∧ IsBall (cycleCone (2 * m)) 2 ∧
      IsCone (cycleCone (2 * m)) (.inl ()) ∧ Collapsible (cycleCone (2 * m)) ∧
      ∀ (K : Type u) [Field K], CohenMacaulay K (cycleCone (2 * m)) ∧
        Acyclic K (cycleCone (2 * m)) ∧
        IsUnexpected (cycleCone (2 * m)) 2 3 4 discDegrees (discSystem K m) :=
  ⟨dim_cycleCone (by omega), isBall_cycleCone (by omega), isCone_join_top () _,
    (isCone_join_top () _).collapsible, fun K _ => ⟨cohenMacaulay_cycleCone K (by omega),
      (isCone_join_top () _).acyclic, isUnexpected_cycleCone K hm⟩⟩

/-- **Theorem 1 (2).** For `d ≥ 3` the join of an edge with the boundary of the cross-polytope of
dimension `d - 1` is a ball of dimension `d` and a collapsible cone. Over every field it is acyclic
and Cohen–Macaulay and has a 2-unexpected system of parameters of total degree `d`, namely `L`,
the sums `x_i + x_i'` and `v ^ 2`. Here `s = d - 1`. -/
theorem theorem_one_join (s : ℕ) (hs : 2 ≤ s) :
    dim (edgeJoin s) = s + 1 ∧ IsBall (edgeJoin s) (s + 1) ∧
      IsCone (edgeJoin s) (.inl true) ∧ Collapsible (edgeJoin s) ∧
      ∀ (K : Type u) [Field K], CohenMacaulay K (edgeJoin s) ∧ Acyclic K (edgeJoin s) ∧
        IsUnexpected (edgeJoin s) (s + 1) 2 (s + 1) (edgeDegrees s) (edgeSystem K s) :=
  ⟨dim_edgeJoin s, isBall_edgeJoin s, isCone_join_top true _,
    (isCone_join_top true _).collapsible, fun K _ => ⟨cohenMacaulay_edgeJoin K s,
      (isCone_join_top true _).acyclic, isUnexpected_edgeJoin K hs⟩⟩

/-- **Theorem 1.** For every `d ≥ 2` there is a complex of dimension `d` that is a ball and a cone,
hence collapsible, and that is acyclic and Cohen–Macaulay and has an `a`-unexpected system of
parameters over every field. The total degree is `d (a - 1)`. -/
theorem theorem_one (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Δ : PreAbstractSimplicialComplex V) (a : ℕ),
      dim Δ = d ∧ IsBall Δ d ∧ (∃ v, IsCone Δ v) ∧ Collapsible Δ ∧ 2 ≤ a ∧
      ∀ (K : Type u) [Field K], CohenMacaulay K Δ ∧ Acyclic K Δ ∧
        HasUnexpected K Δ d a (d * (a - 1)) := by
  obtain rfl | h : d = 2 ∨ 3 ≤ d := by omega
  · have : NeZero (2 * 2) := ⟨by omega⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := theorem_one_disc.{u} 2 le_rfl
    exact ⟨_, inferInstance, inferInstance, cycleCone (2 * 2), 3, h1, h2, ⟨_, h3⟩, h4, by omega,
      fun K _ => ⟨(h5 K).1, (h5 K).2.1, _, _, (h5 K).2.2⟩⟩
  · obtain ⟨s, rfl⟩ : ∃ s, d = s + 1 := ⟨d - 1, by omega⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := theorem_one_join.{u} s (by omega)
    refine ⟨_, inferInstance, inferInstance, edgeJoin s, 2, h1, h2, ⟨_, h3⟩, h4, le_rfl,
      fun K _ => ⟨(h5 K).1, (h5 K).2.1, edgeDegrees s, edgeSystem K s, ?_⟩⟩
    rw [show (s + 1) * (2 - 1) = s + 1 by omega]
    exact (h5 K).2.2

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

omit [DecidableEq V] in
/-- The total degree of an unexpected system is at least the degree of the `h`-polynomial. -/
theorem IsUnexpected.natDegree_le {Δ : PreAbstractSimplicialComplex V} {d a t : ℕ}
    {δ : Fin (d + 1) → ℕ} {θ : Fin (d + 1) → MvPolynomial V K} (h : IsUnexpected Δ d a t δ θ) :
    (hPolynomial Δ d).natDegree ≤ t := by
  have h1 : Finset.card (Finset.univ : Finset (Fin (d + 1))) • 1 ≤ ∑ i, δ i :=
    Finset.card_nsmul_le_sum _ _ 1 fun i _ => (h.homogeneous i).2
  have h2 := h.total
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

/-- **Theorem 2.** Let `Γ` be a Cohen–Macaulay and acyclic complex of dimension `d` over `K`. Let
`d ≥ 6`, or let `d = 5` and let every face of dimension four lie in at most three facets. Then the
barycentric subdivision of `Γ` is a Cohen–Macaulay and acyclic complex of dimension `d` whose
realization is homeomorphic to that of `Γ`, and the sums of the vertices of each colour are a
2-unexpected system of parameters of total degree `d`. -/
theorem theorem_two {Γ : PreAbstractSimplicialComplex V} {d : ℕ} (hdim : dim Γ = d)
    (hcm : CohenMacaulay K Γ) (hac : Acyclic K Γ)
    (h : 6 ≤ d ∨ d = 5 ∧ ∀ σ ∈ Γ, σ.card = 5 → {F | IsFacet Γ F ∧ σ ⊆ F}.ncard ≤ 3) :
    dim (subdivision Γ) = d ∧ Nonempty (realization (subdivision Γ) ≃ₜ realization Γ) ∧
      CohenMacaulay K (subdivision Γ) ∧ Acyclic K (subdivision Γ) ∧
      IsUnexpected (subdivision Γ) d 2 d (fun _ => 1) (fun i => colourSum K Γ i) :=
  ⟨(dim_subdivision hac.nonempty).trans hdim, nonempty_subdivision_homeomorph Γ,
    hcm.subdivision hac.nonempty, hac.subdivision, isUnexpected_colourSum hcm hac hdim h⟩

/-- **Theorem 3.** An acyclic complex of dimension zero or one has no `a`-unexpected system of
parameters, for any `a`, any total degree `t` and any field. -/
theorem theorem_three {Δ : PreAbstractSimplicialComplex V} {d : ℕ} (hdim : dim Δ = d) (hd : d ≤ 1)
    (hac : Acyclic K Δ) (a t : ℕ) : ¬ HasUnexpected K Δ d a t :=
  hac.not_hasUnexpected hdim hd a t

/-- Over each field, acyclic Cohen–Macaulay complexes with an unexpected system of parameters exist
exactly in the dimensions `d ≥ 2`. -/
theorem exists_hasUnexpected_iff (K : Type u) [Field K] (d : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Δ : PreAbstractSimplicialComplex V),
      dim Δ = d ∧ CohenMacaulay K Δ ∧ Acyclic K Δ ∧ ∃ a t, HasUnexpected K Δ d a t) ↔ 2 ≤ d := by
  constructor
  · rintro ⟨V, _, _, Δ, h1, -, h2, a, t, h3⟩
    by_contra h
    exact theorem_three h1 (by omega) h2 a t h3
  · intro h
    obtain ⟨V, i1, i2, Δ, a, h1, -, -, -, -, h2⟩ := theorem_one.{u} d h
    exact ⟨V, i1, i2, Δ, h1, (h2 K).1, (h2 K).2.1, a, _, (h2 K).2.2⟩

/-! ### Balls are contractible -/

/-- The realization of a ball is contractible. -/
theorem IsBall.contractibleSpace {V : Type*} [Fintype V] {Δ : PreAbstractSimplicialComplex V}
    {d : ℕ} (h : IsBall Δ d) : ContractibleSpace (realization Δ) := by
  obtain ⟨e⟩ := h
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact e.contractibleSpace

/-- The contractible form of the answer to Question 7.2: in every dimension `d ≥ 2` there is a
complex with a contractible realization that is Cohen–Macaulay and has an unexpected system of
parameters over every field. -/
theorem exists_contractible_hasUnexpected (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Δ : PreAbstractSimplicialComplex V) (a : ℕ),
      dim Δ = d ∧ ContractibleSpace (realization Δ) ∧
      ∀ (K : Type u) [Field K], CohenMacaulay K Δ ∧ HasUnexpected K Δ d a (d * (a - 1)) := by
  obtain ⟨V, i1, i2, Δ, a, h1, h2, -, -, -, h3⟩ := theorem_one.{u} d hd
  exact ⟨V, i1, i2, Δ, a, h1, h2.contractibleSpace, fun K _ => ⟨(h3 K).1, (h3 K).2.2⟩⟩

end UnexpectedParametersAcyclic
