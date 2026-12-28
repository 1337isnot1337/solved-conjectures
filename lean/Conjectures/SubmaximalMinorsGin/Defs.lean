import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.Weight
import Mathlib.Order.PiLex
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Generic initial ideals of submaximal minors: definitions

Monomial orders are Mathlib's `MonomialOrder`. We define the degree reverse lexicographic order,
initial ideals, generic initial ideals, determinantal ideals, diagonal orders and the two Lefschetz
properties.
-/

namespace SubmaximalMinorsGin

open MvPolynomial Finset
open scoped MonomialOrder

/-! ### The degree reverse lexicographic order -/

/-- A copy of the exponent vectors on `N` variables that carries the degree reverse lexicographic
order, see `revLex_lt_iff`. -/
def RevLex (N : ℕ) : Type := Fin N →₀ ℕ

noncomputable instance (N : ℕ) : AddCommMonoid (RevLex N) :=
  inferInstanceAs (AddCommMonoid (Fin N →₀ ℕ))

/-- The vector of the partial sums `a_1 + ⋯ + a_k` for `k = N, N - 1, …, 1`. -/
noncomputable def partialSums (N : ℕ) : RevLex N →+ Lex (Fin N → ℕ) where
  toFun := fun a : Fin N →₀ ℕ => toLex fun k => ∑ i with i ≤ Fin.rev k, a i
  map_zero' := by
    apply ofLex.injective
    funext k
    exact Finset.sum_const_zero (s := univ.filter fun i : Fin N => i ≤ k.rev) (M := ℕ)
  map_add' := fun a b : Fin N →₀ ℕ => by
    apply ofLex.injective
    funext k
    change ∑ i with i ≤ k.rev, (a i + b i) =
      ∑ i with i ≤ k.rev, a i + ∑ i with i ≤ k.rev, b i
    exact Finset.sum_add_distrib

theorem partialSums_apply {N : ℕ} (a : Fin N →₀ ℕ) (k : Fin N) :
    ofLex (partialSums N a) k = ∑ i with i ≤ Fin.rev k, a i := rfl

theorem sum_le_eq (N : ℕ) (a : Fin N → ℕ) (k : Fin N) :
    ∑ i with i ≤ k, a i = ∑ i with i < k, a i + a k := by
  have h : univ.filter (fun i : Fin N => i ≤ k) = insert k (univ.filter fun i => i < k) := by
    ext i
    simp [le_iff_eq_or_lt]
  rw [h, sum_insert (by simp), add_comm]

theorem partialSums_injective (N : ℕ) : Function.Injective (partialSums N) := by
  intro a b h
  change Fin N →₀ ℕ at a b
  have h1 : ∀ k : Fin N, ∑ i with i ≤ k, a i = ∑ i with i ≤ k, b i := by
    intro k
    have := congrFun (congrArg ofLex h) (Fin.rev k)
    rwa [partialSums_apply, partialSums_apply, Fin.rev_rev] at this
  refine Finsupp.ext fun k => ?_
  induction k using WellFoundedLT.induction with
  | _ k ih =>
    have h2 := h1 k
    rw [sum_le_eq, sum_le_eq, sum_congr rfl fun i hi => ih i (mem_filter.mp hi).2] at h2
    exact Nat.add_left_cancel h2

noncomputable instance (N : ℕ) : LinearOrder (RevLex N) :=
  LinearOrder.lift' (partialSums N) (partialSums_injective N)

theorem partialSums_le {N : ℕ} {a b : RevLex N} : partialSums N a ≤ partialSums N b ↔ a ≤ b :=
  Iff.rfl

instance (N : ℕ) : IsOrderedAddMonoid (RevLex N) where
  add_le_add_left a b h c := by
    rw [← partialSums_le, map_add, map_add]
    exact add_le_add_left (partialSums_le.mpr h) _

instance (N : ℕ) : WellFoundedLT (RevLex N) :=
  ⟨(InvImage.wf (partialSums N) (wellFounded_lt (α := Lex (Fin N → ℕ)))).apply⟩

/-- The degree reverse lexicographic order with `X 0 > X 1 > ⋯`, see `revLex_lt_iff`. -/
noncomputable def revLex (N : ℕ) : MonomialOrder (Fin N) where
  syn := RevLex N
  toSyn := { Equiv.refl (Fin N →₀ ℕ) with map_add' := fun _ _ => rfl }
  toSyn_monotone a b h := by
    refine partialSums_le.mp (Pi.toLex_monotone fun k => ?_)
    exact sum_le_sum fun i _ => h i

theorem revLex_lt_iff_partialSums {N : ℕ} {a b : Fin N →₀ ℕ} :
    a ≺[revLex N] b ↔ ∃ k : Fin N, (∀ j, k < j → ∑ i with i ≤ j, a i = ∑ i with i ≤ j, b i) ∧
      ∑ i with i ≤ k, a i < ∑ i with i ≤ k, b i := by
  change partialSums N a < partialSums N b ↔ _
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨k.rev, fun j hj => ?_, h2⟩
    have := h1 j.rev (show j.rev < k by rwa [← Fin.rev_lt_rev, Fin.rev_rev])
    change ofLex (partialSums N a) j.rev = ofLex (partialSums N b) j.rev at this
    rwa [partialSums_apply, partialSums_apply, Fin.rev_rev] at this
  · rintro ⟨k, h1, h2⟩
    refine ⟨k.rev, fun j hj => ?_, ?_⟩
    · exact h1 j.rev (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hj)
    · change ofLex (partialSums N a) k.rev < ofLex (partialSums N b) k.rev
      rwa [partialSums_apply, partialSums_apply, Fin.rev_rev]

/-- For exponent vectors of the same degree, `a` is smaller than `b` if and only if `a` has the
larger entry at the last place where they differ. -/
theorem revLex_lt_iff_of_degree_eq {N : ℕ} {a b : Fin N →₀ ℕ} (h : a.degree = b.degree) :
    a ≺[revLex N] b ↔ ∃ j : Fin N, b j < a j ∧ ∀ i, j < i → a i = b i := by
  have key : ∀ a : Fin N →₀ ℕ, ∀ k : Fin N,
      a.degree = ∑ i with i ≤ k, a i + ∑ i with k < i, a i := by
    intro a k
    rw [Finsupp.degree_eq_sum, ← sum_filter_add_sum_filter_not univ (fun i => i ≤ k)]
    simp only [not_le]
  have tail : ∀ k : Fin N, (∑ i with i ≤ k, a i < ∑ i with i ≤ k, b i ↔
      ∑ i with k < i, b i < ∑ i with k < i, a i) := by
    intro k; have := key a k; have := key b k; omega
  have mp : ∀ a b : Fin N →₀ ℕ, a.degree = b.degree →
      (∃ j : Fin N, b j < a j ∧ ∀ i, j < i → a i = b i) → a ≺[revLex N] b := by
    rintro a b h ⟨j, hj, hij⟩
    have e : ∀ k, j ≤ k → ∑ i with i ≤ k, a i = ∑ i with i ≤ k, b i := by
      intro k hk
      have h1 : ∑ i with k < i, a i = ∑ i with k < i, b i :=
        sum_congr rfl fun i hi => hij i (hk.trans_lt (mem_filter.mp hi).2)
      have := key a k; have := key b k; omega
    have h0 := e j le_rfl
    rw [sum_le_eq, sum_le_eq] at h0
    have hpos : ∑ i with i < j, a i < ∑ i with i < j, b i := by omega
    have hj0 : 0 < j.1 := by
      by_contra hc
      have : (univ.filter fun i : Fin N => i < j) = ∅ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def, notMem_empty, iff_false]
        omega
      simp [this] at hpos
    rw [revLex_lt_iff_partialSums]
    have hf : (univ.filter fun i : Fin N => i < j) =
        univ.filter fun i => i ≤ (⟨j.1 - 1, by omega⟩ : Fin N) := by
      ext i; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]; omega
    refine ⟨⟨j.1 - 1, by omega⟩, fun k hk => e k ?_, hf ▸ hpos⟩
    simp only [Fin.lt_def, Fin.le_def] at hk ⊢; omega
  refine ⟨fun hlt => ?_, mp a b h⟩
  have hne : a ≠ b := fun e => by simp [e] at hlt
  have hs : (univ.filter fun i => a i ≠ b i).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
    exact hne (Finsupp.ext fun i => not_not.mp (hc (mem_univ i)))
  have hm := (mem_filter.mp (max'_mem _ hs)).2
  have hgt : ∀ i, max' _ hs < i → a i = b i := by
    intro i hi
    by_contra hc
    exact absurd (le_max' _ i (mem_filter.mpr ⟨mem_univ i, hc⟩)) (not_le.mpr hi)
  rcases lt_or_gt_of_ne hm with hc | hc
  · exact absurd (mp b a h.symm ⟨_, hc, fun i hi => (hgt i hi).symm⟩) (lt_asymm hlt)
  · exact ⟨_, hc, hgt⟩

/-- The degree reverse lexicographic order: the degree decides first, and for equal degrees `a` is
smaller than `b` if and only if `a` has the larger entry at the last place where they differ. -/
theorem revLex_lt_iff {N : ℕ} {a b : Fin N →₀ ℕ} :
    a ≺[revLex N] b ↔ a.degree < b.degree ∨
      a.degree = b.degree ∧ ∃ j : Fin N, b j < a j ∧ ∀ i, j < i → a i = b i := by
  have key : ∀ a b : Fin N →₀ ℕ, a.degree < b.degree → a ≺[revLex N] b := by
    intro a b h
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | h0
      · simp [Finsupp.degree_eq_sum] at h
      · exact h0
    have hf : (univ.filter fun i : Fin N => i ≤ (⟨N - 1, by omega⟩ : Fin N)) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, Fin.le_def, iff_true]; omega
    rw [revLex_lt_iff_partialSums]
    refine ⟨⟨N - 1, by omega⟩, fun j hj => ?_, ?_⟩
    · simp only [Fin.lt_def] at hj; omega
    · rwa [hf, ← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum]
  rcases lt_trichotomy a.degree b.degree with h | h | h
  · simp [h, key a b h]
  · simp [h, revLex_lt_iff_of_degree_eq h]
  · simp only [not_lt_of_gt h, h.ne', false_and, or_false, iff_false]
    exact lt_asymm (key b a h)

/-! ### Initial ideals and generic initial ideals -/

variable {σ : Type*} {K : Type*} [Field K]

/-- The initial ideal of `I`: the ideal generated by the leading monomials of the nonzero elements
of `I`. -/
noncomputable def initialIdeal (ord : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun f => monomial (ord.degree f) 1) '' {f | f ∈ I ∧ f ≠ 0})

/-- The substitution that sends the variable `X s` to the linear form `∑ j, g s j * Y j`. -/
noncomputable def subst {τ : Type*} [Fintype τ] (g : Matrix σ τ K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  aeval fun s => ∑ j, C (g s j) * X j

/-- `G` is the generic initial ideal of `I` for the monomial order `ord` on the variables
`Y 0, …, Y (N - 1)`: there is a nonzero polynomial `P` in the entries of a `σ × N` matrix such that
every matrix `g` with `P(g) ≠ 0` is invertible and the initial ideal of `g I` is `G`. -/
def IsGin {N : ℕ} (ord : MonomialOrder (Fin N)) (I : Ideal (MvPolynomial σ K))
    (G : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ P : MvPolynomial (σ × Fin N) K, P ≠ 0 ∧ ∀ g : Matrix σ (Fin N) K,
    eval (fun p => g p.1 p.2) P ≠ 0 →
      Function.Bijective (subst g) ∧ initialIdeal ord (I.map (subst g)) = G

/-- Over an infinite field there is at most one generic initial ideal. -/
theorem IsGin.unique [Infinite K] {N : ℕ} {ord : MonomialOrder (Fin N)}
    {I : Ideal (MvPolynomial σ K)} {G G' : Ideal (MvPolynomial (Fin N) K)}
    (h : IsGin ord I G) (h' : IsGin ord I G') : G = G' := by
  obtain ⟨P, hP, hP'⟩ := h
  obtain ⟨Q, hQ, hQ'⟩ := h'
  have hne : P * Q ≠ 0 := mul_ne_zero hP hQ
  obtain ⟨x, hx⟩ : ∃ x, eval x (P * Q) ≠ 0 := by
    by_contra! hc
    exact hne (MvPolynomial.funext fun x => by simpa using hc x)
  rw [map_mul] at hx
  exact (hP' (fun s j => x (s, j)) (left_ne_zero_of_mul hx)).2.symm.trans
    (hQ' (fun s j => x (s, j)) (right_ne_zero_of_mul hx)).2

open Classical in
/-- The generic initial ideal `gin(I)`, with the value `⊥` if there is none. -/
noncomputable def gin {N : ℕ} (ord : MonomialOrder (Fin N)) (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial (Fin N) K) :=
  if h : ∃ G, IsGin ord I G then h.choose else ⊥

theorem IsGin.gin_eq [Infinite K] {N : ℕ} {ord : MonomialOrder (Fin N)}
    {I : Ideal (MvPolynomial σ K)} {G : Ideal (MvPolynomial (Fin N) K)} (h : IsGin ord I G) :
    gin ord I = G := by
  have h' : ∃ G, IsGin ord I G := ⟨G, h⟩
  rw [gin, dite_eq_left h']
  exact h'.choose_spec.unique h

/-! ### Determinantal ideals and diagonal orders -/

/-- The minor of the generic matrix `(X_{i,j})` with the rows `r` and the columns `c`. -/
noncomputable def minor (K : Type*) [Field K] {m n t : ℕ} (r : Fin t ↪o Fin m)
    (c : Fin t ↪o Fin n) : MvPolynomial (Fin m × Fin n) K :=
  ((Matrix.mvPolynomialX (Fin m) (Fin n) K).submatrix r c).det

/-- The ideal `I_t` generated by the `t`-minors of the generic `m × n` matrix. -/
noncomputable def minorsIdeal (K : Type*) [Field K] (m n t : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) K) :=
  Ideal.span (Set.range fun rc : (Fin t ↪o Fin m) × (Fin t ↪o Fin n) => minor K rc.1 rc.2)

/-- The exponent vector of the main diagonal `∏ X_{r i, c i}` of a minor. -/
noncomputable def mainDiagonal {m n t : ℕ} (r : Fin t ↪o Fin m) (c : Fin t ↪o Fin n) :
    Fin m × Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (r i, c i) 1

/-- A diagonal monomial order: the leading monomial of each minor, of any size, is the product of
its main diagonal. -/
def IsDiagonal (K : Type*) [Field K] {m n : ℕ} (ord : MonomialOrder (Fin m × Fin n)) : Prop :=
  ∀ (t : ℕ) (r : Fin t ↪o Fin m) (c : Fin t ↪o Fin n),
    ord.degree (minor K r c) = mainDiagonal r c

/-! ### Lefschetz properties -/

/-- The component of degree `e` of the graded algebra `R / Q`. -/
noncomputable def component (Q : Ideal (MvPolynomial σ K)) (e : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ Q) :=
  (homogeneousSubmodule σ K e).map (Ideal.Quotient.mkₐ K Q).toLinearMap

/-- Multiplication by `L ^ s` from degree `e` to degree `e + s` of `R / Q` is injective or
surjective. -/
def HasMaxRank (Q : Ideal (MvPolynomial σ K)) (L : MvPolynomial σ K) (s e : ℕ) : Prop :=
  Set.InjOn (fun a => Ideal.Quotient.mk Q L ^ s * a) (component Q e) ∨
    Set.SurjOn (fun a => Ideal.Quotient.mk Q L ^ s * a) (component Q e) (component Q (e + s))

/-- The linear forms `θ 0, …, θ (D - 1)` are a linear system of parameters of `R / J` and a regular
sequence on it: `D` is the Krull dimension of `R / J`, and `R / (J, θ)` has finite length. A graded
quotient `R / J` with such a sequence is Cohen–Macaulay, and in a Cohen–Macaulay quotient each
linear system of parameters is a regular sequence. -/
structure IsRegularLSOP (J : Ideal (MvPolynomial σ K)) {D : ℕ} (θ : Fin D → MvPolynomial σ K) :
    Prop where
  linear : ∀ i, (θ i).IsHomogeneous 1
  dim : ringKrullDim (MvPolynomial σ K ⧸ J) = D
  finite : Module.Finite K (MvPolynomial σ K ⧸ (J ⊔ Ideal.span (Set.range θ)))
  regular : RingTheory.Sequence.IsRegular (MvPolynomial σ K ⧸ J) (List.ofFn θ)

/-- The strong Lefschetz property of the Cohen–Macaulay quotient `R / J`: for some linear system of
parameters `θ` and some linear form `L` all maps `L ^ s` of `R / (J, θ)` in all degrees are
injective or surjective. -/
def HasSLP (J : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ (D : ℕ) (θ : Fin D → MvPolynomial σ K) (L : MvPolynomial σ K), IsRegularLSOP J θ ∧
    L.IsHomogeneous 1 ∧ ∀ s e, HasMaxRank (J ⊔ Ideal.span (Set.range θ)) L s e

/-- The weak Lefschetz property of the Cohen–Macaulay quotient `R / J`: as `HasSLP`, but only for
the multiplication by `L` itself. -/
def HasWLP (J : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ (D : ℕ) (θ : Fin D → MvPolynomial σ K) (L : MvPolynomial σ K), IsRegularLSOP J θ ∧
    L.IsHomogeneous 1 ∧ ∀ e, HasMaxRank (J ⊔ Ideal.span (Set.range θ)) L 1 e

theorem HasSLP.hasWLP {J : Ideal (MvPolynomial σ K)} (h : HasSLP J) : HasWLP J := by
  obtain ⟨D, θ, L, h1, h2, h3⟩ := h
  exact ⟨D, θ, L, h1, h2, h3 1⟩

end SubmaximalMinorsGin
