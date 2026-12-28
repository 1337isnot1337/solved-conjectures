import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Cyclic polytopes

The cyclic polytope `C(d, n)` is the convex hull in `ℝ^d` of the points `(t, t^2, …, t^d)` for
`t = 0, 1, …, n - 1`.  Its `k`-dimensional faces are its nonempty exposed subsets whose affine
span has dimension `k`.  This file translates them into sets of parameters: for `k < d` they
correspond to the sets `T` of `k + 1` parameters for which some polynomial of degree at most `d`
is nonnegative at all parameters and vanishes exactly at those in `T`.
-/

namespace EulerianLatticeUpperBound

open Finset

/-- The point `(t, t^2, …, t^d)` of the moment curve. -/
def momentPoint (d : ℕ) (t : ℝ) : Fin d → ℝ := fun j => t ^ (j.val + 1)

/-- The cyclic polytope `C(d, n)`: the convex hull of `n` points of the moment curve. -/
def cyclicPolytope (d n : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range fun i : Fin n => momentPoint d (i.val : ℝ))

/-- The number of `k`-dimensional faces: nonempty exposed subsets with a `k`-dimensional
affine span. -/
noncomputable def faceCount {d : ℕ} (P : Set (Fin d → ℝ)) (k : ℕ) : ℕ :=
  Nat.card {F : Set (Fin d → ℝ) //
    IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k}

/-- `f_k(C(d, n))`. -/
noncomputable def cyclicF (d n k : ℕ) : ℕ := faceCount (cyclicPolytope d n) k

/-- Some polynomial of degree at most `d` is nonnegative at `0, …, n - 1` and vanishes, among these
numbers, exactly at the members of `T`. -/
def IsFace (d : ℕ) {n : ℕ} (T : Finset (Fin n)) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
    ∀ i : Fin n, 0 ≤ p.eval (i.val : ℝ) ∧ (p.eval (i.val : ℝ) = 0 ↔ i ∈ T)

/-! ### Exposed faces of the hull of a finite set -/

section Hull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma le_on_hull (s : Finset E) (l : E →ₗ[ℝ] ℝ) (M : ℝ) (hM : ∀ y ∈ s, l y ≤ M) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : l x ≤ M := by
  have : convexHull ℝ (s : Set E) ⊆ {x | l x ≤ M} :=
    convexHull_min (fun y hy => hM y hy) (convex_halfSpace_le l.isLinear M)
  exact this hx

lemma maximizers_eq [DecidableEq E] (s : Finset E) (l : E →ₗ[ℝ] ℝ) (M : ℝ)
    (hM : ∀ y ∈ s, l y ≤ M) (T : Finset E) (hT : ∀ y, y ∈ T ↔ y ∈ s ∧ l y = M)
    (hne : T.Nonempty) :
    {x ∈ convexHull ℝ (s : Set E) | ∀ y ∈ convexHull ℝ (s : Set E), l y ≤ l x} =
      convexHull ℝ (T : Set E) := by
  have hTs : T ⊆ s := fun y hy => ((hT y).1 hy).1
  obtain ⟨y0, hy0⟩ := hne
  have hy0' := (hT y0).1 hy0
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    have hlx : l x = M := le_antisymm (le_on_hull s l M hM hx)
      (hy0'.2 ▸ hmax y0 (subset_convexHull ℝ _ hy0'.1))
    obtain ⟨w, w0, w1, w2⟩ := Finset.mem_convexHull'.1 hx
    have hs : ∑ y ∈ s, w y * (M - l y) = 0 := by
      have h1 : l x = ∑ y ∈ s, w y * l y := by rw [← w2]; simp
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, w1, one_mul]
      rw [← h1, hlx, sub_self]
    have hz : ∀ y ∈ s, y ∉ T → w y = 0 := by
      intro y hy hyT
      have h2 := (sum_eq_zero_iff_of_nonneg fun y hy =>
        mul_nonneg (w0 y hy) (sub_nonneg.2 (hM y hy))).1 hs y hy
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd ((hT y).2 ⟨hy, by linarith⟩) hyT
    refine Finset.mem_convexHull'.2 ⟨w, fun y hy => w0 y (hTs hy), ?_, ?_⟩
    · rw [← w1]; exact sum_subset hTs hz
    · rw [← w2]; exact sum_subset hTs fun y h1 h2 => by rw [hz y h1 h2, zero_smul]
  · intro hx
    refine ⟨convexHull_mono (by exact_mod_cast hTs) hx, fun y hy => ?_⟩
    have h1 := le_on_hull s l M hM hy
    have h2 := le_on_hull T (-l) (-M) (fun y hy => by simp [((hT y).1 hy).2]) hx
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at h2
    exact h1.trans h2

end Hull

/-! ### The moment curve -/

section Moment

variable {d n : ℕ}

/-- The vertex with number `i`. -/
def vert (d : ℕ) {n : ℕ} (i : Fin n) : Fin d → ℝ := momentPoint d (i.val : ℝ)

/-- The face spanned by the vertices in `T`. -/
def hullOf (d : ℕ) {n : ℕ} (T : Finset (Fin n)) : Set (Fin d → ℝ) := convexHull ℝ (vert d '' (T : Set (Fin n)))

lemma affineIndependent_vert (T : Finset (Fin n)) (hT : #T ≤ d + 1) :
    AffineIndependent ℝ fun i : T => vert d i.1 := by
  classical
  rw [affineIndependent_iff]
  intro s w h0 h1 e he
  have hmom : ∀ m, m ≤ d → ∑ i ∈ s, w i * (i.1.val : ℝ) ^ m = 0 := by
    intro m hm
    rcases m with _ | m
    · simpa using h0
    · have := congrFun h1 ⟨m, hm⟩
      simpa [vert, momentPoint] using this
  set q : Polynomial ℝ := ∏ j ∈ s.erase e, (Polynomial.X - Polynomial.C (j.1.val : ℝ)) with hq
  have hdeg : q.natDegree < d + 1 := by
    rw [hq, Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    have h2 : #s ≤ #T := by simpa using card_le_univ s
    have h3 := card_erase_lt_of_mem he
    omega
  have h2 : ∑ i ∈ s, w i * q.eval (i.1.val : ℝ) = 0 := by
    simp only [Polynomial.eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun m hm => ?_
    have := hmom m (by rw [mem_range] at hm; omega)
    calc ∑ i ∈ s, w i * (q.coeff m * (i.1.val : ℝ) ^ m) =
        q.coeff m * ∑ i ∈ s, w i * (i.1.val : ℝ) ^ m := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [sum_eq_single e] at h2
  · refine (mul_eq_zero.1 h2).resolve_right ?_
    rw [hq, Polynomial.eval_prod]
    refine prod_ne_zero_iff.2 fun j hj => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [sub_ne_zero]
    intro h
    exact (mem_erase.1 hj).1 (Subtype.ext (Fin.ext (Nat.cast_injective h.symm)))
  · intro i hi hie
    rw [hq, Polynomial.eval_prod, prod_eq_zero (mem_erase.2 ⟨hie, hi⟩), mul_zero]
    simp
  · exact fun h => absurd he h

lemma vectorSpan_hullOf (T : Finset (Fin n)) :
    vectorSpan ℝ (hullOf d T) = vectorSpan ℝ (vert d '' (T : Set (Fin n))) := by
  rw [← direction_affineSpan, ← direction_affineSpan, hullOf, affineSpan_convexHull]

lemma finrank_hullOf (T : Finset (Fin n)) (k : ℕ) (hT : #T = k + 1) (hk : k ≤ d) :
    Module.finrank ℝ (vectorSpan ℝ (hullOf d T)) = k := by
  have h := (affineIndependent_vert (d := d) T (by omega)).finrank_vectorSpan (n := k) (by simpa using hT)
  have e : (Set.range fun i : T => vert d i.1) = vert d '' (T : Set (Fin n)) := by
    ext x; simp
  rw [vectorSpan_hullOf, ← e, h]

lemma card_of_finrank (T : Finset (Fin n)) (k : ℕ) (hne : T.Nonempty) (hk : k < d)
    (h : Module.finrank ℝ (vectorSpan ℝ (hullOf d T)) = k) : #T = k + 1 := by
  have hpos := hne.card_pos
  by_cases hT : #T ≤ d + 1
  · have := finrank_hullOf (d := d) T (#T - 1) (by omega) (by omega)
    omega
  · obtain ⟨T', h1, h2⟩ := exists_subset_card_eq (show d + 1 ≤ #T by omega)
    have h3 := finrank_hullOf (d := d) T' d h2 le_rfl
    have h4 : vectorSpan ℝ (hullOf d T') ≤ vectorSpan ℝ (hullOf d T) :=
      vectorSpan_mono ℝ (convexHull_mono (Set.image_mono (by exact_mod_cast h1)))
    have := Submodule.finrank_mono h4
    omega

lemma cyclicPolytope_eq [DecidableEq (Fin d → ℝ)] : cyclicPolytope d n =
    convexHull ℝ ((univ.image (vert d (n := n)) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  simp only [cyclicPolytope, coe_image, coe_univ, Set.image_univ]
  rfl

/-- The maximizers of a linear functional. -/
lemma maximizers_hullOf (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (M : ℝ)
    (hM : ∀ i : Fin n, l (vert d i) ≤ M) (T : Finset (Fin n))
    (hT : ∀ i, l (vert d i) = M ↔ i ∈ T) (hne : T.Nonempty) :
    {x ∈ cyclicPolytope d n | ∀ y ∈ cyclicPolytope d n, l y ≤ l x} = hullOf d T := by
  classical
  have h := maximizers_eq (univ.image (vert d (n := n))) l M (by simpa using hM)
    (T.image (vert d)) (by
      intro y
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (hT i).2 hi⟩
      · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, (hT i).1 h, rfl⟩) (hne.image _)
  rw [cyclicPolytope_eq, h, hullOf, coe_image]

/-- Linear functionals on the moment curve are polynomials. -/
lemma exists_functional (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    ∃ l : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ i : Fin n, l (vert d i) = p.coeff 0 - p.eval (i.val : ℝ) := by
  refine ⟨-∑ j : Fin d, p.coeff (j.val + 1) • LinearMap.proj j, fun i => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), sum_range_succ']
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    vert, momentPoint, smul_eq_mul, pow_zero, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff (j + 1) * (i.val : ℝ) ^ (j + 1)) d]
  ring

lemma exists_polynomial (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (M : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ i : Fin n, p.eval (i.val : ℝ) = M - l (vert d i) := by
  classical
  refine ⟨Polynomial.C M - ∑ j : Fin d, Polynomial.C (l (Pi.single j 1)) *
    Polynomial.X ^ (j.val + 1), ?_, fun i => ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2
  · have h : l (vert d i) = ∑ j : Fin d, l (Pi.single j 1) * (i.val : ℝ) ^ (j.val + 1) := by
      conv_lhs => rw [← Finset.univ_sum_single (vert d i)]
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      have : (Pi.single j (vert d i j) : Fin d → ℝ) = vert d i j • Pi.single j 1 := by
        rw [← Pi.single_smul]; simp
      rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
    rw [h]; simp [Polynomial.eval_finsetSum]

/-- The members of `T` are the vertices on the face spanned by `T`. -/
lemma isFace_spec {T : Finset (Fin n)} (hT : IsFace d T) (hne : T.Nonempty) :
    IsExposed ℝ (cyclicPolytope d n) (hullOf d T) ∧ ∀ i, vert d i ∈ hullOf d T ↔ i ∈ T := by
  obtain ⟨p, hp, h⟩ := hT
  obtain ⟨l, hl⟩ := exists_functional (n := n) p hp
  have hM : ∀ i : Fin n, l (vert d i) ≤ p.coeff 0 := fun i => by rw [hl]; linarith [(h i).1]
  have hT : ∀ i : Fin n, l (vert d i) = p.coeff 0 ↔ i ∈ T := fun i => by
    rw [hl, ← (h i).2]; constructor <;> intro h <;> linarith
  have e := maximizers_hullOf l _ hM T hT hne
  constructor
  · intro _
    exact ⟨LinearMap.toContinuousLinearMap l, e.symm⟩
  · intro i
    refine ⟨fun hi => ?_, fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
    rw [← e] at hi
    obtain ⟨j, hj⟩ := hne
    have h1 := hi.2 (vert d j) (subset_convexHull ℝ _ ⟨j, rfl⟩)
    rw [(hT j).2 hj] at h1
    exact (hT i).1 (le_antisymm (hM i) h1)

/-- The faces of `C(d, n)` of dimension `k < d` correspond to the sets `T` with `k + 1` elements
that satisfy `IsFace d T`. -/
theorem cyclicF_eq (d n k : ℕ) (hk : k < d) :
    cyclicF d n k = Nat.card {T : Finset (Fin n) // #T = k + 1 ∧ IsFace d T} := by
  classical
  symm
  have hne : ∀ T : Finset (Fin n), #T = k + 1 → T.Nonempty := fun T h =>
    card_pos.1 (by omega)
  refine Nat.card_eq_of_bijective (fun T => ⟨hullOf d T.1, (isFace_spec T.2.2 (hne _ T.2.1)).1,
    ((hne _ T.2.1).to_set.image _).convexHull, finrank_hullOf _ _ T.2.1 hk.le⟩) ⟨?_, ?_⟩
  · intro T T' h
    have h' : hullOf d T.1 = hullOf d T'.1 := congrArg Subtype.val h
    refine Subtype.ext (ext fun i => ?_)
    rw [← (isFace_spec T.2.2 (hne _ T.2.1)).2 i, ← (isFace_spec T'.2.2 (hne _ T'.2.1)).2 i, h']
  · rintro ⟨F, hF, hFne, hFr⟩
    obtain ⟨l, hl⟩ := hF hFne
    obtain ⟨x, hx⟩ := hFne
    have hnn : Nonempty (Fin n) := by
      by_contra h0
      have : IsEmpty (Fin n) := not_nonempty_iff.1 h0
      rw [hl] at hx
      have := hx.1
      rw [cyclicPolytope, Set.range_eq_empty, convexHull_empty] at this
      exact this
    obtain ⟨i0, -, hi0⟩ := exists_max_image univ (fun i : Fin n => l (vert d i)) univ_nonempty
    set T : Finset (Fin n) := {i | l (vert d i) = l (vert d i0)} with hTdef
    have hTne : T.Nonempty := ⟨i0, by simp [hTdef]⟩
    have e := maximizers_hullOf (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (l (vert d i0))
      (fun i => hi0 i (mem_univ i)) T (fun i => by simp [hTdef]) hTne
    have hFT : F = hullOf d T := hl.trans e
    obtain ⟨p, hp, hpe⟩ := exists_polynomial (n := n) (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (l (vert d i0))
    refine ⟨⟨T, card_of_finrank T k hTne hk (hFT ▸ hFr), p, hp, fun i => ?_⟩, Subtype.ext hFT.symm⟩
    rw [hpe i]
    refine ⟨sub_nonneg.2 (hi0 i (mem_univ i)), ?_⟩
    rw [sub_eq_zero, hTdef, mem_filter]
    simp [eq_comm]

end Moment

end EulerianLatticeUpperBound
