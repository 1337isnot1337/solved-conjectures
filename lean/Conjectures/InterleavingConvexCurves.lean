import Conjectures.InterleavingConvexCurves.MomentCurve
import Conjectures.InterleavingConvexCurves.Tverberg
import Conjectures.InterleavingConvexCurves.WeakNets
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Interleaving sets on convex curves

The results of `results/interleaving-convex-curves/PROOF.md`. Alon, Kaplan, Nivasch, Sharir and
Smorodinsky asked whether the number `j` of points in their Lemma 2.2 on interleaving sets on the
moment curve really has to be quadratic in the dimension `d`.

* `sign_lemma`, `delta_gt`: the Lemma on random sign changes, with the constant `δ > 0.0798`.
* `blocks_common_point`: Theorem 3. The hulls of all transversals of `13q` consecutive blocks of a
  sequence of order at most `q` have a common point.
* `convex_curve_common_point`, `convex_curve_interleaving`: Theorem 1. On a convex curve in `ℝ^d`,
  `d ≥ 1`, the number `j = 13d + 1` is enough.
* `moment_curve_lower_bound`, `no_common_point_succ`, `no_common_point_same`: Theorem 2 and the
  remarks after it. On the moment curve `j = ⌊3d/2⌋ - 1` is not enough.
* `convex_curve_weak_net`: Corollary 4 on weak nets, with a proof of the combinatorial input
  (`stab_bound`).
* `alternating_tverberg`, `tverbergNumber_le`, `tverbergNumber_zero_le`: Corollary 5 on alternating
  Tverberg partitions.

This file adds that points in order along the moment curve are order-type homogeneous, so the
hypothesis of Corollary 5 is satisfied by sequences of every length.
-/

namespace InterleavingConvexCurves

/-- Points in order along the moment curve are order-type homogeneous. -/
theorem momentCurve_orderTypeHomogeneous {d n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) :
    OrderTypeHomogeneous fun i => momentCurve d (t i) := by
  refine ⟨1, by decide, fun g hg => ?_⟩
  have h : (orientationMatrix fun k => momentCurve d (t (g k)))
      = Matrix.vandermonde fun k => t (g k) := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [orientationMatrix, Matrix.vandermonde]
    · simp [orientationMatrix, Matrix.vandermonde]
  rw [h, Matrix.det_vandermonde, sign_eq_one_iff]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  exact sub_pos.2 (ht (hg (Finset.mem_Ioi.1 hj)))

/-- Theorem 1 on the moment curve, the setting of the question of Alon et al. -/
theorem moment_curve_interleaving {d : ℕ} (hd : 1 ≤ d) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ Set.range (momentCurve d))
    (hcard : A.card = 13 * d + 1) :
    ∃ x ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))),
      ∀ B, Interleaving Set.univ (momentCurve d) A B → x ∈ convexHull ℝ B :=
  convex_curve_interleaving hd (momentCurve_isConvexCurve hd) A (by rwa [Set.image_univ]) hcard

/-- For sequences of length `n ≥ t`, removing at most `t` points or exactly `t` points gives the
same condition. -/
theorem forcesAlternating_iff_card_eq {d r t n : ℕ} (hn : t ≤ n) :
    ForcesAlternating d r t n ↔ ∀ x : Fin n → EuclideanSpace ℝ (Fin d), OrderTypeHomogeneous x →
      ∀ R : Finset (Fin n), R.card = t →
        ∃ p, ∀ j < r, p ∈ convexHull ℝ (x '' {i | (i : ℕ) % r = j ∧ i ∉ R}) := by
  refine ⟨fun h x hx R hR => h x hx R hR.le, fun h x hx R hR => ?_⟩
  obtain ⟨R', hRR', hR'⟩ := Finset.exists_superset_card_eq hR (by simpa using hn)
  obtain ⟨p, hp⟩ := h x hx R' hR'
  refine ⟨p, fun j hj => convexHull_mono (Set.image_mono ?_) (hp j hj)⟩
  exact fun i hi => ⟨hi.1, fun h => hi.2 (hRR' h)⟩

/-- A length that forces alternating partitions after the removal of `t` points exceeds `t`. -/
theorem lt_of_forcesAlternating {d r t n : ℕ} (hr : 1 ≤ r) (h : ForcesAlternating d r t n) :
    t < n := by
  by_contra hcon
  obtain ⟨p, hp⟩ := h (fun i => momentCurve d (i : ℕ))
    (momentCurve_orderTypeHomogeneous (t := fun i : Fin n => ((i : ℕ) : ℝ))
      fun i j hij => Nat.cast_lt.2 hij) Finset.univ (by simpa using hcon)
  simpa using hp 0 hr

/-- The inverse Ackermann function starts at `2`: `α x = 2` exactly for `x ≤ 8`. -/
theorem invAckermann_eq_two_iff (x : ℕ) : invAckermann x = 2 ↔ x ≤ 8 := by
  have h8 : alpha 0 x ≤ 3 ↔ x ≤ 8 := by
    rw [alpha_zero, Nat.clog_le_iff_le_pow (by norm_num)]
  constructor
  · intro h
    have := (invAckermann_spec x).2
    rw [h] at this
    exact h8.1 this
  · intro h
    exact le_antisymm (Nat.sInf_le ⟨le_rfl, h8.2 h⟩) (invAckermann_spec x).1

end InterleavingConvexCurves
