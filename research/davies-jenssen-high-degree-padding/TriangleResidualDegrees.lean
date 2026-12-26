import TriangleResidualTests
import TriangleFreeDegrees

/-! Bounded maximum degree, bounded order, and average degree with arbitrary maximum. -/

open Finset SimpleGraph
open scoped Classical

namespace TriangleFreeIndependenceRatio.Moves
open Edge Thinning

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
private lemma weights_sum (ht : G.CliqueFree 3) :
    (∑ v, Degree.f (d G univ v)) ≤ 1000000 * (G.indepNum : ℤ) := by
  have w := Degree.weighted ht univ
  obtain ⟨I, _, ind, e⟩ := attain G univ
  have := ind.card_le_indepNum
  omega

omit [DecidableEq V] in
private lemma support_sum (ht : G.CliqueFree 3) :
    171717 * (Fintype.card V : ℤ) + 1450 * ↑(excess G 32) ≤
    1000000 * (G.indepNum : ℤ) + 2690 * ↑(∑ v, d G univ v) := by
  have lo := sum_le_sum (s := univ) fun v _ => Degree.support (d G univ v)
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] at lo
  have gap : excess G 32 = ∑ v, (d G univ v - 32) := rfl
  rw [gap]
  simp only [Nat.cast_sum]
  linarith only [lo, weights_sum ht]

omit [DecidableEq V] in
private lemma by_count (ht : G.CliqueFree 3) (hi : MaxDegreeAtMost G univ 28) :
    96850 * Fintype.card V ≤ 1000000 * G.indepNum := by
  have lo := sum_le_sum (s := univ) (fun v hv => Degree.through_28 (hi v hv))
  rw [sum_const, card_univ, nsmul_eq_mul] at lo
  have := weights_sum ht
  omega

omit [DecidableEq V] in
private lemma degree [DecidableRel G.Adj] (v : V) : d G univ v = G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext y
  simp

theorem four_thirds_of_excess [Nonempty V] (ht : G.CliqueFree 3)
    (he : 14592 * Fintype.card V + 492 * excess G 29 ≤ 150688 * G.indepNum) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have h : 14592 * (Fintype.card V : ℚ) + 492 * (excess G 29 : ℚ) ≤
      150688 * (G.indepNum : ℚ) := by exact_mod_cast he
  linarith only [linear_29 ht, h]

private lemma bounded [Nonempty V] (ht : G.CliqueFree 3) (hi : MaxDegreeAtMost G univ 29)
    (hc : 14592 * Fintype.card V ≤ 150688 * G.indepNum) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have zero : excess G 29 = 0 := sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (hi v hv)
  apply four_thirds_of_excess ht
  simpa [zero] using hc

private lemma at_most_28 [Nonempty V] (ht : G.CliqueFree 3) (hi : MaxDegreeAtMost G univ 28) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have := by_count ht hi
  exact bounded ht (fun v hv => (hi v hv).trans (by decide)) (by omega)

theorem four_thirds_of_degree [Nonempty V] [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (hd : G.maxDegree ≤ 28) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  apply at_most_28 ht
  intro v _
  rw [degree]
  exact (G.degree_le_maxDegree v).trans hd

theorem four_thirds_of_order [Nonempty V] (ht : G.CliqueFree 3)
    (hn : Fintype.card V ≤ 299) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have cap (v : V) : d G univ v ≤ G.indepNum :=
    (show G.IsIndepSet (nb G univ v : Set V) from
      indep_iff.mpr fun _ ha _ hb => no_tri ht (mem_nb.mp ha).2 (mem_nb.mp hb).2).card_le_indepNum
  by_cases low : G.indepNum ≤ 28
  · exact at_most_28 ht (fun v _ => (cap v).trans low)
  by_cases mid : G.indepNum ≤ 29
  · exact bounded ht (fun v _ => (cap v).trans mid) (by omega)
  exact Thinning.four_thirds_of_size ht (by omega)

/-- Average degree at most 27.1, allowing arbitrary maximum degree. -/
theorem four_thirds_of_average [Nonempty V] [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (hd : 10 * (∑ v, G.degree v) ≤ 271 * Fintype.card V) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  by_cases dense : Fintype.card V ≤ 10 * G.indepNum
  · exact Thinning.four_thirds_of_size ht dense
  have s := support_sum ht
  simp_rw [degree] at s
  have t : 14540 * Fintype.card V + 472 * excess G 32 ≤ 149380 * G.indepNum := by omega
  have h : 14540 * (Fintype.card V : ℚ) + 472 * (excess G 32 : ℚ) ≤
      149380 * (G.indepNum : ℚ) := by exact_mod_cast t
  linarith only [linear_32 ht, h]

end TriangleFreeIndependenceRatio.Moves
