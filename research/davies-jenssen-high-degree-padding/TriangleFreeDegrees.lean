import TriangleFreeTenth
import TriangleDegreeSum

/-! Discharge the density threshold at maximum degree 26 or order 270. -/

open Finset SimpleGraph
open scoped Classical

namespace TriangleFreeIndependenceRatio.Thinning
open Edge

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
theorem density_count (ht : G.CliqueFree 3) (hi : MaxDegreeAtMost G univ 26) :
    1011 * Fintype.card V ≤ 10000 * G.indepNum := by
  have lo := sum_le_sum (s := univ) (fun x hx => (Degree.value (hi x hx)).1)
  rw [sum_const, card_univ, nsmul_eq_mul] at lo
  have w := Degree.weighted ht univ hi
  obtain ⟨I, _, ind, e⟩ := attain G univ
  have := ind.card_le_indepNum
  omega

theorem four_thirds_of_size [Nonempty V] (ht : G.CliqueFree 3)
    (h : Fintype.card V ≤ 10 * G.indepNum) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  apply four_thirds_of_density ht
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by norm_num) hn, one_mul, mul_comm]
  exact_mod_cast h

theorem four_thirds_of_degree [Nonempty V] [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (h : G.maxDegree ≤ 26) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have hi : MaxDegreeAtMost G univ 26 := by
    intro x _
    have de : d G univ x = G.degree x := by
      rw [← card_neighborFinset_eq_degree]
      apply congrArg Finset.card
      ext y
      simp
    exact de.le.trans ((G.degree_le_maxDegree x).trans h)
  have := density_count ht hi
  exact four_thirds_of_size ht (by omega)

theorem four_thirds_of_order [Nonempty V] (ht : G.CliqueFree 3)
    (h : Fintype.card V ≤ 270) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  apply four_thirds_of_size ht
  by_cases hi : MaxDegreeAtMost G univ 26
  · have := density_count ht hi
    omega
  unfold MaxDegreeAtMost at hi
  push Not at hi
  obtain ⟨v, _, dv⟩ := hi
  have ind : G.IsIndepSet (nb G univ v : Set V) :=
    indep_iff.mpr fun _ ha _ hb => no_tri ht (mem_nb.mp ha).2 (mem_nb.mp hb).2
  have t : d G univ v ≤ G.indepNum := ind.card_le_indepNum
  omega

end TriangleFreeIndependenceRatio.Thinning
