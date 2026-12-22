import Conjectures.PCFIdealSingle

/-! If one group covers at least half a palette on the test,
each member of this intersection survives with probability at
least one half, by a single union bound. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}

theorem System.Law.large [Nonempty Ω] (h : M.Law F) (pos : 0 < Q)
    {U : Finset V} (len : U.card ≤ Q) (cap : ∀ y ∈ U, Q ≤ (M.colors y).card)
    (large : Q ≤ 2*(U ∩ M.group y).card) :
    (Q:ℝ)/4 ≤ avg (fun ω => ((singles (F ω) U).card:ℝ)) := by
  have each (x : V) (hx : x ∈ U ∩ M.group y) :
      1/2 ≤ prob (fun ω => x ∈ singles (F ω) U) := by
    have eq := (M.same (mem_inter.mp hx).2).1
    let T := U \ M.group x
    have sub : T ⊆ U := sdiff_subset
    have gap : ∀ z ∈ T, x ∉ M.group z :=
      fun _ hz e => (mem_sdiff.mp hz).2 (System.symm e)
    have miss := h.miss pos (fun z hz => cap z (sub hz)) gap
      (S:=∅) (by simp)
    rw [prob_avoids_empty,mul_one,empty_union] at miss
    refine le_trans ?_ (miss.trans (h.single (mem_inter.mp hx).1))
    have sz : 2*T.card ≤ Q := by
      unfold T
      rw [eq]
      have := card_sdiff_add_card_inter U (M.group y)
      omega
    have hs : 2*(T.card:ℝ) ≤ Q := by exact_mod_cast sz
    have le : (T.card:ℝ)/Q ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hs])
    linarith only [le]
  have lower := sum_le_sum (s:=U ∩ M.group y) each
  rw [sum_const,nsmul_eq_mul] at lower
  rw [expected_singletons]
  refine le_trans ?_ (le_trans lower (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun _ _ _ => prob_nonneg _)))
  have size : (Q:ℝ) ≤ 2*(U ∩ M.group y).card := by exact_mod_cast large
  linarith only [size]

end
end PCF
