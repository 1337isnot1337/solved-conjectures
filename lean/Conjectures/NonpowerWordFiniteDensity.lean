import Conjectures.NonpowerWordFiniteParts

/-! Approximate an infinite partition by its first n+1 entries. Move the
discarded tail into the first entry. This keeps the order and the total
mass, and gives coordinatewise convergence on the unit face. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def foldedHead (x : RankSpace) (n i : ℕ) : ℝ :=
  if i < n+1 then x i + if i = 0 then 1 - headSum (n+1) x else 0 else 0

theorem folded_data {x : RankSpace} (h : massPartition x) (n : ℕ) :
    ∃ s : Parts, NonnegativeParts s ∧ s.sum = 1 ∧ orderedParts s = foldedHead x n := by
  let z := foldedHead x n
  have hn (i : ℕ) : 0 ≤ z i := by
    unfold z foldedHead
    split
    · exact add_nonneg (h.1 i) (by split; exact sub_nonneg.mpr (h.sub.2.2 _); exact le_rfl)
    exact le_rfl
  have hz (i : ℕ) (hi : n+1 ≤ i) : z i = 0 := ite_eq_right (not_lt.mpr hi)
  have hd : Antitone z := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    by_cases hj : j < n+1
    · have hi := hlt.trans hj
      have hne : j ≠ 0 := by omega
      simp [z,foldedHead,hi,hj,hne]
      split
      · exact (h.2.1 hlt.le).trans (le_add_of_nonneg_right (sub_nonneg.mpr (h.sub.2.2 _)))
      simpa using h.2.1 hlt.le
    rw [hz _ (not_lt.mp hj)]
    exact hn _
  refine ⟨prefixParts z (n+1),?_,?_,(finite_ranks hn hd hz rfl).2⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact hn _
  rw [prefixParts_sum,headSum]
  have he (i : ℕ) (hi : i ∈ range (n+1)) : z i =
      x i + if i = 0 then 1 - headSum (n+1) x else 0 := ite_eq_left (mem_range.mp hi)
  rw [sum_congr rfl he,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.succ_pos n))]
  exact add_sub_cancel _ _

theorem folded_limit {x : RankSpace} (h : massPartition x) :
    Tendsto (foldedHead x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ht : Tendsto (fun n => headSum (n+1) x) atTop (𝓝 1) :=
    h.2.2.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  by_cases hi : i = 0
  · have hs := (tendsto_const_nhds (x := x i)).add ((tendsto_const_nhds (x := (1:ℝ))).sub ht)
    rw [sub_self,add_zero] at hs
    exact hs.congr fun n => by simp [foldedHead,hi]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  simp [foldedHead,hi,show i < n+1 by omega]

theorem finite_bound {f g : RankTest} {C : ℝ}
    (hb : ∀ s t : Parts, NonnegativeParts s → NonnegativeParts t → s.sum = 1 → t.sum = 1 →
      f (orderedParts s) - g (orderedParts t) ≤ C)
    (x y : RankSpace) (hx : massPartition x) (hy : massPartition y) : f x - g y ≤ C := by
  apply le_of_tendsto ((f.continuous.continuousAt.tendsto.comp (folded_limit hx)).sub
    (g.continuous.continuousAt.tendsto.comp (folded_limit hy)))
  refine Eventually.of_forall fun n => ?_
  obtain ⟨s,hs,h1,he⟩ := folded_data hx n
  obtain ⟨t,ht,h2,hf⟩ := folded_data hy n
  simp only [Function.comp_apply,← he,← hf]
  exact hb s t hs ht h1 h2


end
end FerayNonpower
