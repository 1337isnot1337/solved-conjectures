import Conjectures.NonpowerWordMixedHits

/-! Inside the unmatched lists, pair each merger with an idle step on
the other side. Combining this with the two cut intervals leaves the
same saving for every pair of first hits. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m x y : Parts} {k : ℕ} {t δ a b : ℝ} {F G : RankTest}

theorem Matched.join_left (hm : Matched m x y) (ha : a ∈ x) (hb : b ∈ x.erase a) :
    Matched m (partsJoin x a b) y := by
  refine ⟨hm.common,hm.left.join ha hb,hm.right,?_,?_⟩
  · rw [partsJoin_sum ha hb,hm.total]
  rw [partsJoin_sum ha hb,hm.equal]

theorem Controls.join_left (h : Controls k t F G) (hm : Matched m x y)
    (ha : a ∈ x) (hb : b ∈ x.erase a) :
    joinTest F (m+x) a b - shortfall k b ≤
      G (orderedParts (m+y)) + baseCount k x y - 1 + shortfall k a := by
  rw [joinTest,partsJoin_internal _ _ ha hb,baseCount]
  have he := h.base (hm.join_left ha hb)
  rw [baseCount] at he
  linarith only [he,truncatedCount_join k ha hb]

theorem Controls.join_bound (h : Controls k t F G) (hm : Matched m x y) (ha : a ∈ x) :
    hit (x.erase a) (joinTest F (m+x) a) ≤
      (x.sum-a) * (G (orderedParts (m+y)) + baseCount k x y - 1) +
      x.sum * shortfall k a + countError k x := by
  have hl := hit_mono (hm.left.erase a)
    (f := fun b => joinTest F (m+x) a b - shortfall k b)
    (g := fun _ => G (orderedParts (m+y)) + baseCount k x y - 1 + shortfall k a)
    (fun _ hb => h.join_left hm ha hb)
  rw [hit_sub,hit_const,erase_total ha] at hl
  have he : a * shortfall k a + hit (x.erase a) (shortfall k) = countError k x := by
    rw [← hit_cons,Multiset.cons_erase ha,countError]
  linarith only [hl,he,mul_nonneg (hm.left a ha) (shortfall_nonneg k a)]

theorem hit_neg (x : Parts) (f : ℝ → ℝ) :
    hit x (fun a => -f a) = -hit x f := by
  simpa only [neg_one_mul] using (hit_scale x (-1) f)

theorem Controls.join_other (h : Controls k t F G) (hm : Matched m x y) (hb : b ∈ y) :
    -hit (y.erase b) (joinTest G (m+y) b) ≤
      (y.sum-b) * (-F (orderedParts (m+x)) + baseCount k x y - 1) +
      y.sum * shortfall k b + countError k y := by
  have hu := h.symm.join_bound hm.symm hb
  have he : joinTest (-G) (m+y) b = (fun a => -joinTest G (m+y) b a) := rfl
  rwa [he,hit_neg,BoundedContinuousFunction.neg_apply,baseCount_comm k y x] at hu

theorem Controls.inside_row (h : Controls k t F G) (hm : Matched m x y)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 4*t ≤ δ) (ha : a ∈ x) (hb : b ∈ y) :
    (insideRow F m x a - x.sum * shortfall k a) -
      (insideRow G m y b + y.sum * shortfall k b) ≤
    x.sum * (2 * baseCount k x y - (F (orderedParts (m+x)) - G (orderedParts (m+y)))) +
      (countError k x + countError k y) - rowSaving δ t m x y := by
  have hj := h.join_bound hm ha
  have hj' := h.join_other hm hb
  have hc := h.cut_gain hm ht ht' hd ha hb
  rw [← hm.equal] at hj' hc ⊢
  unfold insideRow
  linarith only [hj,hj',hc]


end
end FerayNonpower
