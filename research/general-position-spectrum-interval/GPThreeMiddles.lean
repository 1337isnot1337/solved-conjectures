import GPThreeConnector
import GPThreePaths
import GPThreeForce

/-!
# Noncomplete middle stretches at a three-vertex cut

If a middle stretch were a clique, its first and last vertices would
give a connector of at most three edges between the separators on
either side. If the first vertex misses the far separator, the last
three vertices of this connector form an induced path.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {t : ℕ} {I M N J C K : Finset V} {p q z x y : V}

private theorem middle_triple (m : MissingDegree U t) (ord : PathOrder U univ r)
    (lt : r x < r y) (block : ∀ v, v ∈ K ↔ r x < r v ∧ r v < r y) (no : ¬ U x y)
    (loss : ∀ P, ThreePath U P x y → P ⊆ insert x (insert y K) → ThreeLoss U P t) :
    ContainsP3 U K := by
  have bound := ord.lt y (mem_univ _)
  have path : HasPath U K := ⟨_, middle_order ord _ (r x + 1) (r y) lt
    (by simpa using bound.le) block⟩
  refine (clique_or_path m.sym path).resolve_left ?_
  intro cl
  have ne : x ≠ y := fun e => lt.ne (congrArg r e)
  have gap : r x + 1 < r y := lt_of_le_of_ne lt fun e =>
    no (ord.next x (mem_univ _) y (mem_univ _) e)
  obtain ⟨a, ha, first⟩ := ord.onto (r x + 1) (by omega)
  obtain ⟨b, hb, last⟩ := ord.onto (r y - 1) (by omega)
  have ak := (block a).mpr (by omega)
  have bk := (block b).mpr (by omega)
  have xa := ord.next x (mem_univ _) a ha first.symm
  have by' := ord.next b hb y (mem_univ _) (by omega)
  have xne : x ≠ a := fun e => m.loopless _ (e ▸ xa)
  have ane : a ≠ y := fun e => no (e ▸ xa)
  have miss : ¬ U a y := by
    intro ay
    have size : ({x,a,y} : Finset V).card = 3 := by
      simp [ne, xne, ane]
    refine short_bound m (loss _ (threePath_three m.sym size xa ay) ?_) (.inl size.le)
    simp [insert_subset_iff, ak]
  have distinct : a ≠ b := fun e => miss (e ▸ by')
  have bne : b ≠ y := fun e => m.loopless _ (e ▸ by')
  have xnb : x ≠ b := fun e => no (e ▸ by')
  have edge := cl _ ak _ bk distinct
  have size : ({x,a,b,y} : Finset V).card = 4 := by
    simp [ne, xne, xnb, distinct, ane, bne]
  refine short_bound m (loss _ (threePath_four m.sym size xa edge by') ?_)
    (.inr ⟨size.le, a, by simp, b, by simp, y, by simp, edge, by', ane, miss⟩)
  simp [insert_subset_iff, ak, bk]

/-- Under the missing-score hypothesis both middle intervals are
noncomplete, so each contains an induced path of order three. -/
theorem three_middles (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C) :
    ContainsP3 U M ∧ ContainsP3 U N := by
  have hp : p ∈ ({p,q,z} : Finset V) := by simp
  have hq : q ∈ ({p,q,z} : Finset V) := by simp
  have hz : z ∈ ({p,q,z} : Finset V) := by simp
  refine ⟨middle_triple m sc.ord sc.pq sc.mid (three_independent m sc hp hq) ?_,
    middle_triple m sc.ord sc.qz sc.nxt (three_independent m sc hq hz) ?_⟩
  · exact fun _ => three_outer_loss m sc (.inl rfl) hp hq (fun e => sc.pq.ne (congrArg r e))
  exact fun _ => three_outer_loss m sc (.inr rfl) hq hz (fun e => sc.qz.ne (congrArg r e))

end GPInterval.Rank.Pair
