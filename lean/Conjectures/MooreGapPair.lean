import Conjectures.MooreGapBound

/-! At even girth 2(m+1), adjacent vertices have disjoint sets
of endpoints of the parity of m. -/

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem equal {u v : V} {p q : G.Walk u v}
    (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) (hp : Reduced p) (hq : Reduced q)
    (small : p.length + q.length < 2*(m+1)) : p = q :=
  unique_paths (reduced_is_path hp ((Nat.cast_lt.mpr (by omega)).trans_le girth))
    (reduced_is_path hq ((Nat.cast_lt.mpr (by omega)).trans_le girth))
    ((Nat.cast_lt.mpr small).trans_le girth)

theorem disjoint_reach (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    {u v : V} (h : G.Adj u v) : Disjoint (reach G m u) (reach G m v) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  obtain ⟨p,hp⟩ := mem_reach.mp hw
  obtain ⟨q,hq⟩ := mem_reach.mp hw'
  obtain ⟨lp,rp,ep⟩ := mem_row.mp hp
  obtain ⟨lq,rq,eq⟩ := mem_row.mp hq
  by_cases ne : q.snd ≠ u
  · have e : p = q.cons h := equal girth rp ⟨ne,rq⟩
      (by rw [SimpleGraph.Walk.length_cons]; omega)
    rw [e, SimpleGraph.Walk.length_cons] at ep
    simp only [Nat.even_add_one] at ep
    tauto
  push Not at ne
  cases q with
  | nil => exact h.ne (by simpa using ne.symm)
  | @cons a b c e q =>
    rw [SimpleGraph.Walk.snd_cons] at ne
    subst b
    rw [SimpleGraph.Walk.length_cons] at lq eq
    have same : p = q := equal girth rp rq.2 (by omega)
    rw [same] at ep
    simp only [Nat.even_add_one] at eq
    tauto

theorem single (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) (u v : V) (j : ℕ) (le : j ≤ m) :
    (row G j u v).card ≤ 1 := by
  refine (card_le_card (row_sub j u v)).trans (girth_le_one ?_ u v)
  exact (Nat.cast_le.mpr (show 2*j+1 ≤ 2*(m+1) by omega)).trans girth

theorem reach_size (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) (u : V) :
    (reach G m u).card = volume G m u := by
  calc
    _ = ∑ v, (if (row G m u v).Nonempty then 1 else 0 : ℕ) := by simp [reach]
    _ = _ := by
      apply sum_congr rfl
      intro v _
      have h := single girth u v m le_rfl
      simp only [← card_pos]
      split <;> omega

theorem pair_le (girth : ↑(2*(m+1):ℕ) ≤ G.egirth)
    {u v : V} (h : G.Adj u v) : volume G m u + volume G m v ≤ Fintype.card V := by
  rw [← reach_size girth,← reach_size girth,
    ← card_union_of_disjoint (disjoint_reach girth h)]
  exact card_le_univ _

end
end MooreGap.EvenWalk
