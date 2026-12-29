import GPTouchStep

/-!
# The upper interval from a path meeting a noncomplete component

Read a path from its contact with a connected noncomplete set K.
The complement grows by one vertex at each step. Adjoining each
vertex to K preserves connectivity and the original induced path.
Every strict increase in capacity therefore yields a score.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U : Arcs V} {B K H : Finset V} {r : V → ℕ} {e : V}

private theorem keep_triple (sub : K ⊆ H) (seed : ContainsP3 U K) : ContainsP3 U H := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := seed
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩

/-- A new vertex with a neighbour in a connected set preserves connectivity. -/
theorem touch_connected [DecidableEq V] (conn : ¬ DisconnectedOn U K)
    (edge : ∃ x ∈ K, U e x) : ¬ DisconnectedOn U (insert e K) := by
  obtain ⟨x,hx,ex⟩ := edge
  rintro ⟨C,a,ha,b,hb,ac,bc,same⟩
  have sub : K ⊆ insert e K := subset_insert _ _
  have step := same e (mem_insert_self _ _) x (sub hx) ex
  have left : ∃ y ∈ K, y ∈ C := by
    rcases mem_insert.mp ha with rfl | ak
    · exact ⟨x,hx,step.mp ac⟩
    exact ⟨a,ak,ac⟩
  have right : ∃ z ∈ K, z ∉ C := by
    rcases mem_insert.mp hb with rfl | bk
    · exact ⟨x,hx,mt step.mpr bc⟩
    exact ⟨b,bk,bc⟩
  obtain ⟨y,hy,yc⟩ := left
  obtain ⟨z,hz,zc⟩ := right
  exact conn ⟨C,y,hy,z,hz,yc,zc,fun u hu v hv => same u (sub hu) v (sub hv)⟩

variable [Fintype V] [DecidableEq V]

/-- A path with an endpoint adjacent to a connected noncomplete set K
in its complement realizes every score strictly above the capacity of
the complement, up to the capacity of the entire graph. The endpoint
has rank zero, and the path may have arbitrary chords. -/
theorem path_touch_upper {B K : Finset V} {r : V → ℕ} {e : V}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0) (sub : K ⊆ univ \ B)
    (conn : ¬ DisconnectedOn U K) (seed : ContainsP3 U K) (edge : ∃ x ∈ K, U e x)
    (t : ℕ) (lo : cap U (univ \ B) < t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  let J := univ \ B
  have cover : B = univ \ J := by ext; simp [J]
  have ej : e ∉ J := fun h => (mem_sdiff.mp h).2 he
  have add : univ \ B.erase e = insert e J := by
    ext z
    simp [J, or_iff_not_imp_left]
  have next := touch_connected conn edge
  have triple : ContainsP3 U (insert e K) := keep_triple (subset_insert _ _) seed
  have inc := insert_subset_insert e sub
  by_cases hit : t ≤ cap U (insert e J)
  · obtain ⟨D, o⟩ := simple_orientation U sym loopless
    have bound := cap_growth U D o J (insert e J) (subset_insert _ _)
    rw [card_sdiff_of_subset (subset_insert e J),card_insert_of_notMem ej] at bound
    change cap U J < t at lo
    have step : cap U J + 1 = cap U (insert e J) := by omega
    rw [show t = cap U (insert e J) by omega]
    exact touch_step sym loopless ord cover he first step (keep_triple sub seed)
      inc (mem_insert_self _ _) next triple
  have small : cap U (univ \ B.erase e) < t := by rw [add]; exact lt_of_not_ge hit
  have ne : (B.erase e).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sdiff_empty] at small
    exact hi.not_gt small
  have tail := Pair.Top.drop_start ord he first
  obtain ⟨y,hy,zero⟩ := tail.onto 0 (card_pos.mpr ne)
  have ey := ord.next e he y (mem_of_mem_erase hy) (by
    have pos : r y ≠ 0 := fun eq => ne_of_mem_erase hy
      (ord.inj y (mem_of_mem_erase hy) e he (eq.trans first.symm))
    omega)
  refine path_touch_upper sym loopless tail hy zero ?_ next triple
    ⟨e,mem_insert_self _ _,(sym _ _).mp ey⟩ t small hi
  rw [add]
  exact inc
termination_by B.card
decreasing_by exact card_erase_lt_of_mem he

end GPInterval.Rank
