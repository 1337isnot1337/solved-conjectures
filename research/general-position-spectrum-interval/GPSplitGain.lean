import GPSplitDefs
import GPTouchUpper

/-!
# Enlarging the end clique when the opposite side contains an induced path

Suppose the capacity of the complement of a path is below a missing score.
If the complement already contains an induced three-vertex path, adjoining
the first path vertex cannot create a second such path through that vertex.
Apply this to the vertex immediately after the known initial clique.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {A B P J H : Finset V}
    {a b e x y z : V} {r : V → ℕ}

/-- Test only the three vertices of a potential induced path. -/
private theorem gain_adj
    (no : ∀ K ⊆ H, e ∈ K → ¬ DisconnectedOn U K → ¬ ContainsP3 U K)
    (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) (mem : e ∈ ({x,y,z} : Finset V))
    (xy : U x y) (yz : U y z) (ne : x ≠ z) : U x z := by
  have single : ¬ DisconnectedOn U {z} := by
    rintro ⟨C,u,hu,v,hv,uc,vc,_⟩
    exact vc (((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm) ▸ uc)
  have two := touch_connected single ⟨z,mem_singleton_self _,yz⟩
  have three := touch_connected two ⟨y,mem_insert_self _ _,xy⟩
  have sub : ({x,y,z} : Finset V) ⊆ H :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  exact by_contra fun gap => no _ sub mem three ⟨x,by simp,y,by simp,z,by simp,xy,yz,ne,gap⟩

variable [Fintype V]

/-- At the next cut either the capacity reaches the missing target in one
step or the new complement is still below the target. Both alternatives
exclude an induced path in any connected set containing the added vertex. -/
private theorem gain_no_path (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U P r) (cover : P = univ \ J) (he : e ∈ P) (first : r e = 0)
    (t : ℕ) (low : cap U J < t) (hi : t ≤ cap U univ) (miss : Bip.Missing U t)
    (rest : ContainsP3 U J) (K : Finset V) (sub : K ⊆ insert e J) (mem : e ∈ K)
    (conn : ¬ DisconnectedOn U K) : ¬ ContainsP3 U K := by
  intro seed
  have ej : e ∉ J := (mem_sdiff.mp (cover ▸ he)).2
  by_cases hit : t ≤ cap U (insert e J)
  · obtain ⟨D,o⟩ := simple_orientation U sym loopless
    have bound := cap_growth U D o J (insert e J) (subset_insert _ _)
    rw [card_sdiff_of_subset (subset_insert e J),card_insert_of_notMem ej] at bound
    have step : cap U J + 1 = cap U (insert e J) := by omega
    obtain ⟨F,f,eq⟩ := touch_step sym loopless ord cover he first step rest sub mem conn seed
    exact miss F f (eq.trans (by omega))
  have add : univ \ P.erase e = insert e J := by
    ext u
    simp [cover,or_iff_not_imp_left]
  have small : cap U (univ \ P.erase e) < t := by rw [add]; exact lt_of_not_ge hit
  have ne : (P.erase e).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sdiff_empty] at small
    exact hi.not_gt small
  have tail := drop_start ord he first
  obtain ⟨v,hv,zero⟩ := tail.onto 0 (card_pos.mpr ne)
  have ev := ord.next e he v (mem_of_mem_erase hv) (by
    have pos : r v ≠ 0 := fun h => ne_of_mem_erase hv
      (ord.inj v (mem_of_mem_erase hv) e he (by omega))
    omega)
  obtain ⟨F,f,eq⟩ := path_touch_upper sym loopless tail hv zero
    (show K ⊆ univ \ P.erase e by rwa [add]) conn seed
    ⟨e,mem,(sym _ _).mp ev⟩ t small hi
  exact miss F f eq

/-- A three-vertex induced path in B extends the prescribed initial clique
by one vertex, still avoiding all contacts. -/
theorem split_gain (cut : SplitCut U A B a b) (t : ℕ) (lo : cap U B + 2 ≤ t)
    (hi : t ≤ cap U univ) (miss : Bip.Missing U t) (p3 : ContainsP3 U B)
    (ends : ∀ r, PathOrder U A r → Clique U (before A r (t-cap U B-1)) ∧
      ∀ x ∈ before A r (t-cap U B-1), ¬ U b x) (r : V → ℕ) (ord : PathOrder U A r) :
    Clique U (before A r (t-cap U B)) ∧
      ∀ x ∈ before A r (t-cap U B), ¬ U b x := by
  let k := t - cap U B - 1
  let X := before A r k
  let P := A \ X
  let J := univ \ P
  obtain ⟨D,o⟩ := simple_orientation U cut.sym cut.loopless
  have left : univ \ B ⊆ A := by
    intro v hv
    have mem : v ∈ A ∪ B := cut.cover.symm ▸ mem_univ v
    exact (mem_union.mp mem).resolve_right (mem_sdiff.mp hv).2
  have len := cap_growth U D o B univ (subset_univ _)
  have := card_le_card left
  have bound : k < A.card := by unfold k; omega
  have pos : 0 < k := by unfold k; omega
  obtain ⟨count,tail,_⟩ := path_parts ord bound.le
  have xs : X ⊆ A := filter_subset _ _
  have nx : X.card = k := by
    have := card_sdiff_add_card_eq_card xs
    change (A \ X).card = A.card - k at count
    omega
  have bj : B ⊆ J := fun v hv =>
    mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_right.mp cut.dis hv (mem_sdiff.mp h).1⟩
  have xj : X ⊆ J := fun v hv => mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp h).2 hv⟩
  have sub : J \ B ⊆ X := by
    intro v hv
    have va := left (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2⟩)
    exact by_contra fun out => (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_sdiff.mpr ⟨va,out⟩)
  have low : cap U J < t := by
    have := cap_growth U D o B J bj
    have := card_le_card sub
    unfold k at nx
    omega
  obtain ⟨e,he,re⟩ := ord.onto k bound
  have ep : e ∈ P := mem_sdiff.mpr ⟨he,fun h => (mem_filter.mp h).2.ne re⟩
  have cover : P = univ \ J := by ext; simp [J]
  have rest : ContainsP3 U J := by
    obtain ⟨u,hu,v,hv,w,hw,edges⟩ := p3
    exact ⟨u,bj hu,v,bj hv,w,bj hw,edges⟩
  have no := gain_no_path cut.sym cut.loopless tail cover ep (by simp [re]) t low hi miss rest
  obtain ⟨v,hv,rv⟩ := ord.onto (k-1) (by omega)
  have vx : v ∈ X := mem_filter.mpr ⟨hv,by omega⟩
  have ev := (cut.sym v e).mp (ord.next v hv e he (by omega))
  obtain ⟨cl,avoid⟩ := ends r ord
  have subx : X ⊆ insert e J := xj.trans (subset_insert _ _)
  have adj (y : V) (hy : y ∈ X) : U e y := by
    by_cases same : v = y
    · exact same ▸ ev
    have ne : e ≠ y := fun eq => (mem_sdiff.mp ep).2 (eq.symm ▸ hy)
    exact gain_adj no (mem_insert_self _ _) (subx vx) (subx hy) (by simp)
      ev (cl v vx y hy same) ne
  have missE : ¬ U b e := by
    intro be
    have ne : b ≠ v := ne_of_mem_of_not_mem cut.hb (disjoint_left.mp cut.dis hv)
    exact avoid v vx (gain_adj no (mem_insert_of_mem (bj cut.hb)) (mem_insert_self _ _)
      (subx vx) (by simp) be ev ne)
  have grow : before A r (t-cap U B) = insert e X := by
    ext y
    simp only [before,X,mem_insert,mem_filter]
    have eq : k + 1 = t - cap U B := by unfold k; omega
    constructor
    · rintro ⟨hy,rk⟩
      by_cases lt : r y < k
      · exact .inr ⟨hy,lt⟩
      exact .inl (ord.inj y hy e he (by omega))
    rintro (rfl | ⟨hy,rk⟩)
    · exact ⟨he,by omega⟩
    exact ⟨hy,by omega⟩
  rw [grow]
  constructor
  · intro x hx y hy ne
    rcases mem_insert.mp hx with xe | xx
    · subst x
      exact adj y ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with ye | yx
    · rw [ye]
      exact (cut.sym _ _).mp (adj x xx)
    exact cl x xx y yx ne
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact missE
  exact avoid x hx

end GPInterval.Rank.Pair.Top
