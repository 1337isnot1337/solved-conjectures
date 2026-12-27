import GPAnticomplete

/-!
# A short end of a Hamilton path

Use the first vertex a and a terminal segment as the set H receiving the
cut arcs. Direct the complementary path towards its final vertex b, the
second vertex of the original order. If b has no neighbours besides its
two path neighbours, its only outgoing arc goes to a. Since a is isolated
in H, it is a sink. Thus b can join any general position set in H.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}

private theorem isolated_bonus (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {H : Finset V} {a b z : V} (path : PathOrder U (univ \ H) r)
    (ha : a ∈ H) (hb : b ∉ H) (hz : z ∉ H) (last : r z + 1 = r b)
    (alone : ∀ x ∈ H, ¬ U a x) (pair : ∀ x, U b x → x = a ∨ x = z)
    (triple : ContainsP3 U H) :
    ∃ E, Orients U E ∧ score E = cap U H + 1 := by
  obtain ⟨D, R, st, rank, sub, size, gen⟩ := initial U sym loopless H path
  have zb := rank.next z (mem_sdiff.mpr ⟨mem_univ _, hz⟩) b
    (mem_sdiff.mpr ⟨mem_univ _, hb⟩) last
  have sink (u : V) (e : D a u) : False := alone u (st.closed ha e) ((st.o _ _).1 e)
  have direct (x : V) (hx : x ∈ R) (n : ℕ) (p : Walk D n b x) : D b x := by
    cases n with
    | zero => exact (hb ((show b = x from p).symm ▸ sub hx)).elim
    | succ n =>
      obtain ⟨u, bu, tail⟩ := p
      rcases pair u ((st.o _ _).1 bu) with h | h
      · subst u
        cases n with
        | zero => exact (show a = x from tail) ▸ bu
        | succ n => obtain ⟨v, av, _⟩ := tail; exact (sink v av).elim
      exact ((st.o _ _).2.1 bu (h.symm ▸ zb)).elim
  have out (u : V) (hu : u ∈ ({b} : Finset V)) : u ∉ H := (mem_singleton.mp hu).symm ▸ hb
  have enlarged := bridge_enlarge st sub gen out (by simp)
    (fun u hu => (mem_singleton.mp hu).symm ▸ direct)
  have high := score_bound D _ enlarged
  have dis : Disjoint {b} R := disjoint_left.mpr fun u hu h => out u hu (sub h)
  rw [card_union_of_disjoint dis, card_singleton, size] at high
  obtain ⟨_, ha', _, hb', _, hc', ab, bc, ac, gap⟩ := triple
  exact cut_score U sym loopless H ha' hb' hc' ab bc ac gap st (by omega)

/-- A degree-two second vertex and an endpoint anticomplete to a terminal
segment give scores from five up to two above that segment's capacity. -/
theorem second_vertex_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    {a b z : V} (ra : r a = 0) (rb : r b = 1) (rz : r z = 2)
    (pair : ∀ x, U b x → x = a ∨ x = z) (j : ℕ) (span : j + 3 ≤ Fintype.card V)
    (sep : ∀ x ∈ front (reverseRank r) j, ¬ U a x)
    (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) (lo : 5 ≤ t) (hi : t ≤ cap U (front (reverseRank r) j) + 2) :
    ∃ E, Orients U E ∧ score E = t := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have rev := reverse_order sym ord
  obtain ⟨l, lj, eq⟩ := prefix_cut rev o j (t - 2) (by omega) (by omega)
  let T := front (reverseRank r) l
  let H := ({a} : Finset V) ∪ T
  have sz : T.card = l := card_front rev l (by omega)
  change cap U T = _ at eq
  have enough : 3 ≤ l := by
    obtain ⟨_, _, sub, _, _, size⟩ := cap_attained U D o T
    have := card_le_card sub
    omega
  have anti (x : V) (hx : x ∈ T) : ¬ U a x :=
    sep x (mem_front.mpr ((mem_front.mp hx).trans_le lj))
  have out (x : V) (small : r x ≤ 2) : x ∉ T := by
    simp only [T, mem_front, reverseRank]
    omega
  have dis : Disjoint {a} T := disjoint_singleton_left.mpr (out a (by omega))
  have capH : cap U H + 1 = t := by
    have one : cap U ({a} : Finset V) = 1 :=
      (clique_cap sym loopless (by simp)).trans (card_singleton _)
    have add := anticomplete_cap sym o dis
      (fun x hx => (mem_singleton.mp hx).symm ▸ anti)
    unfold H
    omega
  have order : PathOrder U (univ \ H) (fun x => reverseRank r x - l) := by
    apply middle_order rev _ l (Fintype.card V - 1) (by omega) (by omega)
    intro x
    have id : x = a ↔ r x = 0 := ⟨fun h => h.symm ▸ ra,
      fun h => ord.inj x (mem_univ _) a (mem_univ _) (h.trans ra.symm)⟩
    simp only [H, T, mem_sdiff, mem_univ, true_and, mem_union, mem_singleton, mem_front,
      id, reverseRank]
    omega
  have alone (x : V) (hx : x ∈ H) : ¬ U a x := by
    rcases mem_union.mp hx with h | h
    · rw [mem_singleton.mp h]
      exact loopless _
    exact anti _ h
  have sub : front (reverseRank r) 3 ⊆ H :=
    fun _ h => mem_union_right _ (mem_front.mpr ((mem_front.mp h).trans_le enough))
  obtain ⟨u, hu, v, hv, w, hw, rest⟩ := right
  rw [← capH]
  exact isolated_bonus sym loopless order (mem_union_left _ (mem_singleton_self a))
    (b := b) (z := z)
    (by simp [H, out b (by omega), show b ≠ a by rintro rfl; omega])
    (by simp [H, out z (by omega), show z ≠ a by rintro rfl; omega])
    (by simp only [reverseRank]; omega) alone pair
    ⟨u, sub hu, v, sub hv, w, sub hw, rest⟩

end GPInterval.Rank
