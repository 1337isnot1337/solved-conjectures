import GPCutThree

/-!
# Two traceable parts and a cut vertex

No condition on the crossing edges is needed. Of the two parts, the
one avoiding z lies wholly on one side of the separation at z. The
other Hamilton order restricts to a contiguous segment on the opposite
side together with z.
-/

namespace GPInterval.Rank.Joint
open Finset

variable {V : Type*} {U : Arcs V} {M N H : Finset V} {r : V → ℕ}
  {x y z : V} {C : Set V}

/-- A segment of a Hamilton path is itself traceable.
This is the rank restriction of GPBridges on a finite subset. -/
private theorem segment (ord : PathOrder U M r) (sub : H ⊆ M) (ne : H.Nonempty)
    (conv : ∀ a ∈ H, ∀ b ∈ M, ∀ c ∈ H, r a ≤ r b → r b ≤ r c → b ∈ H) : HasPath U H := by
  obtain ⟨a,ha,low⟩ := exists_min_image H r ne
  obtain ⟨c,hc,high⟩ := exists_max_image H r ne
  let s (x : V) := r x - r a
  have lt (x : V) (hx : x ∈ H) : s x < r c + 1 - r a := by
    have := low x hx
    have := high x hx
    unfold s
    omega
  have onto (i : ℕ) (hi : i < r c + 1 - r a) : ∃ u ∈ H, s u = i := by
    have := ord.lt _ (sub hc)
    obtain ⟨b,hb,eq⟩ := ord.onto (i + r a) (by omega)
    exact ⟨b,conv _ ha _ hb _ hc (by omega) (by omega),by unfold s; omega⟩
  have inj (u : V) (hu : u ∈ H) (v : V) (hv : v ∈ H) (eq : s u = s v) : u = v := by
    have := low _ hu
    have := low _ hv
    unfold s at eq
    exact ord.inj _ (sub hu) _ (sub hv) (by omega)
  have size : H.card = r c + 1 - r a :=
    (card_bij (s := H) (t := range (r c + 1 - r a)) (fun u _ => s u)
      (fun _ hu => mem_range.mpr (lt _ hu)) inj
      (fun _ hi => let ⟨u,hu,e⟩ := onto _ (mem_range.mp hi); ⟨u,hu,e⟩)).trans (card_range _)
  refine ⟨s,⟨size.symm ▸ lt,size.symm ▸ onto,inj,?_⟩⟩
  intro u hu v hv eq
  have := low _ hu
  have := low _ hv
  unfold s at eq
  exact ord.next _ (sub hu) _ (sub hv) (by omega)

/-- Membership in C is constant along any interval missing z. -/
private theorem side (ord : PathOrder U M r)
    (sep : ∀ x y, x ≠ z → y ≠ z → U x y → (x ∈ C ↔ y ∈ C))
    (hx : x ∈ M) (hy : y ∈ M) (le : r x ≤ r y)
    (away : ∀ u ∈ M, r x ≤ r u → r u ≤ r y → u ≠ z) : x ∈ C ↔ y ∈ C := by
  induction h : r y - r x generalizing y with
  | zero => rw [ord.inj _ hx _ hy (by omega)]
  | succ n ih =>
    have := ord.lt _ hy
    obtain ⟨u,hu,ru⟩ := ord.onto (r x + n) (by omega)
    have e := ord.next _ hu _ hy (by omega)
    have near := ih hu (by omega) (fun _ hv a b => away _ hv a (by omega)) (by omega)
    exact near.trans (sep _ _ (away _ hu (by omega) (by omega)) (away _ hy le le_rfl) e)

variable [Fintype V] [DecidableEq V]

/-- Choose a side of the separation disjoint from N. -/
private theorem separate (path : HasPath U N) (out : z ∉ N)
    (cut : DisconnectedOn U (univ.erase z)) :
    ∃ C : Set V, (∃ x ∈ C, x ≠ z) ∧ (∃ y ∉ C, y ≠ z) ∧ (∀ u ∈ N, u ∉ C) ∧
      ∀ x y, x ≠ z → y ≠ z → U x y → (x ∈ C ↔ y ∈ C) := by
  obtain ⟨C,x,hx,y,hy,xc,yc,h⟩ := cut
  have nx := (mem_erase.mp hx).1
  have ny := (mem_erase.mp hy).1
  have sep (u v : V) (nu : u ≠ z) (nv : v ≠ z) (e : U u v) : u ∈ C ↔ v ∈ C :=
    h u (mem_erase.mpr ⟨nu,mem_univ _⟩) v (mem_erase.mpr ⟨nv,mem_univ _⟩) e
  by_cases none : ∀ u ∈ N, u ∉ C
  · exact ⟨C,⟨x,xc,nx⟩,⟨y,yc,ny⟩,none,sep⟩
  push Not at none
  obtain ⟨w,hw,wc⟩ := none
  obtain ⟨s,ord⟩ := path
  refine ⟨Cᶜ,⟨y,yc,ny⟩,⟨x,fun no => no xc,nx⟩,?_,
    fun _ _ a b e => not_congr (sep _ _ a b e)⟩
  intro u hu no
  apply no
  rcases le_total (s u) (s w) with le | le
  · exact (side ord sep hu hw le (fun _ hv _ _ => ne_of_mem_of_not_mem hv out)).mpr wc
  exact (side ord sep hw hu le (fun _ hv _ _ => ne_of_mem_of_not_mem hv out)).mp wc

private theorem part (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cover : M ∪ N = univ) (path : HasPath U M) (other : HasPath U N)
    (out : z ∉ N) (cut : DisconnectedOn U (univ.erase z)) :
    ∃ A B, Joint U A B z ∧ HasPath U A := by
  classical
  obtain ⟨C,⟨x,xc,nx⟩,⟨y,yc,ny⟩,away,sep⟩ := separate other out cut
  let A := univ.filter (fun u => u = z ∨ u ∈ C)
  let B := univ.filter (fun u => u = z ∨ u ∉ C)
  have ma (u : V) : u ∈ A ↔ u = z ∨ u ∈ C := by simp [A]
  have mb (u : V) : u ∈ B ↔ u = z ∨ u ∉ C := by simp [B]
  have za := (ma z).mpr (.inl rfl)
  have zb := (mb z).mpr (.inl rfl)
  have span (u : V) : u ∈ A ∨ u ∈ B := by
    rcases em (u ∈ C) with h | h
    · exact .inl ((ma u).mpr (.inr h))
    exact .inr ((mb u).mpr (.inr h))
  have sub : A ⊆ M := by
    intro u hu
    have := mem_union.mp (show u ∈ M ∪ N from cover.symm ▸ mem_univ u)
    apply this.resolve_right
    intro hn
    exact away _ hn (((ma u).mp hu).resolve_left (ne_of_mem_of_not_mem hn out))
  obtain ⟨r,ord⟩ := path
  refine ⟨A,B,⟨sym,loopless,za,zb,?_,span,?_,⟨x,(ma x).mpr (.inr xc),nx⟩,
    ⟨y,(mb y).mpr (.inr yc),ny⟩⟩,segment ord sub ⟨z,za⟩ ?_⟩
  · intro u ha hb
    by_contra ne
    exact ((mb _).mp hb).resolve_left ne (((ma _).mp ha).resolve_left ne)
  · intro u v edge
    by_cases eu : u = z
    · subst u
      exact (span v).imp (fun h => ⟨za,h⟩) (fun h => ⟨zb,h⟩)
    by_cases ev : v = z
    · subst v
      exact (span u).imp (fun h => ⟨h,za⟩) (fun h => ⟨h,zb⟩)
    have agree := sep u v eu ev edge
    rcases em (u ∈ C) with h | h
    · exact .inl ⟨(ma _).mpr (.inr h),(ma _).mpr (.inr (agree.mp h))⟩
    exact .inr ⟨(mb _).mpr (.inr h),(mb _).mpr (.inr (mt agree.mpr h))⟩
  intro a ha b hb c hc ab bc
  apply (ma b).mpr
  by_cases eq : b = z
  · exact .inl eq
  right
  have diff : r b ≠ r z := fun h => eq (ord.inj _ hb _ (sub za) h)
  rcases lt_or_gt_of_ne diff with lt | lt
  · have ac := ((ma _).mp ha).resolve_left (ne_of_apply_ne r (ab.trans_lt lt).ne)
    exact (side ord sep (sub ha) hb ab (fun _ _ _ h => ne_of_apply_ne r (h.trans_lt lt).ne)).mp ac
  have cc := ((ma _).mp hc).resolve_left (ne_of_apply_ne r (lt.trans_le bc).ne.symm)
  exact (side ord sep hb (sub hc) bc
    (fun _ _ h _ => ne_of_apply_ne r (lt.trans_le h).ne.symm)).mpr cc

theorem of_partition (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cover : M ∪ N = univ) (dis : Disjoint M N) (path : HasPath U M) (other : HasPath U N)
    (cut : DisconnectedOn U (univ.erase z)) : ∃ A B, Joint U A B z ∧ HasPath U A := by
  by_cases h : z ∈ N
  · exact part sym loopless ((union_comm _ _).trans cover) other path (disjoint_right.mp dis h) cut
  exact part sym loopless cover path other h cut

end GPInterval.Rank.Joint

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {A B : Finset V} {z : V}

/-- In a connected graph with a cut vertex and a partition into two
traceable parts, score two implies score three. -/
theorem cut_parts_three (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (conn : ¬ DisconnectedOn U univ) (cut : DisconnectedOn U (univ.erase z))
    (cover : A ∪ B = univ) (dis : Disjoint A B) (path : HasPath U A) (other : HasPath U B)
    (o : Orients U D) (small : score D ≤ 2) : ∃ E, Orients U E ∧ score E = 3 := by
  obtain ⟨_,_,j,p⟩ := Joint.of_partition sym loopless cover dis path other cut
  exact cut_vertex_three j conn p o small

end GPInterval.Rank
