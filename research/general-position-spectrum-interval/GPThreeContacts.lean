import GPThreeConnector
import GPThreeCommon
import GPThreeForce
import GPThreePaths

/-!
# Separator contacts on a path

Each vertex of a connected noncomplete graph lies on an induced
three-vertex path. The closed neighbourhood of a nonuniversal vertex
gives such a path starting at that vertex.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U : Arcs V} {I J K S : Finset V} {a b c x y : V}

theorem path_triple_at (sym : ∀ x y, U x y ↔ U y x) (path : HasPath U I)
    (p3 : ContainsP3 U I) (ha : a ∈ I) :
    ∃ x y z, ThreeTriple U I x y z ∧ (a = x ∨ a = y) := by
  classical
  let C := I.filter (fun v => a = v ∨ U a v)
  have ac : a ∈ C := mem_filter.mpr ⟨ha, .inl rfl⟩
  by_cases all : C = I
  · obtain ⟨x, hx, _, _, z, hz, _, _, ne, no⟩ := p3
    have near (v) (hv : v ∈ I) : a = v ∨ U a v :=
      (mem_filter.mp (show v ∈ C by rwa [all])).2
    have ax : U a x := (near x hx).resolve_left (by
      rintro rfl
      exact ne ((near z hz).resolve_right no))
    have az : U a z := (near z hz).resolve_left (by
      rintro rfl
      exact no ((sym _ _).mp ax))
    exact ⟨x, a, z, ⟨hx, ha, hz, (sym _ _).mp ax, az, ne, no⟩, .inr rfl⟩
  obtain ⟨x, hx, y, hy, outside, xy⟩ :=
    path_connected sym path C (filter_subset _ _) ⟨a, ac⟩ all
  have far : ¬ (a = y ∨ U a y) := fun h => outside (mem_filter.mpr ⟨hy, h⟩)
  have ax := (mem_filter.mp hx).2.resolve_left (fun eq => far (.inr (eq.symm ▸ xy)))
  exact ⟨a, x, y, ⟨ha, (mem_filter.mp hx).1, hy, ax, xy,
    fun h => far (.inl h), fun h => far (.inr h)⟩, .inl rfl⟩

/-- Distinct separator contacts of a triple must be at the two ends,
and its centre has none. -/
private theorem triple_contacts (sym : ∀ a b, U a b ↔ U b a) (h : ThreeTriple U I a b c)
    (unique : ∀ s ∈ I, ∀ t ∈ I, s = t ∨ U s t → ∀ u ∈ S, ∀ v ∈ S, U s u → U t v → u = v)
    (hs : x ∈ S) (ht : y ∈ S) (xy : x ≠ y)
    (hit : U a x ∨ U b x ∨ U c x) (see : U a y ∨ U b y ∨ U c y) :
    ThreeEnds U S a b c := by
  obtain ⟨ha, hb, hc, ab, bc, _, _⟩ := h
  have name (w) (hw : w ∈ S) (bw : U b w) (u) (hu : u ∈ S)
      (edge : U a u ∨ U b u ∨ U c u) : w = u := by
    rcases edge with e | e | e
    · exact unique b hb a ha (.inr ((sym _ _).mp ab)) w hw u hu bw e
    · exact unique b hb b hb (.inl rfl) w hw u hu bw e
    exact unique b hb c hc (.inr bc) w hw u hu bw e
  have mid : ∀ w ∈ S, ¬ U b w :=
    fun w hw bw => xy ((name w hw bw x hs hit).symm.trans (name w hw bw y ht see))
  have make (u) (hu : u ∈ S) (v) (hv : v ∈ S) (ne : u ≠ v) (au : U a u) (cv : U c v) :
      ThreeEnds U S a b c :=
    ⟨u, hu, v, hv, ne, au, cv,
      fun w hw aw => unique a ha a ha (.inl rfl) w hw u hu aw au, mid,
      fun w hw cw => unique c hc c hc (.inl rfl) w hw v hv cw cv⟩
  rcases hit with ax | bx | cx
  · have cy := (see.resolve_left fun ay => xy (unique _ ha _ ha (.inl rfl) _ hs _ ht ax ay))
      |>.resolve_left (mid y ht)
    exact make x hs y ht xy ax cy
  · exact (mid x hs bx).elim
  have ay := see.resolve_right (fun edges => xy (unique c hc c hc (.inl rfl) x hs y ht cx
    (edges.resolve_left (mid y ht))))
  exact make y ht x hs xy.symm ay cx

variable [Fintype V] [DecidableEq V] {r : V → ℕ} {M N C : Finset V} {p q z : V} {t : ℕ}

theorem ThreeCut.first_disjoint (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) : Disjoint I K := by
  apply disjoint_left.mpr
  intro v hv hw
  have := (sc.fst _).mp hv
  have := sc.pq
  rcases k with rfl | rfl
  · have := (sc.mid _).mp hw
    omega
  have := (sc.nxt _).mp hw
  omega

theorem ThreeCut.in_middle (sc : ThreeCut U r I M N J p q z C) {v : V}
    (vc : v ∈ C) (vs : v ∉ ({p,q,z} : Finset V)) (vi : v ∉ I) : v ∈ M ∪ N := by
  have vj : v ∉ J := fun h => disjoint_left.mp sc.cj h vc
  have eq (w : V) : v = w ↔ r v = r w :=
    ⟨congrArg r, sc.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  simp only [mem_insert, mem_singleton, eq] at vs
  rw [sc.fst] at vi
  rw [sc.lst] at vj
  rw [mem_union, sc.mid, sc.nxt]
  omega

theorem ThreeCut.restricted_side (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (v : V) (hv : v ∈ I ∪ K) : v ∉ ({p,q,z} : Finset V) := by
  rcases mem_union.mp hv with h | h
  · exact sc.ix v h
  rcases k with rfl | rfl
  · exact sc.mx v h
  exact sc.nx v h

/-- Distinct contacts at distance at most one give a short connector. -/
theorem three_nearby (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C)
    (ha : a ∈ I ∪ K) (hb : b ∈ I ∪ K) (ab : a = b ∨ U a b)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) (ax : U a x) (by' : U b y)
    {T : Finset V} (sub : T ⊆ I ∪ K) (at' : a ∉ T) (bt : b ∉ T) (keep : ContainsP3 U T) :
    x = y := by
  by_contra xy
  have xa := (m.sym _ _).mp ax
  have ex {u v : V} (hu : u ∈ I ∪ K) (hv : v ∈ ({p,q,z} : Finset V)) :
      u ≠ v := fun eq => sc.restricted_side k u hu (eq.symm ▸ hv)
  have left (P : Finset V) (out : ∀ v ∈ T, v ∉ P) : ContainsP3 U ((I ∪ K) \ P) := by
    obtain ⟨d, hd, e, he, f, hf, rest⟩ := keep
    exact ⟨d, mem_sdiff.mpr ⟨sub hd, out d hd⟩, e, mem_sdiff.mpr ⟨sub he, out e he⟩,
      f, mem_sdiff.mpr ⟨sub hf, out f hf⟩, rest⟩
  by_cases xb : U x b
  · have size : ({x,b,y} : Finset V).card = 3 := by
      simp [(ex hb hx).symm, xy, ex hb hy]
    have path := threePath_three m.sym size xb by'
    refine short_bound m (three_loss m sc k hx hy xy path
      (by simp [insert_subset_iff, hb]) (left _ ?_) kc) (.inl size.le)
    intro v hv
    simp [ex (sub hv) hx, ex (sub hv) hy, show v ≠ b from fun eq => bt (eq ▸ hv)]
  have ne : a ≠ b := fun eq => xb (eq ▸ xa)
  have size : ({x,a,b,y} : Finset V).card = 4 := by
    simp [(ex ha hx).symm, (ex hb hx).symm, xy, ex ha hy, ex hb hy, ne]
  have edge := ab.resolve_left ne
  have path := threePath_four m.sym size xa edge by'
  refine short_bound m (three_loss m sc k hx hy xy path
    (by simp [insert_subset_iff, ha, hb]) (left _ ?_) kc)
    (.inr ⟨size.le, x, by simp, a, by simp, b, by simp, xa, edge, (ex hb hx).symm, xb⟩)
  intro v hv
  simp [ex (sub hv) hx, ex (sub hv) hy, show v ≠ a from fun eq => at' (eq ▸ hv),
    show v ≠ b from fun eq => bt (eq ▸ hv)]

private theorem three_unique (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K) :
    ∀ s ∈ I, ∀ w ∈ I, s = w ∨ U s w →
      ∀ u ∈ ({p,q,z} : Finset V), ∀ v ∈ ({p,q,z} : Finset V), U s u → U w v → u = v := by
  intro s hs w hw sw u hu v hv su wv
  have apart := disjoint_left.mp (sc.first_disjoint k)
  exact three_nearby m sc k kc (mem_union_left _ hs) (mem_union_left _ hw)
    sw hu hv su wv subset_union_right (apart hs) (apart hw) tk

theorem three_spare (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K) (ha : a ∈ I)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V))
    (ax : U a x) (ay : U a y) : x = y :=
  three_unique m sc k kc tk a ha a ha (.inl rfl) x hx y hy ax ay

/-- Both common neighbours belong to the separating set. The short
connector obstruction places their contacts at opposite endpoints. -/
theorem three_ends (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K) (tr : ThreeTriple U I a b c) :
    ThreeEnds U {p,q,z} a b c := by
  obtain ⟨ha, hb, hc, ab, bc, ac, no⟩ := tr
  obtain ⟨d, hd, e, he, f, hf, de, ef, df, gap⟩ := sc.right
  have sep := sc.separation
  rw [sc.front_eq, sc.back_eq] at sep
  have cut (w) (l : U w a ∨ U w b ∨ U w c) (h : U w d ∨ U w e ∨ U w f) :
      w ∈ ({p,q,z} : Finset V) := by
    by_contra ws
    have hit (v) (hv : v ∈ I) (edge : U w v) : w ∈ C :=
      (sc.split _ ws _ (sc.ix _ hv) edge).mpr (sc.ci hv)
    have miss (v) (hv : v ∈ J) (edge : U w v) : w ∉ C :=
      fun wc => disjoint_left.mp sc.cj hv ((sc.split _ ws _ (sc.jx _ hv) edge).mp wc)
    have wc := l.elim (hit _ ha) (fun h' => h'.elim (hit _ hb) (hit _ hc))
    exact (h.elim (miss _ hd) (fun h' => h'.elim (miss _ he) (miss _ hf))) wc
  have rev (w) (h : U w a ∨ U w b ∨ U w c) : U a w ∨ U b w ∨ U c w :=
    h.imp (m.sym _ _).mp (fun k => k.imp (m.sym _ _).mp (m.sym _ _).mp)
  rw [sc.front_eq] at ha hb hc
  rw [sc.back_eq] at hd he hf
  obtain ⟨x, y, ne, l, h, l', h'⟩ := common_neighbours m sc.ord sc.span sep
    ha hb hc ab bc ac no hd he hf de ef df gap
  rw [← sc.front_eq] at ha hb hc
  exact triple_contacts m.sym ⟨ha,hb,hc,ab,bc,ac,no⟩ (three_unique m sc k kc tk)
    (cut x l h) (cut y l' h') ne (rev x l) (rev y l')

/-- The two shortcuts forced on a four-edge connector both land in
middle segments on the same side as the first end. -/
theorem three_shortcuts (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) (kc : K ⊆ C) (tk : ContainsP3 U K) (tr : ThreeTriple U I a b c)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V))
    (xy : x ≠ y) (ax : U a x) (cy : U c y) :
    (∃ u ∈ M ∪ N, u ∈ C ∧ U x u ∧ U u c) ∧ (∃ v ∈ M ∪ N, v ∈ C ∧ U a v ∧ U v y) := by
  obtain ⟨_, _, _, _, _, _, _, first, mid, last⟩ := three_ends m sc k kc tk tr
  obtain ⟨ha, hb, hc, ab, bc, ac, no⟩ := tr
  have dis := disjoint_left.mp (sc.first_disjoint k)
  have ex {v w} (hv : v ∈ I) (hw : w ∈ ({p,q,z} : Finset V)) :
      v ≠ w := fun eq => sc.ix v hv (eq.symm ▸ hw)
  have size : ({x,a,b,c,y} : Finset V).card = 5 := by
    have nab : a ≠ b := fun eq => m.loopless b (eq ▸ ab)
    have nbc : b ≠ c := fun eq => m.loopless c (eq ▸ bc)
    simp [(ex ha hx).symm, (ex hb hx).symm, (ex hc hx).symm, ex ha hy, ex hb hy, ex hc hy,
      xy, nab, ac, nbc]
  have xa := (m.sym _ _).mp ax
  have path := threePath_five m.sym size xa ab bc cy
  have rest : ContainsP3 U ((I ∪ K) \ {x,a,b,c,y}) := by
    have incl : K ⊆ (I ∪ K) \ {x,a,b,c,y} := by
      intro v hv
      have vs := sc.restricted_side k v (mem_union_right I hv)
      have off (w : V) (hw : w ∈ I) : v ≠ w := fun eq => dis hw (eq ▸ hv)
      refine mem_sdiff.mpr ⟨mem_union_right _ hv, ?_⟩
      simp [off _ ha, off _ hb, off _ hc, show v ≠ x from fun e => vs (e.symm ▸ hx),
        show v ≠ y from fun e => vs (e.symm ▸ hy)]
    obtain ⟨d, hd, e, he, f, hf, edges⟩ := tk
    exact ⟨d, incl hd, e, incl he, f, incl hf, edges⟩
  have loss := three_loss m sc k hx hy xy path (by simp [insert_subset_iff, ha, hb, hc]) rest kc
  have xb : ¬ U x b := fun h => mid x hx ((m.sym _ _).mp h)
  have xc : ¬ U x c := fun h => xy ((last x hx ((m.sym _ _).mp h)).trans (last y hy cy).symm)
  have ay : ¬ U a y := fun h => xy ((first x hx ax).trans (first y hy h).symm)
  obtain ⟨⟨u, xu, uc⟩, ⟨v, av, vy⟩⟩ :=
    four_force m loss size xa ab bc cy xb xc (three_independent m sc hx hy) no ay (mid y hy)
  have us : u ∉ ({p,q,z} : Finset V) := fun hu => three_independent m sc hx hu xu
  have vs : v ∉ ({p,q,z} : Finset V) := fun hv => three_independent m sc hv hy vy
  have uC := (sc.split u us c (sc.ix c hc) uc).mpr (sc.ci hc)
  have vC := (sc.split a (sc.ix a ha) v vs av).mp (sc.ci ha)
  have uniq := three_unique m sc k kc tk
  have ui : u ∉ I := fun hu => xy (uniq u hu c hc (.inr uc) x hx y hy ((m.sym _ _).mp xu) cy)
  have vi : v ∉ I := fun hv => xy (uniq a ha v hv (.inr av) x hx y hy ax vy)
  exact ⟨⟨u, sc.in_middle uC us ui, uC, xu, uc⟩, ⟨v, sc.in_middle vC vs vi, vC, av, vy⟩⟩

end GPInterval.Rank.Pair
