import WildSevenCoreRows

/-!
# The five-vertex sides of a tight ten-set

The four rare colours at a vertex give four neighbours. Transitivity
of rare adjacency forces every edge out of this five-set, within the
ten-set, to be frequent. A colour occurring twice and meeting the side
therefore has all four endpoints there.
-/

namespace WildFour.Factorization.Seven
open Finset Eleven

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {O A : Finset V}

structure Half (F : Factorization V C) (O A : Finset V) : Prop where
  tight : Tight F O
  sub : A ⊆ O
  size : A.card = 5
  across : ∀ x ∈ A, ∀ y ∈ O \ A, F.colour x y ∈ colours F O 10

theorem Tight.half (d : Tight F O) : ∃ A, Half F O A := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < O.card by rw [d.size]; decide)
  let X := (rareAt F O p).image fun c => F.mate c p
  let A := insert p X
  have out : p ∉ X := by
    intro h
    obtain ⟨c, _, eq⟩ := mem_image.mp h
    exact F.ne c p eq
  have sub : A ⊆ O := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hp
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    exact mem_hit.mp (mem_sdiff.mp hc).1
  have rare {x : V} (hx : x ∈ A) (ne : x ≠ p) : F.colour p x ∉ colours F O 10 := by
    obtain ⟨c, hc, eq⟩ := mem_image.mp ((mem_insert.mp hx).resolve_left ne)
    rw [← eq, F.mate_colour]
    exact (mem_sdiff.mp hc).2
  have many : A.card = 5 := by
    unfold A X
    rw [card_insert_of_notMem out, card_image_of_injective _ (F.colour_mate_inj p), d.four hp]
  refine ⟨A, d, sub, many, ?_⟩
  intro x hx y hy
  obtain ⟨yo, ya⟩ := mem_sdiff.mp hy
  have py : p ≠ y := fun eq => ya (eq ▸ mem_insert_self p X)
  have xy : x ≠ y := fun eq => ya (eq ▸ hx)
  have edge : F.colour p y ∈ colours F O 10 := by
    by_contra no
    have eq := (F.edge (F.colour p y) _ _ py).mp rfl
    have h : F.colour p y ∈ rareAt F O p :=
      mem_sdiff.mpr ⟨mem_hit.mpr (eq.symm ▸ yo), no⟩
    exact ya (mem_insert_of_mem (mem_image.mpr ⟨_, h, eq⟩))
  by_cases xp : x = p
  · exact xp.symm ▸ edge
  exact by_contra fun h => d.chain hp (sub hx) yo (Ne.symm xp) xy py (rare hx xp) h edge

def localColours (F : Factorization V C) (O A : Finset V) := A.biUnion (rareAt F O)

namespace Half
variable (s : Half F O A)
include s

omit [DecidableEq C] in
theorem other_size : (O \ A).card = 5 := by
  rw [card_sdiff_of_subset s.sub, s.tight.size, s.size]

omit [DecidableEq C] in
theorem rare {c : C} (hc : c ∉ colours F O 10) : (F.ends O c).card = 4 :=
  (s.tight.range c).resolve_right (fun h => hc (mem_colours.mpr h))

theorem endpoints {c : C} (hc : c ∈ localColours F O A) :
    c ∉ colours F O 10 ∧ F.ends O c ⊆ A := by
  obtain ⟨x, hx, h⟩ := mem_biUnion.mp hc
  refine ⟨(mem_sdiff.mp h).2, ?_⟩
  intro y hy
  obtain ⟨yo, my⟩ := mem_filter.mp hy
  by_contra ya
  have xy : x ≠ y := fun e => ya (e ▸ hx)
  have n := s.tight.pair (s.sub hx) yo xy
  rw [ite_eq_left (s.across x hx y (mem_sdiff.mpr ⟨yo,ya⟩))] at n
  have pos : 0 < (rareAt F O x ∩ rareAt F O y).card :=
    card_pos.mpr ⟨c, mem_inter.mpr ⟨h, mem_sdiff.mpr ⟨mem_hit.mpr my, (mem_sdiff.mp h).2⟩⟩⟩
  omega

theorem mate_across {c : C} (hc : c ∈ colours F O 10) {y : V} (hy : y ∈ O \ A) :
    F.mate c y ∈ A := by
  have ne (x : V) (hx : x ∈ A) : y ≠ x := fun e => (mem_sdiff.mp hy).2 (e.symm ▸ hx)
  have eq : A.image (F.colour y) = colours F O 10 := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      rw [F.symm]
      exact s.across x hx y hy
    rw [card_image_of_injOn (fun x hx z hz => F.colour_inj (ne x hx) (ne z hz)),
      s.size, s.tight.frequent]
  obtain ⟨x, hx, h⟩ := mem_image.mp (show c ∈ A.image (F.colour y) by rw [eq]; exact hc)
  rw [(F.edge _ _ _ (ne x hx)).mp h]
  exact hx

theorem local_size : (localColours F O A).card = 5 := by
  let P := localColours F O A
  have col (c : C) (hc : c ∈ P) : (A.filter fun x => F.mate c x ∈ O).card = 4 := by
    have eq : A.filter (fun x => F.mate c x ∈ O) = F.ends O c :=
      Subset.antisymm (filter_subset_filter _ s.sub)
        (fun _ hx => mem_filter.mpr ⟨(s.endpoints hc).2 hx, (mem_filter.mp hx).2⟩)
    rw [eq, s.rare (s.endpoints hc).1]
  have row (x : V) (hx : x ∈ A) : (P.filter fun c => F.mate c x ∈ O).card = 4 := by
    have eq : P.filter (fun c => F.mate c x ∈ O) = rareAt F O x := by
      ext c
      constructor
      · intro h
        obtain ⟨hp, mx⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨mem_hit.mpr mx, (s.endpoints hp).1⟩
      intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, h⟩, mem_hit.mp (mem_sdiff.mp h).1⟩
    rw [eq, s.tight.four (s.sub hx)]
  have inc := sum_const_nat col
  simp_rw [card_filter] at inc
  rw [sum_comm] at inc
  simp_rw [← card_filter] at inc
  rw [sum_const_nat row, s.size] at inc
  change P.card = 5
  omega

theorem missed {x : V} (hx : x ∈ A) : (localColours F O A \ hit F O x).card = 1 := by
  have eq : localColours F O A ∩ hit F O x = rareAt F O x := by
    ext c
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨h₂, (s.endpoints h₁).1⟩
    intro h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩, (mem_sdiff.mp h).1⟩
  have h := card_sdiff_add_card_inter (localColours F O A) (hit F O x)
  rw [eq, s.tight.four (s.sub hx), s.local_size] at h
  omega

/-- Each ordinary vertex of A misses just one of the five colours, so
at most five of the six exterior vertices receive an A-coloured edge. -/
theorem outside [Fintype V] (nv : Fintype.card V = 16) :
    ∃ e ∉ O, ∀ x ∈ A, F.colour e x ∉ localColours F O A := by
  let atX (x : V) := (localColours F O A \ hit F O x).image (fun c => F.mate c x)
  have le : (A.biUnion atX).card ≤ 5 := calc
    _ ≤ ∑ x ∈ A, (atX x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ A, (1 : ℕ) :=
      sum_le_sum fun x hx => card_image_le.trans_eq (s.missed hx)
    _ = 5 := by simp [s.size]
  have no : ¬ Oᶜ ⊆ A.biUnion atX := by
    intro h
    have hh := card_le_card h
    rw [card_compl, nv, s.tight.size] at hh
    omega
  obtain ⟨e, he, free⟩ := not_subset.mp no
  have eo := mem_compl.mp he
  refine ⟨e, eo, ?_⟩
  intro x hx h
  have eq := (F.edge _ _ _ (show x ≠ e from fun h => eo (h ▸ s.sub hx))).mp (F.symm x e)
  exact free (mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨_,mem_sdiff.mpr
    ⟨h,fun m => eo (eq ▸ mem_hit.mp m)⟩,eq⟩⟩)

omit [DecidableEq C] in
theorem outside_rare {e x : V} (he : e ∉ O) (hx : x ∈ O) :
    F.colour e x ∉ colours F O 10 := by
  intro h
  have eq := (F.edge _ _ _ (show x ≠ e from fun h => he (h ▸ hx))).mp (F.symm x e)
  exact he (eq ▸ s.tight.all_hit h hx)

theorem other_colour {e : V} (he : e ∉ O)
    (free : ∀ x ∈ A, F.colour e x ∉ localColours F O A)
    {u : V} (hu : u ∈ O \ A) : F.colour e u ∈ localColours F O A := by
  let P := localColours F O A ∪ colours F O 10
  have dis : Disjoint (localColours F O A) (colours F O 10) :=
    disjoint_left.mpr fun _ h => (s.endpoints h).1
  have ne (x : V) (hx : x ∈ O) : e ≠ x := fun h => he (h.symm ▸ hx)
  have eq : A.image (F.colour e) = Pᶜ := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      exact mem_compl.mpr fun h => (mem_union.mp h).elim (free x hx) (s.outside_rare he (s.sub hx))
    rw [card_image_of_injOn (fun x hx z hz => F.colour_inj (ne _ (s.sub hx)) (ne _ (s.sub hz))),
      s.size, card_compl, s.tight.palette]
    unfold P
    rw [card_union_of_disjoint dis, s.local_size, s.tight.frequent]
  by_contra no
  have m : F.colour e u ∈ Pᶜ :=
    mem_compl.mpr fun h => (mem_union.mp h).elim no (s.outside_rare he (mem_sdiff.mp hu).1)
  rw [← eq] at m
  obtain ⟨x,hx,h⟩ := mem_image.mp m
  exact (mem_sdiff.mp hu).2 (F.colour_inj (ne _ (s.sub hx)) (ne _ (mem_sdiff.mp hu).1) h ▸ hx)

theorem other_ends {x : V} (hx : x ∈ A) {e : V} (he : e ∉ O)
    (free : ∀ x ∈ A, F.colour e x ∉ localColours F O A) :
    F.ends O (F.colour e x) ⊆ O \ A := by
  intro u hu
  obtain ⟨uo, mu⟩ := mem_filter.mp hu
  exact mem_sdiff.mpr ⟨uo,fun h => free x hx (mem_biUnion.mpr
    ⟨u,h,mem_sdiff.mpr ⟨mem_hit.mpr mu, s.outside_rare he (s.sub hx)⟩⟩)⟩

/-- Of the two internal edges matching the spoke ea, one avoids the
unique possible vertex receiving the colour missed at a. -/
theorem opposite_edge {a e : V} (ha : a ∈ A) (he : e ∉ O)
    (free : ∀ x ∈ A, F.colour e x ∉ localColours F O A) :
    ∃ u ∈ O \ A, ∃ v ∈ O \ A, u ≠ v ∧ F.colour u v = F.colour e a ∧
      F.mate (F.colour e u) a ∈ O ∧ F.mate (F.colour e v) a ∈ O := by
  obtain ⟨q,hq⟩ := card_eq_one.mp (s.missed ha)
  let z := F.mate q e
  have good (y : V) (hy : y ∈ O \ A) (ne : y ≠ z) : F.mate (F.colour e y) a ∈ O := by
    by_contra bad
    have h : F.colour e y ∈ localColours F O A \ hit F O a :=
      mem_sdiff.mpr ⟨s.other_colour he free hy, fun m => bad (mem_hit.mp m)⟩
    rw [hq, mem_singleton] at h
    exact ne ((F.edge q e y (fun eq => he (eq.symm ▸ (mem_sdiff.mp hy).1))).mp h).symm
  let c := F.colour e a
  have no : ¬ F.ends O c ⊆ {z, F.mate c z} := by
    intro h
    have enough : (F.ends O c).card = 4 := s.rare (s.outside_rare he (s.sub ha))
    have := (card_le_card h).trans card_le_two
    omega
  obtain ⟨u,hu,out⟩ := not_subset.mp no
  have hv : F.mate c u ∈ F.ends O c := by
    obtain ⟨h,m⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨m, by rw [F.invol]; exact h⟩
  have sub := s.other_ends ha he free
  refine ⟨u,sub hu,F.mate c u,sub hv,(F.ne _ _).symm,F.mate_colour _ _,
    good u (sub hu) (fun eq => out (mem_insert.mpr (.inl eq))), good _ (sub hv) ?_⟩
  intro h
  exact out (mem_insert.mpr (.inr (mem_singleton.mpr (by rw [← h, F.invol]))))

end Half
end WildFour.Factorization.Seven
