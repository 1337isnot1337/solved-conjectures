import GPDegreeOuter
import GPClusterEntry
import GPFrontRotation

/-!
# A degree-two vertex with no admissible detour

On a path with separated outer cliques, inspect the first vertex after
the initial clique. If it has a unique neighbour there, deleting that
neighbour leaves components met uniformly. A reordering often reduces
the problem to this same case. The final obstruction supplies three
induced paths pointing forward with no vertex common to all three.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
  {p x q a y u v z h : V} {t i : ℕ} {C D : Finset V}

omit [Fintype V] in
private theorem clustered_union (sym : ∀ u v, U u v ↔ U v u)
    (cl : ¬ ContainsP3 U C) (dl : ¬ ContainsP3 U D)
    (sep : ∀ a ∈ C, ∀ b ∈ D, ¬ U a b) : ¬ ContainsP3 U (C ∪ D) := by
  rintro ⟨a, ha, b, hb, c, hc, ab, bc, ne, gap⟩
  rcases mem_union.mp hb with bC | bD
  · have aC := (mem_union.mp ha).resolve_right fun h => sep b bC a h ((sym a b).mp ab)
    have cC := (mem_union.mp hc).resolve_right fun h => sep b bC c h bc
    exact cl ⟨a, aC, b, bC, c, cC, ab, bc, ne, gap⟩
  · have aD := (mem_union.mp ha).resolve_left fun h => sep a h b bD ab
    have cD := (mem_union.mp hc).resolve_left fun h => sep c h b bD ((sym b c).mp bc)
    exact dl ⟨a, aD, b, bD, c, cD, ab, bc, ne, gap⟩

omit [Fintype V] [DecidableEq V] in
private theorem clique_cluster (cl : Clique U C) : ¬ ContainsP3 U C := by
  rintro ⟨a, ha, _, _, c, hc, _, _, ne, gap⟩
  exact gap (cl a ha c hc ne)

omit [Fintype V] in
private theorem isolated_cluster (sym : ∀ u v, U u v ↔ U v u)
    (cl : Clique U C) (iso : ∀ b ∈ C, ¬ U a b) : ¬ ContainsP3 U (insert a C) := by
  rw [← singleton_union]
  refine clustered_union sym (clique_cluster ?_) (clique_cluster cl) ?_
  · intro b hb c hc ne
    exact (ne ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm)).elim
  · intro b hb
    exact (mem_singleton.mp hb).symm ▸ iso

theorem next_front (ord : PathOrder U univ r) (ra : r a = i) :
    front r (i+1) = insert a (front r i) := by
  ext b
  simp only [mem_insert, mem_front]
  refine ⟨fun hb => ?_, ?_⟩
  · by_cases small : r b < i
    · exact .inr small
    exact .inl (ord.inj b (mem_univ _) a (mem_univ _) (by omega))
  · rintro (rfl | h) <;> omega

/-- The first vertex outside the initial clique has a unique contact v.
Removing v isolates that vertex, leaving the two cliques apart. -/
theorem long_single_contact (m : MissingDegree U t) (ord : PathOrder U univ r)
    (ra : r a = i) (fit : i + 3 ≤ t)
    (cl : Clique U (front r i)) (dl : Clique U (front (reverseRank r) (t-i-2)))
    (sep : ∀ b ∈ front r (i+1), ∀ c ∈ front (reverseRank r) (t-i-2), ¬ U b c)
    (hv : v ∈ front r i) (av : U a v) (hz : z ∈ front r i) (az : ¬ U a z)
    (only : ∀ b ∈ front r i, U a b → b = v) : False := by
  let C := front r i
  let D := front (reverseRank r) (t-i-2)
  let H := insert a C ∪ D
  have size := m.size
  have span : i + 1 + (t-i-2) ≤ Fintype.card V := by omega
  have split : Disjoint (front r (i+1)) D := opposite span
  have path := intervening ord span
  have count : (front r (i+1) ∪ D).card + 1 = t := by
    rw [card_union_of_disjoint split, card_front ord _ (by omega),
      show D.card = t-i-2 from card_front (reverse_order m.sym ord) _ (by omega)]
    omega
  rw [next_front ord ra] at split path count sep
  have out : H ≠ univ := by
    intro eq
    change H.card + 1 = t at count
    rw [eq, card_univ] at count
    omega
  have vc : v ∈ insert a C := mem_insert_of_mem hv
  have av' : a ≠ v := fun e => m.loopless v (e ▸ av)
  have vz : v ≠ z := fun e => az (e ▸ av)
  have p3 : ContainsP3 U H :=
    ⟨a, mem_union_left _ (mem_insert_self _ _), v, mem_union_left _ vc,
      z, mem_union_left _ (mem_insert_of_mem hz), av, cl v hv z hz vz,
      fun e => by have := mem_front.mp hz; have := congrArg r e; omega, az⟩
  have erase : ¬ ContainsP3 U (H.erase v) := by
    unfold H
    rw [erase_union_distrib, erase_insert_of_ne av',
      erase_eq_of_notMem (disjoint_left.mp split vc)]
    refine clustered_union m.sym (isolated_cluster m.sym ?_ ?_) (clique_cluster dl) ?_
    · exact fun b hb c hc => cl b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
    · exact fun b hb ab => ne_of_mem_erase hb (only b (mem_of_mem_erase hb) ab)
    · intro b hb
      exact sep b (insert_subset_insert a (erase_subset v C) hb)
  have uniform : ∀ b ∈ H.erase v, ∀ c ∈ H.erase v, U b c → U v b → U v c := by
    intro b hb c hc bc vb
    have left := (mem_union.mp (mem_of_mem_erase hb)).resolve_right fun h => sep v vc b h vb
    have right := (mem_union.mp (mem_of_mem_erase hc)).resolve_right fun h => sep b left c h bc
    rcases mem_insert.mp right with rfl | hc'
    · exact (m.sym _ _).mp av
    · exact cl v hv c hc' (ne_of_mem_erase hc).symm
  obtain ⟨E, o, scoreE⟩ :=
    entry_clusters m.sym m.loopless path out v (mem_union_left _ vc) p3 erase uniform
  exact m.miss ⟨E, o, scoreE.trans count⟩

/-- If y misses the clique, y can be treated as an extra singleton
component on the side opposite that clique, with a as the sink. -/
private theorem partial_contact (m : MissingDegree U t)
    (path : HasPath U (univ \ (insert y (insert a C) ∪ D)))
    (cl : Clique U C) (dl : Clique U D) (dis : Disjoint (insert y (insert a C)) D)
    (sep : ∀ b ∈ insert y (insert a C), ∀ c ∈ D, ¬ U b c)
    (ac : a ∉ C) (yc : y ∉ C) (ay : U a y)
    (hv : v ∈ C) (av : U a v) (hz : z ∈ C) (az : ¬ U a z)
    (miss : ∀ b ∈ C, ¬ U b y) :
    ∃ E, Orients U E ∧ score E = (insert y (insert a C) ∪ D).card := by
  have aa : a ∈ insert y (insert a C) := mem_insert_of_mem (mem_insert_self _ _)
  have ne : a ≠ y := fun e => m.loopless y (e ▸ ay)
  have dis' : Disjoint C (insert y D) := by
    apply disjoint_left.mpr
    intro b hb he
    rcases mem_insert.mp he with rfl | hd
    · exact yc hb
    exact disjoint_left.mp dis (mem_insert_of_mem (mem_insert_of_mem hb)) hd
  have sep' : ∀ b ∈ C, ∀ c ∈ insert y D, ¬ U b c := by
    intro b hb c hc
    rcases mem_insert.mp hc with rfl | hd
    · exact miss b hb
    exact sep b (mem_insert_of_mem (mem_insert_of_mem hb)) c hd
  refine several_cliques m.sym m.loopless path (mem_union_left _ aa) ?_ ac ?_ dis' cl
    (isolated_cluster m.sym dl (sep y (mem_insert_self _ _))) sep' hz az ⟨v,hv,av⟩
    (mem_insert_self _ _) ay
  · intro b
    simp only [mem_union, mem_insert]
    tauto
  · exact fun h => (mem_insert.mp h).elim ne (disjoint_left.mp dis aa)

/-- The order y,a,v,h,u gives forward induced paths y-a-v, y-h-u
and a-v-h. Every possible single omission misses at least one path. -/
private theorem exceptional_contact (m : MissingDegree U t)
    (path : HasPath U (univ \ (insert y (insert a C) ∪ D)))
    (cl : Clique U C) (dl : Clique U D) (dis : Disjoint (insert y (insert a C)) D)
    (sep : ∀ b ∈ insert y (insert a C), ∀ c ∈ D, ¬ U b c)
    (ac : a ∉ C) (yc : y ∉ C) (ay : U a y)
    (hu : u ∈ C) (hv : v ∈ C) (hh : h ∈ C) (uv : u ≠ v)
    (uh : u ≠ h) (vh : v ≠ h) (av : U a v) (ah : ¬ U a h)
    (yh : U y h) (yu : ¬ U y u) (yv : ¬ U y v) :
    ∃ E, Orients U E ∧ score E = (insert y (insert a C) ∪ D).card := by
  let H := insert y (insert a C) ∪ D
  have ne : a ≠ y := fun e => m.loopless y (e ▸ ay)
  have tr : ∃ E, Orients U E ∧ TransitiveOn E H := by
    obtain ⟨F, o, tf⟩ := clique_two m.sym m.loopless cl y a yc ac ne.symm
    obtain ⟨S, E, sub, oe, te, size⟩ := cap_attained U F o H
    have all : S = H := by
      apply eq_of_subset_of_card_le sub
      rw [size]
      unfold H
      rw [anticomplete_cap m.sym o dis sep, clique_cap m.sym m.loopless dl,
        card_union_of_disjoint dis]
      exact Nat.add_le_add (trans_bound o (Subset.refl _) tf) le_rfl
    exact ⟨E, oe, all ▸ te⟩
  have inH (b : V) (hb : b ∈ C) : b ∈ H :=
    mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hb))
  have aH : a ∈ H := mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
  have yH : y ∈ H := mem_union_left _ (mem_insert_self _ _)
  have va : v ≠ a := fun e => ac (e ▸ hv)
  have vy : v ≠ y := fun e => yc (e ▸ hv)
  have ha : h ≠ a := fun e => ac (e ▸ hh)
  have hy : h ≠ y := fun e => yc (e ▸ hh)
  have ua : u ≠ a := fun e => ac (e ▸ hu)
  have uy : u ≠ y := fun e => yc (e ▸ hu)
  let f (b : V) := if b = y then 4 else if b = a then 3 else
    if b = v then 2 else if b = h then 1 else 0
  obtain ⟨s, inj, dec⟩ := entry_tiebreak f
  have before {b c : V} (lt : f c < f b) : s b < s c := by
    rcases lt_trichotomy (s b) (s c) with l | e | g
    · exact l
    · exact (lt.ne (congrArg f (inj e).symm)).elim
    · exact (lt.not_ge (dec _ _ g)).elim
  have ya' : s y < s a := before (by simp [f, ne])
  have av' : s a < s v := before (by simp [f, ne, vy, va])
  have vh' : s v < s h := before (by simp [f, vy, va, hy, ha, vh.symm])
  have hu' : s h < s u := before (by simp [f, hy, ha, vh.symm, uy, ua, uv, uh])
  refine ordered_terminal m.sym path ⟨y, yH⟩ tr s (fun _ _ _ _ e => inj e) ?_
  intro b _
  by_cases yb : y = b
  · subst b
    exact ⟨a, aH, v, inH _ hv, h, inH _ hh, av, cl v hv h hh vh, ah, ne, vy, hy, av', vh'⟩
  by_cases stop : a = b ∨ v = b
  · have hb : h ≠ b := fun e => stop.elim (fun g => ha (e.trans g.symm))
      (fun g => vh (g.trans e.symm))
    have ub : u ≠ b := fun e => stop.elim (fun g => ua (e.trans g.symm))
      (fun g => uv (e.trans g.symm))
    exact ⟨y, yH, h, inH _ hh, u, inH _ hu, yh, cl h hh u hu uh.symm,
      yu, yb, hb, ub, ya'.trans (av'.trans vh'), hu'⟩
  exact ⟨y, yH, a, aH, v, inH _ hv, (m.sym _ _).mp ay, av, yv, yb,
    (not_or.mp stop).1, (not_or.mp stop).2, ya', av'⟩

/-- After reordering, the first three vertices induce a path. The
outer-ends reduction now necessarily leaves a clique of size two. -/
theorem long_early_gap (m : MissingDegree U t) (ord : PathOrder U univ r)
    (lo : 2 ≤ i) (fit : i + 3 ≤ t)
    (cl : Clique U (front r i)) (dl : Clique U (front (reverseRank r) (t-i-2)))
    (sep : ∀ b ∈ front r (i+1), ∀ c ∈ front (reverseRank r) (t-i-2), ¬ U b c)
    (ra : r a = 0) (ru : r u = 1) (rz : r z = 2) (az : ¬ U a z) : False := by
  have ha : a ∈ front r i := mem_front.mpr (by omega)
  have hu : u ∈ front r i := mem_front.mpr (by omega)
  have hi : i ≤ 2 := by
    by_contra! gt
    exact az (cl a ha z (mem_front.mpr (by omega)) (fun e => by have := congrArg r e; omega))
  have za : ¬ U z a := fun e => az ((m.sym _ _).mp e)
  have zu := (m.sym u z).mp (ord.next u (mem_univ _) z (mem_univ _) (by omega))
  refine long_single_contact m ord (show r z = i by omega) fit cl dl sep hu zu ha za ?_
  intro b hb zb
  have := mem_front.mp hb
  have nz : r b ≠ 0 := by
    intro e
    have eq := ord.inj b (mem_univ _) a (mem_univ _) (e.trans ra.symm)
    exact za (eq ▸ zb)
  exact ord.inj b (mem_univ _) u (mem_univ _) (by omega)

/-- Specialization when one further vertex is also separated. -/
theorem early_gap (m : MissingDegree U t) (ord : PathOrder U univ r)
    (lo : 2 ≤ i) (fit : i + 3 ≤ t)
    (cl : Clique U (front r i)) (dl : Clique U (front (reverseRank r) (t-i-2)))
    (sep : ∀ b ∈ front r (i+2), ∀ c ∈ front (reverseRank r) (t-i-2), ¬ U b c)
    (ra : r a = 0) (ru : r u = 1) (rz : r z = 2) (az : ¬ U a z) : False :=
  long_early_gap m ord lo fit cl dl
    (fun b hb => sep b (mem_front.mpr (Nat.lt_succ_of_lt (mem_front.mp hb)))) ra ru rz az

/-- The terminal cases only require the outer cliques and the exclusion
of a reordering that puts an induced path in the first three positions. -/
theorem terminal_contacts (m : MissingDegree U t) (ord : PathOrder U univ r)
    (lo : 2 ≤ i) (fit : i + 3 ≤ t)
    (cl : Clique U (front r i)) (stop : ¬ Clique U (front r (i+1)))
    (dl : Clique U (front (reverseRank r) (t-i-2)))
    (sep : ∀ b ∈ front r (i+2), ∀ c ∈ front (reverseRank r) (t-i-2), ¬ U b c)
    (forbid : ∀ ⦃a y : V⦄, r a = i → r y = i+1 → ∀ w z h : V,
      r w < i → r z < i → r h < i → U a w → ¬ U a z → U h y → w ≠ h → z ≠ h → False) :
    False := by
  have size := m.size
  obtain ⟨a, ha, ra⟩ := ord.onto i (by rw [card_univ]; omega)
  obtain ⟨y, hy, ry⟩ := ord.onto (i+1) (by rw [card_univ]; omega)
  obtain ⟨v, hv, rv⟩ := ord.onto (i-1) (by rw [card_univ]; omega)
  have ay := ord.next a ha y hy (by omega)
  have av := (m.sym v a).mp (ord.next v hv a ha (by omega))
  have vc : v ∈ front r i := mem_front.mpr (by omega)
  have ac : a ∉ front r i := fun h => by have := mem_front.mp h; omega
  have yc : y ∉ front r i := fun h => by have := mem_front.mp h; omega
  obtain ⟨z, zc, az⟩ : ∃ z ∈ front r i, ¬ U a z := by
    by_contra! all
    apply stop
    rw [next_front ord ra]
    intro b hb c hc ne
    rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
    · exact (ne rfl).elim
    · exact all c hc'
    · exact (m.sym _ _).mp (all b hb')
    · exact cl b hb' c hc' ne
  by_cases only : ∀ b ∈ front r i, U a b → b = v
  · exact long_single_contact m ord ra fit cl dl
      (fun b hb => sep b (mem_front.mpr (Nat.lt_succ_of_lt (mem_front.mp hb)))) vc av zc az only
  push Not at only
  obtain ⟨u, uc, au, uv⟩ := only
  have span : i + 2 + (t-i-2) ≤ Fintype.card V := by omega
  have dis : Disjoint (front r (i+2)) (front (reverseRank r) (t-i-2)) := opposite span
  have mid := intervening ord span
  have count : (front r (i+2) ∪ front (reverseRank r) (t-i-2)).card = t := by
    rw [card_union_of_disjoint dis, card_front ord _ (by omega),
      card_front (reverse_order m.sym ord) _ (by omega)]
    omega
  have ends : front r (i+2) = insert y (insert a (front r i)) :=
    (next_front ord ry).trans (congrArg (insert y) (next_front ord ra))
  rw [ends] at mid dis sep count
  apply m.miss
  rw [← count]
  by_cases iso : ∀ b ∈ front r i, ¬ U b y
  · exact partial_contact m mid cl dl dis sep ac yc ay vc av zc az iso
  have unique (h : V) (hc : h ∈ front r i) (edge : U h y) : h = z := by
    by_contra hz
    obtain ⟨w, wc, aw, wh⟩ : ∃ w ∈ front r i, U a w ∧ w ≠ h := by
      by_cases uh : u = h
      · exact ⟨v, vc, av, fun e => uv (uh.trans e.symm)⟩
      exact ⟨u, uc, au, uh⟩
    exact forbid ra ry w z h (mem_front.mp wc) (mem_front.mp zc) (mem_front.mp hc)
      aw az edge wh (Ne.symm hz)
  push Not at iso
  obtain ⟨h, hc, edge⟩ := iso
  have yz := (m.sym _ _).mp (show U z y from unique h hc edge ▸ edge)
  have uz : u ≠ z := fun e => az (e ▸ au)
  have vz : v ≠ z := fun e => az (e ▸ av)
  exact exceptional_contact m mid cl dl dis sep ac yc ay uc vc zc uv uz vz av az yz
    (fun e => uz (unique u uc ((m.sym _ _).mp e)))
    (fun e => vz (unique v vc ((m.sym _ _).mp e)))

/-- A missing score must allow some admissible detour on some
Hamilton order through a degree-two vertex. -/
theorem far_impossible (m : MissingDegree U t) (path : DegreePath U r p x q)
    (none : ∀ ⦃s : V → ℕ⦄ ⦃u y v z w : V⦄, DegreePath U s u y v →
      ¬ Admissible U t s y z w) : False := by
  obtain ⟨i, lo, ix, fit, cl, stop, dl, sep⟩ := outer_ends m path none
  refine terminal_contacts m path.ord lo fit cl stop dl sep ?_
  intro a y ra ry w z h wc zc hc aw az edge wh zh
  obtain ⟨s, step, sa, sw, sz⟩ := reorder_front m path (show r a + 1 = r y by omega)
    (by omega) (by rwa [ra]) w z h (by omega) (by omega) (by omega) aw az edge wh zh
  obtain ⟨_, lo', _, fit', cl', _, dl', sep'⟩ := outer_ends m step none
  exact early_gap m step.ord lo' fit' cl' dl' sep' sa sw sz az

end GPInterval.Rank.Pair
