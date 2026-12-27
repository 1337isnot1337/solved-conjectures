import GPThreeDefs

/-!
# Selected vertices on short connectors

First maximize a weight depending only on arcs of the connector, then
force the prescribed order on its complement. Both moves are available
at selected vertices, so the four successive weights 1,2,2,1 force the
two shortcuts if there are four selected vertices of the path.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {P S : Finset V} {t : ℕ} {x a b c y : V}

private def OptimalOn (U D : Arcs V) (S : Finset V) (w : Arcs V → ℕ) : Prop :=
  ∀ v ∈ S, (∃ E, Outside D E v ∧ (∀ z, U v z → E v z) ∧ w E ≤ w D) ∧
    (∃ E, Outside D E v ∧ (∀ z, U z v → E z v) ∧ w E ≤ w D)

private theorem weighted (m : MissingDegree U t) (w : Arcs V → ℕ)
    (locality : ∀ D E, (∀ a ∈ P, ∀ b ∈ P, D a b ↔ E a b) → w D = w E)
    (loss : ThreeLoss U P t) :
    ∃ D S, Orients U D ∧ General D S ∧ 4 ≤ (S ∩ P).card ∧ OptimalOn U D S w := by
  classical
  obtain ⟨r, inj, small⟩ := loss
  let high (D : Arcs V) := Orients U D ∧ t ≤ score D
  let F := univ.filter high
  have ne : F.Nonempty := by
    obtain ⟨G, og⟩ := simple_orientation U m.sym m.loopless
    obtain ⟨D, od, top⟩ := attain_max U G og ∅ ⟨m.sym, by simp⟩
    refine ⟨D, mem_filter.mpr ⟨mem_univ _, od, ?_⟩⟩
    rw [top]
    simpa [joinMax] using m.high.le
  obtain ⟨D, hd, best⟩ := exists_max_image F w ne
  have opt (E : Arcs V) (e : high E) : w E ≤ w D :=
    best E (mem_filter.mpr ⟨mem_univ _, e⟩)
  obtain ⟨E, ⟨⟨oe, hi⟩, eq⟩, next⟩ :=
    extremal U m.sym (univ \ P) r (fun _ _ _ _ h => inj h) (fun E => high E ∧ w E = w D)
      ⟨D, (mem_filter.mp hd).2, rfl⟩ (fun _ h => h.1.1)
  obtain ⟨S, g, size⟩ := score_max E
  have big : t < S.card := by
    rw [size]
    exact lt_of_le_of_ne hi (fun h => m.miss ⟨E, oe, h.symm⟩)
  have move (v : V) (hv : v ∈ S) (B : Arcs V) (ob : Orients U B)
      (fresh : General B (S.erase v)) : high B := by
    have := score_bound B _ fresh
    have := card_erase_add_one hv
    exact ⟨ob, by omega⟩
  have sink (v : V) (hv : v ∈ S) :
      ∃ B, high B ∧ Outside E B v ∧ (∀ z, U z v → B z v) := by
    obtain ⟨B, ob, out, src, fresh⟩ := Track.make_source U (Bip.rev E) m.sym
      (Bip.orients_rev m.sym oe) v S (Bip.general_rev g) hv
    have o := Bip.orients_rev m.sym ob
    exact ⟨Bip.rev B, move v hv _ o (Bip.general_rev fresh),
      fun a b ha hb => out b a hb ha, fun z h => ((o z v).2.2 h).resolve_right (src z)⟩
  refine ⟨E, S, oe, g, ?_, ?_⟩
  swap
  · intro v hv
    obtain ⟨B, ob, out, src, fresh⟩ := Track.make_source U E m.sym oe v S g hv
    obtain ⟨C, highC, same, into⟩ := sink v hv
    exact ⟨⟨B, out, fun z h => ((ob v z).2.2 h).resolve_right (src z),
      (opt B (move v hv B ob fresh)).trans_eq eq.symm⟩, ⟨C, same, into, (opt C highC).trans_eq eq.symm⟩⟩
  suffices few : (S ∩ (univ \ P)).card + 2 < t by
    have size := card_inter_add_card_sdiff S P
    rw [show S \ P = S ∩ (univ \ P) by ext; simp] at size
    omega
  have tr := general_transitive oe g
  refine small _ inter_subset_right E oe
    (fun _ hu _ hv _ hw => tr _ (inter_subset_left hu) _ (inter_subset_left hv)
      _ (inter_subset_left hw)) ?_
  intro a ha b hb
  obtain ⟨sa, out⟩ := mem_inter.mp ha
  obtain ⟨B, highB, same, into⟩ := sink a sa
  have away (u : V) (hu : u ∈ P) : u ≠ a := fun e => (mem_sdiff.mp out).2 (e ▸ hu)
  have keep := locality E B (fun u hu v hv => same u v (away u hu) (away v hv))
  exact next a out B ⟨highB, keep.symm.trans eq⟩ same into b (mem_inter.mp hb).2

open scoped Classical

private noncomputable def hit (D : Arcs V) (x y : V) : ℕ := if D x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem keep_hit {E : Arcs V} (same : Outside D E x) (ax : a ≠ x) (bx : b ≠ x) :
    hit E a b = hit D a b := by simp [hit, same a b ax bx]

/-- Three vertices cannot contain four selected ones. On a set of order
four, forcing an induced triple forward prevents selecting all four. -/
theorem short_bound (m : MissingDegree U t) (loss : ThreeLoss U P t)
    (few : P.card ≤ 3 ∨ P.card ≤ 4 ∧ ContainsP3 U P) : False := by
  rcases few with h | ⟨h, x, hx, a, ha, b, hb, xa, ab, ne, no⟩
  · obtain ⟨_, S, _, _, many, _⟩ := weighted m (fun _ => 0) (fun _ _ _ => rfl) loss
    have := card_le_card (show S ∩ P ⊆ P from inter_subset_right)
    omega
  have localW (D E : Arcs V) (same : ∀ a ∈ P, ∀ b ∈ P, D a b ↔ E a b) :
      hit D x a + hit D a b = hit E x a + hit E a b := by
    simp [hit, same x hx a ha, same a ha b hb]
  obtain ⟨D, S, o, g, many, opt⟩ :=
    weighted m (fun D => hit D x a + hit D a b) localW loss
  have sub : P ⊆ S := by
    have eq := eq_of_subset_of_card_le inter_subset_right (h.trans many)
    rw [← eq]
    exact inter_subset_left
  have dx : D x a := by
    obtain ⟨E, same, src, le⟩ := (opt x (sub hx)).1
    dsimp only at le
    rw [keep_hit same (show a ≠ x by rintro rfl; exact m.loopless _ xa) ne.symm] at le
    by_contra miss
    simp [hit, src _ xa, miss] at le
  have db : D a b := by
    obtain ⟨E, same, sink, le⟩ := (opt b (sub hb)).2
    dsimp only at le
    rw [keep_hit same ne (show a ≠ b by rintro rfl; exact m.loopless _ ab)] at le
    by_contra miss
    simp [hit, sink _ ab, miss] at le
  exact no ((o x b).1 (general_transitive o g x (sub hx) a (sub ha) b (sub hb) dx db))

private noncomputable def fourWeight (x a b c y : V) (D : Arcs V) : ℕ :=
  hit D x a + 2 * hit D a b + 2 * hit D b c + hit D c y

omit [Fintype V] [DecidableEq V] in
private theorem force_arcs (opt : OptimalOn U D S (fourWeight x a b c y))
    (xa : U x a) (ab : U a b) (bc : U b c) (cy : U c y)
    (xa' : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xy : x ≠ y)
    (ba : b ≠ a) (bc' : b ≠ c) (ac : a ≠ c) (ay : a ≠ y) (by' : b ≠ y) (cy' : c ≠ y) :
    (x ∈ S → D x a) ∧ (a ∈ S → D a b) ∧ (c ∈ S → D b c) ∧ (y ∈ S → D c y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    obtain ⟨E, same, src, le⟩ := (opt x hx).1
    unfold fourWeight at le
    rw [keep_hit same xa'.symm xb.symm, keep_hit same xb.symm xc.symm,
      keep_hit same xc.symm xy.symm] at le
    by_contra miss
    simp only [hit, ite_eq_left (src _ xa), ite_eq_right miss] at le
    omega
  · intro ha
    obtain ⟨E, same, src, le⟩ := (opt a ha).1
    unfold fourWeight at le
    rw [keep_hit same ba ac.symm, keep_hit same ac.symm ay.symm] at le
    by_contra miss
    simp only [hit, ite_eq_left (src _ ab), ite_eq_right miss] at le
    split_ifs at le <;> omega
  · intro hc
    obtain ⟨E, same, sink, le⟩ := (opt c hc).2
    unfold fourWeight at le
    rw [keep_hit same xc ac, keep_hit same ac bc'] at le
    by_contra miss
    simp only [hit, ite_eq_left (sink _ bc), ite_eq_right miss] at le
    split_ifs at le <;> omega
  · intro hy
    obtain ⟨E, same, sink, le⟩ := (opt y hy).2
    unfold fourWeight at le
    rw [keep_hit same xy ay, keep_hit same ay by', keep_hit same by' cy'] at le
    by_contra miss
    simp only [hit, ite_eq_left (sink _ cy), ite_eq_right miss] at le
    omega

omit [Fintype V] [DecidableEq V] in
private theorem shortcut (o : Orients U D) (g : General D S)
    (hx : x ∈ S) (ha : a ∈ S) (hy : y ∈ S) (xa : x ≠ a) (ay : a ≠ y) (xy : x ≠ y)
    (miss : ¬ U x y) {i j : ℕ} (len : i+j = 3) (p : Walk D i x a) (q : Walk D j a y) :
    ∃ v, U x v ∧ U v y := by
  by_contra h
  apply g x hx a ha y hy xa ay xy
  refine ⟨i,j,p,q,?_⟩
  intro k hk w
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact xy w
  · obtain ⟨v, e, r⟩ := w
    exact miss ((show v = y from r) ▸ (o x v).1 e)
  obtain ⟨v, e, u, f, r⟩ := w
  exact h ⟨v, (o x v).1 e, (show u = y from r) ▸ (o v u).1 f⟩

omit [Fintype V] in
private theorem unique_omission (size : P.card = 5) (many : 4 ≤ (S ∩ P).card)
    (hx : x ∈ P) (miss : x ∉ S) (hy : y ∈ P) (ne : y ≠ x) : y ∈ S := by
  have sub : S ∩ P ⊆ P.erase x := by
    intro w hw
    obtain ⟨gs, gp⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨fun h => miss (h ▸ gs), gp⟩
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_erase_of_mem hx, size]; exact many)
  have : y ∈ S ∩ P := eq.symm ▸ mem_erase.mpr ⟨ne, hy⟩
  exact (mem_inter.mp this).1

/-- A missing score above the complement's bound forces shortcuts
across both three-edge subpaths of this induced four-edge connector. -/
theorem four_force (m : MissingDegree U t) (loss : ThreeLoss U {x,a,b,c,y} t)
    (size : ({x,a,b,c,y} : Finset V).card = 5)
    (xa : U x a) (ab : U a b) (bc : U b c) (cy : U c y)
    (xb : ¬ U x b) (xc : ¬ U x c) (xy : ¬ U x y)
    (ac : ¬ U a c) (ay : ¬ U a y) (by' : ¬ U b y) :
    (∃ u, U x u ∧ U u c) ∧ (∃ v, U a v ∧ U v y) := by
  let P : Finset V := {x,a,b,c,y}
  have xp : x ∈ P := by simp [P]
  have ap : a ∈ P := by simp [P]
  have bp : b ∈ P := by simp [P]
  have cp : c ∈ P := by simp [P]
  have yp : y ∈ P := by simp [P]
  have localW (D E : Arcs V) (same : ∀ u ∈ P, ∀ v ∈ P, D u v ↔ E u v) :
      fourWeight x a b c y D = fourWeight x a b c y E := by
    simp [fourWeight, hit, same x xp a ap, same a ap b bp, same b bp c cp, same c cp y yp]
  obtain ⟨D, S, o, g, many, opt⟩ := weighted m (fourWeight x a b c y) localW loss
  have diff {u v} (edge : U u v) : u ≠ v := by
    rintro rfl
    exact m.loopless _ edge
  have nb : x ≠ b := fun h => xc (h.symm ▸ bc)
  have nc : x ≠ c := fun h => ac (h ▸ (m.sym x a).mp xa)
  have ny : x ≠ y := fun h => ay (h ▸ (m.sym x a).mp xa)
  have nac : a ≠ c := fun h => ay (h.symm ▸ cy)
  have nay : a ≠ y := fun h => xy (h ▸ xa)
  have nby : b ≠ y := fun h => ay (h ▸ ab)
  obtain ⟨dx, da, dc, dy⟩ := force_arcs opt xa ab bc cy (diff xa) nb nc ny (diff ab).symm
    (diff bc) nac nay nby (diff cy)
  have omission {u v : V} (hu : u ∈ P) (no : u ∉ S) (hv : v ∈ P) (ne : v ≠ u) :=
    unique_omission size many hu no hv ne
  have no : b ∉ S := by
    intro hb
    have tr := general_transitive o g
    have last (hc : c ∈ S) (hy : y ∈ S) :=
      by' ((o b y).1 (tr b hb c hc y hy (dc hc) (dy hy)))
    by_cases hx : x ∈ S
    · by_cases ha : a ∈ S
      · exact xb ((o x b).1 (tr x hx a ha b hb (dx hx) (da ha)))
      exact last (omission ap ha cp nac.symm) (omission ap ha yp nay.symm)
    exact last (omission xp hx cp nc.symm) (omission xp hx yp ny.symm)
  have hx := omission bp no xp nb
  have ha := omission bp no ap (diff ab)
  have hc := omission bp no cp (diff bc).symm
  have hy := omission bp no yp nby.symm
  exact ⟨shortcut o g hx ha hc (diff xa) nac nc xc (i := 1) (j := 2)
    rfl ⟨a, dx hx, rfl⟩ ⟨b, da ha, c, dc hc, rfl⟩,
    shortcut o g ha hc hy nac (diff cy) nay ay (i := 2) (j := 1)
      rfl ⟨b, da ha, c, dc hc, rfl⟩ ⟨y, dy hy, rfl⟩⟩

end GPInterval.Rank.Pair
