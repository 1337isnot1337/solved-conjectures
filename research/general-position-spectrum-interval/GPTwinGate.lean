import GPTwinForce
import GPTwinTransfer
import GPTwinDefs
import GPPairOrder

/-!
# Moving one of two clique vertices onto a path

Place the other clique vertices before the path. The two remaining
vertices give two extra places over the anchored capacity. If the
target is missing, forcing an exclusion order selects both vertices.
Moving one onto the path then contradicts the same exclusion order.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {X A B P Z : Finset V}
    {x y p q : V} {s : V → ℕ}

private theorem clique_prefix (cl : Clique U Z) (ord : PathOrder U P s) (dis : Disjoint Z P)
    (hp : p ∈ P) (first : s p = 0) (adj : ∀ z ∈ Z, U z p) :
    ∃ r, PathOrder U (Z ∪ P) r ∧ (∀ z ∈ Z, r z < r p) ∧
      ∀ v ∈ P, r v = Z.card + s v := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe Z)
  let r (u : V) := if h : u ∈ Z then (e ⟨u,h⟩).val else Z.card + s u
  have onZ (u : V) (h : u ∈ Z) : r u = (e ⟨u,h⟩).val := dite_eq_left h
  have early (u : V) (h : u ∈ Z) : r u < Z.card := (onZ u h).trans_lt (e ⟨u,h⟩).isLt
  have onP (u : V) (h : u ∈ P) : r u = Z.card + s u := dite_eq_right (disjoint_right.mp dis h)
  have size := card_union_of_disjoint dis
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, fun z hz => by rw [onP p hp, first, add_zero]; exact early z hz,
    onP⟩
  · intro u hu
    rcases mem_union.mp hu with h | h
    · have := early u h
      omega
    rw [onP u h, size]
    exact Nat.add_lt_add_left (ord.lt u h) _
  · intro j hj
    by_cases small : j < Z.card
    · obtain ⟨⟨u,h⟩, eq⟩ := e.surjective ⟨j,small⟩
      exact ⟨u, mem_union_left _ h, (onZ u h).trans (congrArg Fin.val eq)⟩
    obtain ⟨u, h, eq⟩ := ord.onto (j-Z.card) (by omega)
    exact ⟨u, mem_union_right _ h, by rw [onP u h, eq]; omega⟩
  · intro u hu v hv eq
    rcases mem_union.mp hu with a | a <;> rcases mem_union.mp hv with b | b
    · rw [onZ u a, onZ v b] at eq
      exact congrArg Subtype.val (e.injective (Fin.ext eq))
    · have := early u a
      rw [onP v b] at eq
      omega
    · have := early v b
      rw [onP u a] at eq
      omega
    rw [onP u a, onP v b] at eq
    exact ord.inj u a v b (Nat.add_left_cancel eq)
  intro u hu v hv eq
  rcases mem_union.mp hu with a | a <;> rcases mem_union.mp hv with b | b
  · exact cl u a v b (by rintro rfl; omega)
  · have := early u a
    rw [onP v b] at eq
    rw [ord.inj v b p hp (by omega)]
    exact adj u a
  · have := early v b
    rw [onP u a] at eq
    omega
  rw [onP u a, onP v b] at eq
  exact ord.next u a v b (by omega)

/-- Any subclique of the ear may be placed before the path starting at p. -/
theorem ear_prefix (ear : Ear U X p q) (ord : PathOrder U P s) (dis : Disjoint X P)
    (hp : p ∈ P) (first : s p = 0) (Z : Finset V) (sub : Z ⊆ X) :
    ∃ r, PathOrder U (Z ∪ P) r ∧ (∀ z ∈ Z, r z < r p) ∧
      ∀ v ∈ P, r v = Z.card + s v :=
  clique_prefix (fun z hz w hw => ear.cl z (sub hz) w (sub hw)) ord
    (disjoint_of_subset_left sub dis) hp first
    (fun z hz => (ear.adj z (sub hz) p).mpr (.inr (.inl rfl)))


variable [Fintype V]

/-- Adjoin two vertices with the same single possible neighbour q in B.
Reverse the anchored orientation so q is a source, then add two sinks. -/
theorem twin_anchored (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (xb : x ∉ B) (yb : y ∉ B) (xy : x ≠ y)
    (ax : ∀ z ∈ B, U z x ↔ z = q) (ay : ∀ z ∈ B, U z y ↔ z = q) :
    anchoredCap U q B + 2 ≤ cap U (insert x (insert y B)) := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨M, sub, ⟨E, oe, tr, sink⟩, size⟩ := anchored_max o q B
  have rev : TransitiveOn (Bip.rev E) M :=
    fun u hu v hv w hw uv vw => tr w hw v hv u hu vw uv
  have source (u) (hu : u ∈ M) (v) (hv : v ∈ M) (edge : Bip.rev E u v) (vq : v = q) :
      False := by
    subst v
    exact sink hv u hu edge
  obtain ⟨R, ro, rt, same, endY⟩ := insert_sink sym loopless (Bip.orients_rev sym oe) rev y
    (fun u hu _ v hv edge vy => (source u hu v hv edge ((ay v (sub hv)).mp vy)).elim)
  have pred : ∀ u ∈ insert y M, u ≠ x → ∀ v ∈ insert y M, R u v → U v x → U u x := by
    intro u hu _ v hv edge vx
    have uy : u ≠ y := fun eq => endY v (eq ▸ edge)
    have um := (mem_insert.mp hu).resolve_left uy
    rcases mem_insert.mp hv with rfl | vm
    · exact (ax u (sub um)).mpr ((ay u (sub um)).mp ((ro u _).1 edge))
    have vy : v ≠ y := fun eq => yb (eq ▸ sub vm)
    exact (source u um v vm ((same u v uy vy).mpr edge) ((ax v (sub vm)).mp vx)).elim
  obtain ⟨L, lo, lt, _, _⟩ := insert_sink sym loopless ro rt x pred
  have out : y ∉ M := fun h => yb (sub h)
  have fresh : x ∉ insert y M := by
    exact fun h => (mem_insert.mp h).elim xy (fun hx => xb (sub hx))
  have count := trans_bound lo (insert_subset_insert x (insert_subset_insert y sub)) lt
  rwa [card_insert_of_notMem fresh, card_insert_of_notMem out, size] at count


private theorem twin_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (q : V) (p3 : ContainsP3 U B) :
    ∃ k : V → ℕ, (∀ u ∈ B, ∀ v ∈ B, k u = k v → u = v) ∧
      ∀ T ⊆ B, ∀ D, Orients U D → TransitiveOn D T →
        (∀ u ∈ T, ∀ v ∈ T, D u v → k u < k v) → T.card < anchoredCap U q B := by
  by_cases qb : q ∈ B
  · exact leaf_order sym loopless qb p3
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  rw [anchored_ordinary o qb]
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  exact excluding_order U sym loopless B ha hb hc ab bc ac no

omit [Fintype V] in
/-- Change only the arcs incident with x. Among vertices of A keep
just the first one as an out-neighbour of x. -/
private theorem extend_rank (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (o : Orients U D) (xa : x ∉ A) (rank : Ranked (restricted D A) A s A.card)
    (entry : ∀ u v, v ∈ A → D u v → u = x ∨ u ∈ A)
    {r : V → ℕ} (ord : PathOrder U (insert x A) r) (first : r x = 0)
    (offset : ∀ v ∈ A, r v = 1 + s v) :
    ∃ E, Orients U E ∧ Outside D E x ∧ Ranked E (insert x A) r (insert x A).card := by
  let keep (v : V) := v ∉ A ∨ s v = 0
  let E : Arcs V := fun u v =>
    if u = x then U u v ∧ keep v else if v = x then U u v ∧ ¬ keep u else D u v
  have same : Outside D E x := by
    intro u v ux vx
    simp [E, ux, vx]
  have oe : Orients U E := by
    intro u v
    by_cases ux : u = x
    · subst u
      by_cases vx : v = x
      · subst v
        simp [E, loopless]
      simp only [E, vx, ↓reduceIte, (sym v x)]
      tauto
    by_cases vx : v = x
    · subst v
      simp only [E, ux, ↓reduceIte, (sym x u)]
      tauto
    simpa [E, ux, vx] using o u v
  have ne (u : V) (ua : u ∈ A) : u ≠ x := fun h => xa (h ▸ ua)
  refine ⟨E, oe, same, ord.lt, ord.onto, ?_, ?_⟩
  · intro u hu v hv next
    have edge := ord.next u hu v hv next
    rcases mem_insert.mp hv with eqv | va
    · subst v; omega
    rcases mem_insert.mp hu with eq | ua
    · subst u
      have := offset v va
      exact (show E x v by simp only [E, ↓reduceIte]; exact ⟨edge, .inr (by omega)⟩)
    rw [offset u ua, offset v va] at next
    exact (same u v (ne u ua) (ne v va)).mp (rank.next u ua v va (by omega)).1
  intro u v hv edge
  rcases mem_insert.mp hv with eqv | va
  · subst v
    by_cases ux : u = x
    · exact ⟨mem_insert.mpr (.inl ux), by omega⟩
    have no : ¬ keep u := (show U u x ∧ ¬ keep u by simpa [E, ux] using edge).2
    exact ⟨mem_insert_of_mem (Classical.byContradiction fun h => no (.inl h)), by omega⟩
  by_cases ux : u = x
  · subst u
    have h : keep v := (show U x v ∧ keep v by simpa [E] using edge).2
    have zero := h.resolve_left (not_not.mpr va)
    rw [offset v va, zero, first]
    exact ⟨mem_insert_self .., le_rfl⟩
  have arc := (same u v ux (ne v va)).mpr edge
  have ua := (entry u v va arc).resolve_left ux
  have := (rank.step u v va ⟨arc, ua, va⟩).2
  rw [offset u ua, offset v va]
  exact ⟨mem_insert_of_mem ua, by omega⟩


/-- After the transfer, only one ear vertex remains off the path.
Order that vertex and B, then restrict the resulting selection to B. -/
private theorem final_order (sym : ∀ u v, U u v ↔ U v u) {t : ℕ}
    (miss : Bip.Missing U t) (state : Bip.State U (insert y B) D) (hi : t ≤ score D)
    (k : V → ℕ) (inj : ∀ u ∈ B, ∀ v ∈ B, k u = k v → u = v)
    (small : ∀ T ⊆ B, ∀ D, Orients U D → TransitiveOn D T →
      (∀ u ∈ T, ∀ v ∈ T, D u v → k u < k v) → T.card + 3 ≤ t) : False := by
  obtain ⟨j, one, mono⟩ := refine_blocks k
  obtain ⟨S, sub, E, oe, tr, fwd, many⟩ :=
    selected_order U sym (insert y B) j (fun _ _ _ _ h => one h) state hi miss
  have rest : S.erase y ⊆ B := fun _ h =>
    (mem_insert.mp (sub (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1
  have low := small _ rest E oe
    (fun _ a _ b _ c => tr _ (mem_of_mem_erase a) _ (mem_of_mem_erase b) _ (mem_of_mem_erase c))
    (by
      intro u hu v hv e
      have lt := fwd _ (mem_of_mem_erase hu) _ (mem_of_mem_erase hv) e
      rcases lt_trichotomy (k u) (k v) with less | eq | more
      · exact less
      · exact (lt.ne (congrArg j (inj _ (rest hu) _ (rest hv) eq))).elim
      exact (lt.asymm (mono v u more)).elim)
  rw [card_erase_eq_ite] at low
  split at low <;> omega


private theorem move_front (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ear : Ear U X p q) (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y)
    (ord : PathOrder U A s) (xa : x ∉ A) (ya : y ∉ A) (pa : p ∈ A)
    (early : ∀ z ∈ X, z ≠ x → z ≠ y → z ∈ A ∧ s z < s p)
    (later : q ∈ A → s p < s q)
    (adj : ∀ v ∈ A, s v = 0 → U x v) (eq : B = ((univ \ A).erase x).erase y)
    {t : ℕ} (miss : Bip.Missing U t) (hi : t ≤ cap U (univ \ A))
    (k : V → ℕ) (inj : ∀ u ∈ B, ∀ v ∈ B, k u = k v → u = v)
    (small : ∀ T ⊆ B, ∀ D, Orients U D → TransitiveOn D T →
      (∀ u ∈ T, ∀ v ∈ T, D u v → k u < k v) → T.card + 3 ≤ t) : False := by
  obtain ⟨D, S, o, src, _, rank, entry, gen, big, xs, ys, two⟩ :=
    twin_force_pair sym loopless miss ord xa ya xy eq hi k inj small
  obtain ⟨a, ha, first⟩ := ord.onto 0 (card_pos.mpr ⟨p, pa⟩)
  have cl : Clique U {x} := by simp [Clique]
  obtain ⟨r, path, head, rest⟩ := clique_prefix cl ord (by simp [xa]) ha first
    (by simpa using adj a ha first)
  rw [singleton_union] at path
  have offset (v : V) (va : v ∈ A) : r v = 1 + s v := by rw [rest v va, card_singleton]
  have zero : r x = 0 := by
    have lt := head x (mem_singleton_self _)
    rw [offset a ha, first] at lt
    omega
  obtain ⟨E, oe, same, next⟩ := extend_rank sym loopless o xa rank entry path zero offset
  have fresh := twin_transfer sym o oe ear hx hy xy xa ya pa
    (fun z hz zx zy => by
      obtain ⟨za, before⟩ := early z hz zx zy
      exact ⟨za, by rw [offset z za, offset p pa]; omega⟩)
    (fun qa => by rw [offset p pa, offset q qa]; exact Nat.add_lt_add_left (later qa) _)
    src same path next zero gen xs ys two
  have high : t ≤ score E := by
    have := score_bound E _ fresh
    have := card_erase_add_one xs
    omega
  have state : Bip.State U (insert y B) E := by
    have rem : univ \ insert y B = insert x A := by
      ext v
      by_cases vx : v = x
      · simp [eq, vx, xy]
      by_cases vy : v = y
      · simp [eq, vy, xy.symm, ya]
      simp [eq, vx, vy]
    refine ⟨oe, ?_⟩
    rw [rem]
    exact ⟨r, path, next⟩
  exact final_order sym miss state high k inj small


/-- Take a path starting at p outside the clique. If the unvisited
outside vertices contain an induced three-vertex path, the capacity
left by keeping those vertices and two ear vertices is attained. -/
theorem twin_gate (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ear : Ear U X p q) (hx : x ∈ X) (hy : y ∈ X) (xy : x ≠ y)
    (ord : PathOrder U P s) (dis : Disjoint X P) (hp : p ∈ P) (first : s p = 0)
    (later : q ∈ P → 0 < s q) (p3 : ContainsP3 U ((univ \ X) \ P)) :
    ∃ D, Orients U D ∧ score D = cap U (insert x (insert y ((univ \ X) \ P))) := by
  let B := (univ \ X) \ P
  let Z := (X.erase x).erase y
  let A := Z ∪ P
  let t := cap U (insert x (insert y B))
  have sub : Z ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  have out (z : V) (hz : z ∈ X) : z ∉ B := fun h =>
    (mem_sdiff.mp (mem_sdiff.mp h).1).2 hz
  have nb (z : V) (hz : z ∈ X) (v : V) (vb : v ∈ B) : U v z ↔ v = q := by
    have notX := (mem_sdiff.mp (mem_sdiff.mp vb).1).2
    have vp : v ≠ p := fun h => (mem_sdiff.mp vb).2 (h.symm ▸ hp)
    rw [sym, ear.adj z hz]
    simp [notX, vp]
  have gain : anchoredCap U q B + 2 ≤ t :=
    twin_anchored sym loopless (out x hx) (out y hy) xy (nb x hx) (nb y hy)
  obtain ⟨k, inj, exclude⟩ := twin_order sym loopless q p3
  have small (T) (tb : T ⊆ B) (D) (o : Orients U D) (tr : TransitiveOn D T)
      (fwd : ∀ u ∈ T, ∀ v ∈ T, D u v → k u < k v) : T.card + 3 ≤ t := by
    have h : T.card < anchoredCap U q B := exclude T tb D o tr fwd
    omega
  obtain ⟨r, path, early, shift⟩ := ear_prefix ear ord dis hp first Z sub
  have pa : p ∈ A := mem_union_right _ hp
  have xa : x ∉ A := by simp [A, Z, disjoint_left.mp dis hx]
  have ya : y ∉ A := by simp [A, Z, disjoint_left.mp dis hy]
  have front (z) (hz : z ∈ X) (zx : z ≠ x) (zy : z ≠ y) : z ∈ A ∧ r z < r p := by
    have zz : z ∈ Z := by simp [Z, hz, zx, zy]
    exact ⟨mem_union_left _ zz, early z zz⟩
  have after (qa : q ∈ A) : r p < r q := by
    have qp := (mem_union.mp qa).resolve_left (fun h => ear.qx (sub h))
    rw [shift p hp, shift q qp, first]
    exact Nat.add_lt_add_left (later qp) _
  have adj (v) (va : v ∈ A) (zero : r v = 0) : U x v := by
    rcases mem_union.mp va with vz | vp
    · exact ear.cl x hx v (sub vz) (fun h => xa (h.symm ▸ va))
    rw [shift v vp] at zero
    exact (ear.adj x hx v).mpr (.inr (.inl (ord.inj v vp p hp (by omega))))
  have comp : univ \ A = insert x (insert y B) := by
    ext v
    by_cases vx : v = x
    · simp [vx, xa]
    by_cases vy : v = y
    · simp [vy, ya]
    simp [A, Z, B, vx, vy]
  have eq : B = ((univ \ A).erase x).erase y := by
    rw [comp, erase_insert (by simp [xy, out x hx]), erase_insert (out y hy)]
  by_contra no
  have miss : Bip.Missing U t := fun D o e => no ⟨D, o, e⟩
  exact move_front sym loopless ear hx hy xy path xa ya pa front after adj eq miss
    (by rw [comp]) k inj small

end GPInterval.Rank.Pair
