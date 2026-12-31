import GPSingleRotate

/-!
# The exceptional complete bipartite graph

Orient each edge towards the smaller rank. The lowest two ranks cannot
reach the contact. Each four vertices contain a directed two-edge path
with no shortcut.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {A : Finset V}
    {z b : V} {r : V → ℕ}

theorem SingleGap.small (h : SingleGap U A z b) (ord : PathOrder U A r)
    (size : A.card = 5) (rz : r z = 3)
    (cross : ∀ x ∈ A, ∀ y ∈ A, U x y ↔ ((r x = 1 ∨ r x = 3) ↔ ¬ (r y = 1 ∨ r y = 3))) :
    False := by
  obtain ⟨L,hL,rL⟩ := ord.onto 0 (by omega)
  obtain ⟨w,hw,rw⟩ := ord.onto 1 (by omega)
  obtain ⟨u,hu,ru⟩ := ord.onto 2 (by omega)
  obtain ⟨R,hR,rR⟩ := ord.onto 4 (by omega)
  obtain ⟨D,o,dec,_⟩ := key_order h.sym h.loopless r
  apply h.gap
  refine single_closed o ?_ h.out (fun v => r v ≤ 1) ?_
    (fun v _ y _ le e => (dec v y e).trans le) hL hw (by omega) (by omega)
    (ne_of_apply_ne r (by omega))
  · have ornt : Orients (restricted U A) (restricted D A) := by
      intro x y
      exact ⟨fun e => ⟨(o _ _).1 e.1,e.2⟩,fun e f => (o _ _).2.1 e.1 f.1,
        fun e => ((o _ _).2.2 e.1).imp (fun a => ⟨a,e.2⟩) (fun a => ⟨a,e.2.symm⟩)⟩
    have arc {x y} (hx : x ∈ A) (hy : y ∈ A) (lt : r y < r x)
        (diff : (r x = 1 ∨ r x = 3) ↔ ¬ (r y = 1 ∨ r y = 3)) : restricted D A x y := by
      have e := (cross _ hx _ hy).mpr diff
      exact ⟨((o _ _).2.2 e).resolve_right (fun a => lt.not_ge (dec _ _ a)),hx,hy⟩
    have Rz := arc hR h.hz (by omega) (by simp [rR,rz])
    have zu := arc h.hz hu (by omega) (by simp [rz,ru])
    have uw := arc hu hw (by omega) (by simp [ru,rw])
    have wL := arc hw hL (by omega) (by simp [rw,rL])
    have Rw := arc hR hw (by omega) (by simp [rR,rw])
    obtain ⟨S,sub,g,eq⟩ := scoreOn_max D A
    have tr := general_transitive ornt g
    by_contra! big
    have one : (A \ S).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card sub
      omega
    have add {x y} (hx : x ∈ A) (hy : y ∈ A) (ne : r x ≠ r y) (miss : x ∉ S) : y ∈ S := by
      by_contra bad
      exact ne (congrArg r (card_le_one_iff.mp one
        (mem_sdiff.mpr ⟨hx,miss⟩) (mem_sdiff.mpr ⟨hy,bad⟩)))
    have forbid {x y v} (xy : restricted D A x y) (yv : restricted D A y v)
        (nx : ¬ U x v) (xs : x ∈ S) (ys : y ∈ S) (vs : v ∈ S) : False :=
      nx ((o _ _).1 (tr x xs y ys v vs xy yv).1)
    have a := forbid Rz zu (by simp [cross _ hR _ hu,rR,ru])
    have b' := forbid zu uw (by simp [cross _ h.hz _ hw,rz,rw])
    have c := forbid uw wL (by simp [cross _ hu _ hL,ru,rL])
    have d := forbid Rw wL (by simp [cross _ hR _ hL,rR,rL])
    by_cases us : u ∈ S
    · by_cases ws : w ∈ S
      · by_cases zs : z ∈ S
        · exact b' zs us ws
        exact c us ws (add h.hz hL (by omega) zs)
      exact a (add hw hR (by omega) ws) (add hw h.hz (by omega) ws) us
    exact d (add hu hR (by omega) us) (add hu hw (by omega) us) (add hu hL (by omega) us)
  intro x hx low edge
  rw [h.only _ hx edge] at low
  omega

end GPInterval.Rank.Pair.Top

/-!
# A penultimate contact

Rotating the suffix at a chord of the last vertex forces the other
end of the chord to be exactly three steps earlier. The same rotation
exchanges two vertices with identical neighbours. A final prefix
rotation then leaves only the five-vertex case.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {A : Finset V} {r : V → ℕ}
    {z b L R u w x : V}

/-- A chord from rank i to the last vertex moves z to rank i + 2.
This is too late for the second position, so it must again be penultimate. -/
private theorem SingleGap.chord_rank [Fintype V] (h : SingleGap U A z b) (ord : PathOrder U A r)
    (pen : r z + 2 = A.card) (hR : R ∈ A) (rR : r R + 1 = A.card)
    (hx : x ∈ A) (edge : U x R) : x = z ∨ r x + 4 = A.card := by
  by_cases eq : x = z
  · exact .inl eq
  have xz : r x ≠ r z := fun e => eq (ord.inj _ hx _ h.hz e)
  have xr : r x ≠ r R := fun e => h.loopless R (ord.inj _ hx _ hR e ▸ edge)
  have := ord.lt x hx
  have pos := h.extreme (suffix_rotate h.sym ord hx hR rR edge)
  rw [ite_eq_right (show ¬ r z ≤ r x by omega)] at pos
  exact .inr (by omega)

private theorem SingleGap.outer_neighbors [Fintype V] (h : SingleGap U A z b)
    (ord : PathOrder U A r)
    (pen : r z + 2 = A.card) (hR : R ∈ A) (rR : r R + 1 = A.card)
    (hw : w ∈ A) (rw : r w + 4 = A.card) :
    ∀ y ∈ A, U R y → y = z ∨ y = w := by
  intro y hy edge
  rcases h.chord_rank ord pen hR rR hy ((h.sym _ _).mp edge) with e | e
  · exact .inl e
  exact .inr (ord.inj _ hy _ hw (by omega))

/-- In the order L,w,u,z,R the three even ranks have exactly the
two odd ranks as their neighbours. -/
private theorem SingleGap.outer_shape (h : SingleGap U A z b) (ord : PathOrder U A r)
    (size : A.card = 5) (hL : L ∈ A) (rL : r L = 0) (hw : w ∈ A) (rw : r w = 1)
    (hu : u ∈ A) (ru : r u = 2) (rz : r z = 3) (hR : R ∈ A) (rR : r R = 4)
    (nu : ∀ y ∈ A, U u y → y = z ∨ y = w) (nr : ∀ y ∈ A, U R y → y = z ∨ y = w)
    (nz : ∀ y ∈ A, U y z → y = L ∨ y = u ∨ y = R) (wr : U w R) (lz : U L z) :
    ∀ x ∈ A, ∀ y ∈ A, U x y ↔ ((r x = 1 ∨ r x = 3) ↔ ¬ (r y = 1 ∨ r y = 3)) := by
  have lw := ord.next _ hL _ hw (by omega)
  have wu := ord.next _ hw _ hu (by omega)
  have uz := ord.next _ hu _ h.hz (by omega)
  have zr := ord.next _ h.hz _ hR (by omega)
  have ul : ¬ U u L := by
    intro e
    rcases nu L hL e with rfl | rfl <;> omega
  have rl : ¬ U R L := by
    intro e
    rcases nr L hL e with rfl | rfl <;> omega
  have ru' : ¬ U R u := by
    intro e
    rcases nr u hu e with rfl | rfl <;> omega
  have wz : ¬ U w z := by
    intro e
    rcases nz w hw e with rfl | rfl | rfl <;> omega
  have casesV (v) (hv : v ∈ A) : v = L ∨ v = w ∨ v = u ∨ v = z ∨ v = R := by
    have := ord.lt v hv
    have ranks : r v = r L ∨ r v = r w ∨ r v = r u ∨ r v = r z ∨ r v = r R := by omega
    exact ranks.imp (ord.inj _ hv _ hL) (Or.imp (ord.inj _ hv _ hw)
      (Or.imp (ord.inj _ hv _ hu) (Or.imp (ord.inj _ hv _ h.hz) (ord.inj _ hv _ hR))))
  intro x hx y hy
  rcases casesV x hx with a | a | a | a | a <;>
    rcases casesV y hy with c | c | c | c | c <;>
    rw [a,c] <;>
    simp [rL,rw,ru,rz,rR,h.loopless,lw,wu,uz,zr,wr,lz,ul,rl,ru',wz,
      h.sym w L,h.sym u w,h.sym z u,h.sym R z,h.sym R w,h.sym z L,
      h.sym L u,h.sym L R,h.sym u R,h.sym z w]

variable [Fintype V]

/-- A penultimate contact cannot support a gap when every Hamilton
order puts the contact second or penultimate. -/
theorem SingleGap.outer (h : SingleGap U A z b) (ord : PathOrder U A r)
    (pen : r z + 2 = A.card) : False := by
  have := h.size
  obtain ⟨L,hL,rL⟩ := ord.onto 0 (by omega)
  obtain ⟨R,hR,last⟩ := ord.onto (A.card - 1) (by omega)
  have rR : r R + 1 = A.card := by omega
  obtain ⟨w,hw,wr,skip,inside⟩ := h.chord (turn_segment h.sym ord) hR (by omega)
  have rw := (h.chord_rank ord pen hR rR hw wr).resolve_left (ne_of_apply_ne r (by omega))
  have size : 5 ≤ A.card := by omega
  obtain ⟨u,hu,pos⟩ := ord.onto (A.card - 3) (by omega)
  have ru : r u + 3 = A.card := by omega
  have nr := h.outer_neighbors ord pen hR rR hw rw
  -- The final segment w,u,z,R becomes w,R,z,u.
  have turn := suffix_rotate h.sym ord hw hR rR wr
  have nu := h.outer_neighbors turn (by split <;> omega) hu (by split <;> omega) hw
    (by split <;> omega)
  obtain ⟨lz,nz⟩ := h.penultimate ord hL rL hR rR pen hu ru hw rw size nu wr
  -- The new order starts u,w and still ends in z,R. Hence w has rank one.
  have back := prefix_rotate h.sym ord hL h.hz rL lz
  have bound := (h.chord_rank back (by split <;> omega) hR (by split <;> omega) hw wr).resolve_left
    (ne_of_apply_ne r (by omega))
  have five : A.card = 5 := by split at bound <;> omega
  exact h.small ord five (by omega) (h.outer_shape ord five hL rL hw (by omega) hu (by omega)
    (by omega) hR (by omega) nu nr nz wr lz)

end GPInterval.Rank.Pair.Top
