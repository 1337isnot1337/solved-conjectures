import GPComparability

/-!
# A double star in a suffix with no triangles or five-cycles

Use all neighbours of each centre as one side of the double star. The
outer neighbours of one side go first in the order, those of the other
side last. Restoring both sides to a forward transitive set gains at
least two vertices, one from each of two disjoint directed paths.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {x y : V}

/-- Vertices reached by a walk of length two from a given centre. -/
private def AtTwo (U : Arcs V) (x v : V) : Prop := ∃ z, U x z ∧ U z v

private theorem two_separate (sym : ∀ a b, U a b ↔ U b a)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (xy : U x y) (v : V) (h : AtTwo U x v) : ¬ AtTwo U y v := by
  obtain ⟨a, xa, av⟩ := h
  rintro ⟨b, yb, bv⟩
  exact five x y b v a xy yb bv ((sym _ _).mp av) ((sym _ _).mp xa)

private theorem two_independent (sym : ∀ a b, U a b ↔ U b a)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (x u v : V) (uv : U u v) (h : AtTwo U x u) : ¬ AtTwo U x v := by
  obtain ⟨a, xa, au⟩ := h
  rintro ⟨b, xb, bv⟩
  exact five x a u v b xa au uv ((sym _ _).mp bv) ((sym _ _).mp xb)

/-- A vertex outside the two neighbourhoods. -/
private def Outer (U : Arcs V) (x y v : V) : Prop := ¬ U x v ∧ ¬ U y v

/-- Make the neighbours of x sources and the neighbours of y sinks.
Outside the two neighbourhoods preserve the old orientation. -/
private theorem restore_star (sym : ∀ a b, U a b ↔ U b a)
    (tri : ∀ a b c, U a b → U b c → ¬ U c a)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (xy : U x y) (r : V → ℕ)
    (late : ∀ u v, Outer U x y u → Outer U x y v → U u v → AtTwo U x u → r v < r u)
    (early : ∀ u v, Outer U x y u → Outer U x y v → U u v → AtTwo U y u → r u < r v)
    (S T : Finset V) (keep : ∀ v ∈ T, Outer U x y v → v ∈ S)
    (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) :
    ∃ E, Orients U E ∧ TransitiveOn E T := by
  let E : Arcs V := fun u v => U u v ∧ ¬ U y u ∧ ¬ U x v ∧ (U x u ∨ U y v ∨ D u v)
  have sep (v : V) (xv : U x v) (yv : U y v) : False :=
    tri x y v xy yv ((sym _ _).mp xv)
  have src {u v : V} (uv : U u v) (xu : U x u) : E u v :=
    ⟨uv, sep u xu, fun h => tri x u v xu uv ((sym _ _).mp h), .inl xu⟩
  have dst {u v : V} (uv : U u v) (yv : U y v) : E u v :=
    ⟨uv, fun h => tri y u v h uv ((sym _ _).mp yv), fun h => sep v h yv, .inr (.inl yv)⟩
  refine ⟨E, ?_, ?_⟩
  · intro u v
    refine ⟨fun e => e.1, ?_, ?_⟩
    · intro a b
      have d := (a.2.2.2.resolve_left b.2.2.1).resolve_left b.2.1
      exact (o u v).2.1 d ((b.2.2.2.resolve_left a.2.2.1).resolve_left a.2.1)
    · intro uv
      have vu := (sym _ _).mp uv
      by_cases xu : U x u
      · exact .inl (src uv xu)
      by_cases xv : U x v
      · exact .inr (src vu xv)
      by_cases yu : U y u
      · exact .inr (dst vu yu)
      by_cases yv : U y v
      · exact .inl (dst uv yv)
      rcases (o u v).2.2 uv with h | h
      · exact .inl ⟨uv, yu, xv, .inr (.inr h)⟩
      · exact .inr ⟨vu, yv, xu, .inr (.inr h)⟩
  intro u hu v hv w hw first second
  obtain ⟨uv, yu, xv, left⟩ := first
  obtain ⟨vw, yv, xw, right⟩ := second
  have ov : Outer U x y v := ⟨xv, yv⟩
  have sv := keep v hv ov
  have xu : ¬ U x u := by
    intro xu
    have two : AtTwo U x v := ⟨u, xu, uv⟩
    have yw : ¬ U y w := fun h => two_separate sym five xy v two ⟨w, h, (sym _ _).mp vw⟩
    have ow : Outer U x y w := ⟨xw, yw⟩
    have d := (right.resolve_left xv).resolve_left yw
    exact (late v w ov ow vw two).not_ge (fwd v sv w (keep w hw ow) d).le
  have ou : Outer U x y u := ⟨xu, yu⟩
  have su := keep u hu ou
  have d := (left.resolve_left xu).resolve_left yv
  have yw : ¬ U y w := by
    intro yw
    have two : AtTwo U y v := ⟨w, yw, (sym _ _).mp vw⟩
    exact (early v u ov ou ((sym _ _).mp uv) two).not_ge (fwd u su v sv d).le
  have shortcut := tr u su v sv w (keep w hw ⟨xw, yw⟩) d ((right.resolve_left xv).resolve_left yw)
  exact ⟨(o u w).1 shortcut, yu, xw, .inr (.inr shortcut)⟩

/-- Place the outer neighbours of the sinks first and those of the
sources last. In the middle put one leaf from each star, then both
centres, then the remaining leaves. -/
private theorem star_ranks [Fintype V] (sym : ∀ a b, U a b ↔ U b a)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ a b c, U a b → U b c → ¬ U c a)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (xy : U x y) {a b c d : V} (ab : a ≠ b) (ay : a ≠ y) (by' : b ≠ y)
    (xa : U x a) (xb : U x b) (cd : c ≠ d) (cx : c ≠ x) (dx : d ≠ x)
    (yc : U y c) (yd : U y d) :
    ∃ r : V → ℕ, Function.Injective r ∧ r a < r x ∧ r x < r b ∧ r c < r y ∧ r y < r d ∧
      (∀ u v, Outer U x y u → Outer U x y v → U u v → AtTwo U x u → r v < r u) ∧
      (∀ u v, Outer U x y u → Outer U x y v → U u v → AtTwo U y u → r u < r v) := by
  classical
  let k (u : V) : ℕ := if Outer U x y u then
      (if AtTwo U x u then 4 else if AtTwo U y u then 0 else 2)
    else if u = x ∨ u = y then 2 else if u = a ∨ u = c then 1 else 3
  have other {p q : V} (h : U p q) : q ≠ p := by rintro rfl; exact loopless _ h
  have sep {p q : V} (hp : U x p) (hq : U y q) : p ≠ q := by
    rintro rfl
    exact tri _ _ _ xy hq ((sym _ _).mp hp)
  have kx : k x = 2 := by simp [k, Outer, (sym _ _).mp xy]
  have ky : k y = 2 := by simp [k, Outer, xy]
  have ka : k a = 1 := by simp [k, Outer, xa, other xa, ay]
  have kb : k b = 3 := by simp [k, Outer, xb, other xb, by', ab.symm, sep xb yc]
  have kc : k c = 1 := by simp [k, Outer, yc, other yc, cx]
  have kd : k d = 3 := by simp [k, Outer, yd, other yd, dx, cd.symm, (sep xa yd).symm]
  let e := Fintype.equivFin V
  let r : V → ℕ := fun u => k u * Fintype.card V + (e u).val
  have mono (u v : V) (h : k u < k v) : r u < r v := by
    have step := Nat.mul_le_mul_right (Fintype.card V) (show (k u).succ ≤ k v from h)
    rw [Nat.succ_mul] at step
    have := (e u).isLt
    unfold r
    omega
  refine ⟨r, ?_, mono a x (by omega), mono x b (by omega), mono c y (by omega),
    mono y d (by omega), ?_, ?_⟩
  · intro u v eq
    have same : k u = k v := by
      rcases lt_trichotomy (k u) (k v) with h | h | h
      · exact ((mono u v h).ne eq).elim
      · exact h
      · exact ((mono v u h).ne eq.symm).elim
    unfold r at eq
    rw [same] at eq
    exact e.injective (Fin.ext (Nat.add_left_cancel eq))
  · intro u v ou ov uv two
    apply mono
    have nv := two_independent sym five x u v uv two
    simp only [k, ou, ov, two, nv, ite_true, ite_false]
    split <;> decide
  · intro u v ou ov uv two
    apply mono
    have nx : ¬ AtTwo U x u := fun h => two_separate sym five xy u h two
    have nv := two_independent sym five y u v uv two
    simp only [k, ou, ov, two, nx, nv, ite_true, ite_false]
    split <;> decide

/-- An increasing induced three-vertex path forces an omission from
every forward transitive set. -/
private theorem star_omission [DecidableEq V] (sym : ∀ a b, U a b ↔ U b a)
    (tri : ∀ a b c, U a b → U b c → ¬ U c a)
    {r : V → ℕ} {S : Finset V} (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v)
    {u v w : V} (vu : U v u) (vw : U v w) (lt : r u < r v) (gt : r v < r w) :
    ∃ z ∈ ({u,v,w} : Finset V), z ∉ S := by
  apply not_subset.mp
  intro sub
  simp only [insert_subset_iff, singleton_subset_iff] at sub
  obtain ⟨hu, hv, hw⟩ := sub
  have uv := ((o u v).2.2 ((sym _ _).mp vu)).resolve_right
    (fun h => lt.not_ge (fwd v hv u hu h).le)
  have e := ((o v w).2.2 vw).resolve_right (fun h => gt.not_ge (fwd w hw v hv h).le)
  exact tri _ _ _ vu ((o u w).1 (tr u hu v hv w hw uv e)) ((sym _ _).mp vw)

private theorem star_capacity {T H : Finset V} (sub : T ⊆ H)
    (o : Orients U D) (tr : TransitiveOn D T) : T.card ≤ cap U H := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr⟩)

/-- If two adjacent vertices each have at least two further neighbours
inside H, the capacity of H occurs as a score whenever its complement
has a spanning path. -/
theorem double_star {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {H : Finset V}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (path : HasPath U (univ \ H)) {x y : V} (hx : x ∈ H) (hy : y ∈ H) (xy : U x y)
    (dx : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ U x a ∧ U x b)
    (dy : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ U y a ∧ U y b) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  classical
  obtain ⟨a, ha, b, hb, ab, ay, by', xa, xb⟩ := dx
  obtain ⟨c, hc, d, hd, cd, cx, dx, yc, yd⟩ := dy
  obtain ⟨r, inj, ax, bx, cy, dy, late, early⟩ :=
    star_ranks sym loopless tri five xy ab ay by' xa xb cd cx dx yc yd
  obtain ⟨rank, order⟩ := path
  obtain ⟨E, R, st, _, _, size, gen⟩ := initial U sym loopless H order
  have high : cap U H ≤ score E := size ▸ score_bound E R gen
  by_contra miss
  obtain ⟨S, sub, D, o, tr, fwd, large⟩ := selected_order U sym H r (fun _ _ _ _ h => inj h)
    st high (fun G og eq => miss ⟨G, og, eq⟩)
  let F := H.filter fun v => U x v ∨ U y v
  have yx := (sym _ _).mp xy
  have left : ({a,x,b} : Finset V) ⊆ F := by
    simp [F, insert_subset_iff, ha, hx, hb, xa, yx, xb]
  have right : ({c,y,d} : Finset V) ⊆ F := by
    simp [F, insert_subset_iff, hc, hy, hd, yc, xy, yd]
  obtain ⟨p, hp, ps⟩ := star_omission sym tri o tr fwd xa xb ax bx
  obtain ⟨q, hq, qs⟩ := star_omission sym tri o tr fwd yc yd cy dy
  have pq : p ≠ q := by
    have ne : x ≠ y := by rintro rfl; exact loopless _ xy
    have sep {u v : V} (xu : U x u) (yv : U y v) : u ≠ v := by
      rintro rfl
      exact tri _ _ _ xy yv ((sym _ _).mp xu)
    rintro rfl
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl
    · simp [sep xa yc, ay, sep xa yd] at hq
    · simp [cx.symm, ne, dx.symm] at hq
    · simp [sep xb yc, by', sep xb yd] at hq
  have extra : 1 < (F \ S).card :=
    one_lt_card.mpr ⟨p, mem_sdiff.mpr ⟨left hp, ps⟩, q, mem_sdiff.mpr ⟨right hq, qs⟩, pq⟩
  have keep (v) (hv : v ∈ S ∪ F) (out : Outer U x y v) : v ∈ S := by
    rcases mem_union.mp hv with h | h
    · exact h
    exact ((mem_filter.mp h).2.elim out.1 out.2).elim
  obtain ⟨G, og, trans⟩ := restore_star sym tri five xy r late early S (S ∪ F) keep o tr fwd
  have upper : (S ∪ F).card ≤ cap U H :=
    star_capacity (union_subset sub (filter_subset _ _)) og trans
  have diff := card_sdiff_add_card_inter F S
  have both := card_union_add_card_inter S F
  rw [inter_comm] at diff
  omega

end GPInterval.Rank
