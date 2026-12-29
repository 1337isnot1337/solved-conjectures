import GPCycleSplits

/-! # Opposite tags at a single position

When every representative is unmarked, each copy has the transit
direction given by its mark. Two distinct copies of one tag therefore
have a shortest path through any copy of the opposite tag.
-/

namespace GPInterval.Copies.Cycle
open Two
variable {V : Type*} {m : ℕ} [DecidableEq V] (C : Cycle V m)

private theorem tag_transit (R : Finset V) (ready : C.Ready R) (x : V) :
    C.Transit (C.markArc R) x (!(C.tag R x).2) := by
  have hm := C.hm
  have hx := C.lt x
  have hl : prev m (C.pos x) < m := by unfold prev; split <;> omega
  have hr : post m (C.pos x) < m := by unfold post; split <;> omega
  have l : C.cyclic (C.rep (prev m (C.pos x))) x := by
    rw [cyclic, C.at_rep _ hl]
    unfold Next prev
    split <;> omega
  have r : C.cyclic x (C.rep (post m (C.pos x))) := by
    rw [cyclic, C.at_rep _ hr]
    unfold Next post
    split <;> omega
  by_cases h : x ∈ R
  · simp only [Transit, tag, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨.inr ⟨.inr h, r⟩, .inr ⟨.inl h, l⟩⟩
  simp only [Transit, tag, decide_eq_false h, Bool.not_false, ↓reduceIte]
  exact ⟨.inl ⟨ready _ hl, h, l⟩, .inl ⟨h, ready _ hr, r⟩⟩

/-- A repeated tag excludes the opposite tag at that position from a
general position set. -/
theorem opposite_between (R : Finset V) (ready : C.Ready R) {x y z : V}
    (ne : x ≠ z) (same : C.tag R x = C.tag R z) (pos : C.pos x = C.pos y)
    (opp : C.tag R x ≠ C.tag R y) : Between (C.markArc R) x y z := by
  have bit : (C.tag R y).2 = !(C.tag R x).2 := by
    have diff : (C.tag R x).2 ≠ (C.tag R y).2 := fun e => opp (Prod.ext pos e)
    revert diff
    cases (C.tag R x).2 <;> cases (C.tag R y).2 <;> decide
  refine C.four_between (C.mark_orients R) pos (congrArg Prod.fst same) ne
    (C.tag_transit R ready x) ?_ ?_
  · rw [← bit]
    exact C.tag_transit R ready y
  rw [same]
  exact C.tag_transit R ready z

end GPInterval.Copies.Cycle

/-! # A full lap between copies at an ordinary position -/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V} {x y z : V}

/-- The gap from x counts a return to its position as a full lap.
Away from x it can increase by at most one on any step. At the cut
it suffices to forbid a backward step into the starting position. -/
private theorem lap_step {u v : V} (adj : C.graph u v)
    (enter : C.pos v = C.pos x → C.cyclic u v) :
    C.gap x v ≤ C.gap x u + 1 := by
  have := C.lt x
  have := C.lt u
  have := C.lt v
  have := C.hm
  unfold graph Next at adj
  unfold cyclic Next at enter
  unfold gap
  split_ifs <;> omega

private theorem lap_bound (adj : ∀ u v, D u v → C.graph u v)
    (enter : ∀ u v, D u v → C.pos v = C.pos x → C.cyclic u v)
    {u v : V} {n : ℕ} (w : Walk D n u v) :
    C.gap x v ≤ C.gap x u + n := by
  induction n generalizing u with
  | zero => rw [show u = v from w, Nat.add_zero]
  | succ n ih =>
    obtain ⟨a, ua, av⟩ := w
    have := C.lap_step (adj u a ua) (enter u a ua)
    have := ih av
    omega

private theorem lap_min (adj : ∀ u v, D u v → C.graph u v)
    (enter : ∀ u v, D u v → C.pos v = C.pos x → C.cyclic u v)
    (leave : ∀ u, D x u → C.cyclic x u)
    (same : C.pos x = C.pos y) (ne : x ≠ y) {n : ℕ} (w : Walk D n x y) :
    m ≤ n := by
  cases n with
  | zero => exact (ne w).elim
  | succ n =>
    obtain ⟨u, xu, uy⟩ := w
    have low := C.lap_bound adj enter uy
    have first := leave u xu
    have := C.lt x
    unfold cyclic Next at first
    unfold gap at low
    split_ifs at low <;> omega

/-- Replace each reversed copy on a clockwise route by the forward
representative at the same position, keeping both endpoints fixed. -/
theorem forward_walk {R : Finset V} (ready : C.Ready R)
    (hx : x ∉ R) (hy : y ∉ R) (xy : x ≠ y) :
    Walk (C.markArc R) (C.gap x y) x y := by
  classical
  let f (u : V) := if u ∈ R then C.rep (C.pos u) else u
  have fw (u) : f u ∉ R := by
    unfold f
    split
    · exact ready _ (C.lt u)
    · assumption
  have same (u) : C.pos (f u) = C.pos u := by
    unfold f
    split
    · exact C.at_rep _ (C.lt u)
    · rfl
  have lift {n : ℕ} {u : V} (w : Walk C.cyclic n u y) :
      Walk (C.markArc R) n (f u) (f y) := by
    induction n generalizing u with
    | zero => exact congrArg f (show u = y from w)
    | succ n ih =>
      obtain ⟨v, uv, vy⟩ := w
      refine ⟨f v, .inl ⟨fw u, fw v, ?_⟩, ih vy⟩
      rwa [cyclic, same u, same v]
  simpa [f, hx, hy] using lift (C.cyclic_geo x y xy).1

private theorem lap_neighbor {R : Finset V} (ready : C.Ready R)
    (big : ¬ C.Single (C.pos x)) {v : V} (adj : C.graph x v) : v ∉ R := by
  have single : C.Single (C.pos v) := by
    rcases adj with h | h
    · exact (C.sparse _ (C.lt x) _ (C.lt v) h).resolve_left big
    · exact (C.sparse _ (C.lt v) _ (C.lt x) h).resolve_right big
  exact fun hv => ready _ (C.lt v) ((single v rfl) ▸ hv)

/-- A shortest walk between two copies at a position without reversals
can pass through any prescribed forward vertex at a different position. -/
theorem lap_between {R : Finset V} (ready : C.Ready R) (plain : ¬ C.Marked R (C.pos x))
    (same : C.pos x = C.pos z) (other : C.pos x ≠ C.pos y) (ne : x ≠ z) (hy : y ∉ R) :
    Between (C.markArc R) x y z := by
  have big : ¬ C.Single (C.pos x) :=
    fun one => ne ((one x rfl).trans (one z same.symm).symm)
  have hx : x ∉ R := fun h => plain ⟨x, h, rfl⟩
  have hz : z ∉ R := fun h => plain ⟨z, h, same.symm⟩
  have adj (u v) (arc : C.markArc R u v) : C.graph u v :=
    arc.imp (fun h => h.2.2) (fun h => h.2)
  have enter (u v) (arc : C.markArc R u v) (eq : C.pos v = C.pos x) : C.cyclic u v := by
    have edge : C.graph x u := by
      rw [graph, ← eq]
      exact (C.sym u v).mp (adj _ _ arc)
    exact (arc.resolve_right (fun h => h.1.elim (C.lap_neighbor ready big edge)
      (fun hv => plain ⟨v, hv, eq⟩))).2.2
  have leave (u) (arc : C.markArc R x u) : C.cyclic x u :=
    (arc.resolve_right fun h => h.1.elim hx (C.lap_neighbor ready big (adj _ _ arc))).2.2
  have total : C.gap x y + C.gap y z = m := by
    have := C.lt x
    have := C.lt y
    unfold gap
    split_ifs <;> omega
  have yz : y ≠ z := ne_of_apply_ne C.pos (fun eq => other (same.trans eq.symm))
  exact ⟨_, _, C.forward_walk ready hx hy (ne_of_apply_ne C.pos other),
    C.forward_walk ready hy hz yz,
    fun _ lt w => (C.lap_min adj enter leave same ne w).not_gt (lt.trans_eq total)⟩

theorem lap (R : Finset V) {i : ℕ} (only : C.Only R i) {x y z : V}
    (same : C.pos x = C.pos z) (other : C.pos x ≠ C.pos y) (ne : x ≠ z)
    (untouched : C.pos x ≠ i) (forward : y ∉ R) :
    Between (C.markArc R) x y z :=
  C.lap_between only.1 (fun ⟨u, hu, eq⟩ => untouched (eq.symm.trans (only.2.2 u hu)))
    same other ne forward

end GPInterval.Copies.Cycle

/-! # Counting selected vertices in one or two split positions

Once a general position set has more than two members, one of its
two possible types repeats. Separate that position from the others.
Every remaining member has the same type as every other remaining
member. This lets us count the two parts independently.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m i j k : ℕ} [DecidableEq V] (C : Cycle V m) {R S : Finset V}

private theorem sign_of_tag {x y : V} (eq : C.tag R x = C.tag R y) : x ∈ R ↔ y ∈ R := by
  simpa [tag] using congrArg Prod.snd eq

/-- At the position of a repeated type all selected copies have
the same direction. An opposite copy would lie between the repeats. -/
private theorem repeated (ready : C.Ready R) (gen : General (C.markArc R) S)
    (few : (S.image (C.tag R)).card ≤ 2) (many : 2 < S.card) :
    ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ C.pos x = C.pos z ∧
      ∀ y ∈ S, C.pos y = C.pos x → (y ∈ R ↔ x ∈ R) := by
  have pair : ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ C.tag R x = C.tag R z := by
    by_contra no
    have inj : Set.InjOn (C.tag R) ↑S :=
      fun x hx z hz eq => by_contra fun ne => no ⟨x, hx, z, hz, ne, eq⟩
    rw [card_image_of_injOn inj] at few
    exact many.not_ge few
  obtain ⟨x, hx, z, hz, ne, eq⟩ := pair
  refine ⟨x, hx, z, hz, ne, congrArg Prod.fst eq, ?_⟩
  intro y hy pos
  apply C.sign_of_tag
  by_contra diff
  have yz : y ≠ z := fun e => diff ((congrArg (C.tag R) e).trans eq.symm)
  exact gen x hx y hy z hz (ne_of_apply_ne (C.tag R) (Ne.symm diff)) yz ne
    (C.opposite_between R ready ne eq pos.symm (Ne.symm diff))

variable [Fintype V]

private theorem other_tag {x y z : V} (few : (S.image (C.tag R)).card ≤ 2)
    (hx : x ∈ S) (hy : y ∈ S \ C.fiber (C.pos x)) (hz : z ∈ S \ C.fiber (C.pos x)) :
    C.tag R y = C.tag R z := by
  have ne {v} (hv : v ∈ S \ C.fiber (C.pos x)) : C.tag R x ≠ C.tag R v :=
    fun eq => (mem_sdiff.mp hv).2 (C.mem_fiber.mpr (congrArg Prod.fst eq.symm))
  by_contra yz
  exact few.not_gt (two_lt_card_iff.mpr ⟨_, _, _, mem_image_of_mem _ hx,
    mem_image_of_mem _ (mem_sdiff.mp hy).1, mem_image_of_mem _ (mem_sdiff.mp hz).1,
    ne hy, ne hz, yz⟩)

omit [DecidableEq V] in
private theorem other_size (top : C.Top i j k) {v : V} (ne : C.pos v ≠ i) :
    (C.fiber (C.pos v)).card ≤ C.size j := by
  by_cases eq : C.pos v = j
  · rw [eq]
    exact le_rfl
  exact (top.rest _ (C.lt v) ne eq).trans top.b

omit [Fintype V] in
/-- A repeated ordinary position rules out every forward selection
elsewhere, by a full lap through that selection. -/
private theorem reverse_only (only : C.Only R i) (gen : General (C.markArc R) S)
    {x z y : V} (hx : x ∈ S) (hz : z ∈ S) (ne : x ≠ z) (same : C.pos x = C.pos z)
    (untouched : C.pos x ≠ i) (hy : y ∈ S) (other : C.pos y ≠ C.pos x) : y ∈ R := by
  by_contra forward
  have yz : y ≠ z := ne_of_apply_ne C.pos (fun e => other (e.trans same.symm))
  exact gen x hx y hy z hz (ne_of_apply_ne C.pos other.symm) yz ne
    (C.lap R only same other.symm ne untouched forward)

omit [DecidableEq V] in
/-- With one split, a repeated reverse type leaves room for one
ordinary position. A repeated forward type at the split position
leaves room for at most one ordinary vertex. -/
theorem one_upper (top : C.Top i j k) (R : Finset V) (only : C.Only R i) :
    score (C.markArc R) ≤ max (C.size i - R.card + 1) (R.card + C.size j) := by
  classical
  obtain ⟨S, gen, size_eq⟩ := score_max (C.markArc R)
  rw [← size_eq]
  have few := C.one_tags R only S gen
  by_cases many : 2 < S.card
  · obtain ⟨x, hx, z, hz, xz, eq, uniform⟩ := C.repeated only.1 gen few many
    have sum := card_inter_add_card_sdiff S (C.fiber (C.pos x))
    have off {y : V} (hy : y ∈ S \ C.fiber (C.pos x)) : C.pos y ≠ C.pos x :=
      fun e => (mem_sdiff.mp hy).2 (C.mem_fiber.mpr e)
    by_cases xi : C.pos x = i
    · have away {y : V} (hy : y ∈ S \ C.fiber (C.pos x)) : C.pos y ≠ i :=
        fun e => off hy (e.trans xi.symm)
      by_cases xr : x ∈ R
      · have a : (S ∩ C.fiber (C.pos x)).card ≤ R.card := by
          apply card_le_card
          intro u hu
          obtain ⟨us, up⟩ := mem_inter.mp hu
          exact (uniform u us (C.mem_fiber.mp up)).mpr xr
        have b : (S \ C.fiber (C.pos x)).card ≤ C.size j := by
          by_cases empty : S \ C.fiber (C.pos x) = ∅
          · simp [empty]
          obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr empty
          apply le_trans _ (C.other_size top (away hv))
          apply card_le_card
          intro u hu
          exact C.mem_fiber.mpr (congrArg Prod.fst (C.other_tag few hx hu hv))
        omega
      have a : S ∩ C.fiber (C.pos x) ⊆ C.fiber i \ R := by
        intro u hu
        obtain ⟨us, up⟩ := mem_inter.mp hu
        exact mem_sdiff.mpr ⟨xi ▸ up, mt (uniform u us (C.mem_fiber.mp up)).mp xr⟩
      have count := card_le_card a
      have sub : R ⊆ C.fiber i := fun u hu => C.mem_fiber.mpr (only.2.2 u hu)
      rw [card_sdiff_of_subset sub] at count
      have b : (S \ C.fiber (C.pos x)).card ≤ 1 := by
        refine card_le_one.mpr fun y hy w hw => by_contra fun ne => ?_
        have yw : C.pos y = C.pos w := congrArg Prod.fst (C.other_tag few hx hy hw)
        exact xr (C.reverse_only only gen (mem_sdiff.mp hy).1 (mem_sdiff.mp hw).1 ne yw
          (away hy) hx (off hy).symm)
      unfold size
      omega
    have a : (S ∩ C.fiber (C.pos x)).card ≤ C.size j :=
      (card_le_card inter_subset_right).trans (C.other_size top xi)
    have b : S \ C.fiber (C.pos x) ⊆ R := fun y hy =>
      C.reverse_only only gen hx hz xz eq xi (mem_sdiff.mp hy).1 (off hy)
    have := card_le_card b
    omega
  have rpos : 0 < R.card := card_pos.mpr (by
    obtain ⟨x, hx, _⟩ := only.2.1
    exact ⟨x, hx⟩)
  have jpos : 0 < C.size j := card_pos.mpr ⟨_, C.mem_fiber.mpr (C.at_rep j top.hj)⟩
  omega

/-- In a balanced position, either direction accounts for at most half. -/
private theorem half_count {T : Finset V} (even : C.size i % 2 = 0)
    (half : (R.filter (fun v => C.pos v = i)).card = C.size i / 2)
    (sub : T ⊆ C.fiber i) (same : ∀ x ∈ T, ∀ y ∈ T, x ∈ R ↔ y ∈ R) :
    T.card ≤ C.size i / 2 := by
  have eq : R.filter (fun v => C.pos v = i) = C.fiber i ∩ R := by
    ext v
    simp [and_comm]
  rw [eq] at half
  by_cases hit : ∃ x ∈ T, x ∈ R
  · obtain ⟨x, hx, xr⟩ := hit
    have a : T ⊆ C.fiber i ∩ R := fun y hy =>
      mem_inter.mpr ⟨sub hy, (same x hx y hy).mp xr⟩
    exact (card_le_card a).trans_eq half
  have a : T ⊆ C.fiber i \ R := fun y hy =>
    mem_sdiff.mpr ⟨sub hy, fun yr => hit ⟨y, hy, yr⟩⟩
  have := card_le_card a
  have := card_inter_add_card_sdiff (C.fiber i) R
  unfold size at *
  omega

private theorem single_type_bound (top : C.Top i j k) (sp : C.Special i j k)
    (hi : (R.filter (fun v => C.pos v = i)).card = C.size i / 2)
    (hj : (R.filter (fun v => C.pos v = j)).card = C.size j / 2)
    {T : Finset V} {u : ℕ} (hu : u < m) (sub : T ⊆ C.fiber u)
    (same : ∀ x ∈ T, ∀ y ∈ T, x ∈ R ↔ y ∈ R) :
    T.card ≤ C.size i / 2 ∧ (u ≠ i → T.card ≤ C.size j / 2) := by
  obtain ⟨lt, ei, ej, small, _⟩ := sp
  by_cases ui : u = i
  · subst u
    exact ⟨C.half_count ei hi sub same, fun h => (h rfl).elim⟩
  by_cases uj : u = j
  · subst u
    have := C.half_count ej hj sub same
    omega
  have bound : T.card ≤ C.size k := (card_le_card sub).trans (top.rest u hu ui uj)
  omega

omit [DecidableEq V] in
/-- Two balanced splits give at most half the sum of the two largest
sizes, since all ordinary positions fit within the smaller half. -/
theorem two_upper (top : C.Top i j k) (sp : C.Special i j k)
    (R : Finset V) (both : C.Both R i j)
    (hi : (R.filter (fun v => C.pos v = i)).card = C.size i / 2)
    (hj : (R.filter (fun v => C.pos v = j)).card = C.size j / 2) :
    score (C.markArc R) ≤ (C.size i + C.size j)/2 := by
  classical
  obtain ⟨S, gen, size_eq⟩ := score_max (C.markArc R)
  rw [← size_eq]
  have few := C.two_tags R both S gen
  by_cases many : 2 < S.card
  · obtain ⟨x, hx, _, _, _, _, same⟩ := C.repeated both.1 gen few many
    have uniform (u : V) (hu : u ∈ S ∩ C.fiber (C.pos x)) : u ∈ R ↔ x ∈ R :=
      same u (mem_inter.mp hu).1 (C.mem_fiber.mp (mem_inter.mp hu).2)
    have sum := card_inter_add_card_sdiff S (C.fiber (C.pos x))
    have first := C.single_type_bound top sp hi hj (T := S ∩ C.fiber (C.pos x))
      (C.lt x) inter_subset_right
      (fun u hu v hv => (uniform u hu).trans (uniform v hv).symm)
    by_cases empty : S \ C.fiber (C.pos x) = ∅
    · rw [empty, card_empty] at sum
      omega
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr empty
    have sub : S \ C.fiber (C.pos x) ⊆ C.fiber (C.pos y) :=
      fun u hu => C.mem_fiber.mpr (congrArg Prod.fst (C.other_tag few hx hu hy))
    have second := C.single_type_bound top sp hi hj (C.lt y) sub
      (fun u hu v hv => C.sign_of_tag (C.other_tag few hx hu hv))
    have yx : C.pos y ≠ C.pos x := fun h => (mem_sdiff.mp hy).2 (C.mem_fiber.mpr h)
    omega
  have jpos : 0 < C.size j := card_pos.mpr ⟨_, C.mem_fiber.mpr (C.at_rep j top.hj)⟩
  obtain ⟨lt, _, ej, _⟩ := sp
  omega

end GPInterval.Copies.Cycle

/-!
# Choosing how many copies to reverse

When the largest two positions tie, use the cyclic orientation. For a
unique largest position of size M and second size L, reversing
floor((M + 1 - L)/2) copies balances the two one-position bounds.
In the exceptional case, halve the two largest positions separately.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} [Fintype V] (C : Cycle V m)
    {i j k q : ℕ}

/-- Leave the chosen representative untouched and reverse q other copies. -/
private theorem select_at (hi : i < m) (pos : 0 < q) (lt : q < C.size i) :
    ∃ R, C.Only R i ∧ R.card = q := by
  classical
  have cut : q ≤ ((C.fiber i).erase (C.rep i)).card := by
    rw [card_erase_of_mem (C.mem_fiber.mpr (C.at_rep i hi))]
    unfold size at lt
    omega
  obtain ⟨R,rs,count⟩ := exists_subset_card_eq cut
  have all (x) (hx : x ∈ R) : C.pos x = i := C.mem_fiber.mp (mem_of_mem_erase (rs hx))
  obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_eq count.symm)
  refine ⟨R,⟨?_,⟨x,hx,all x hx⟩,all⟩,count⟩
  intro j hj mem
  have ji := (C.at_rep j hj).symm.trans (all _ mem)
  exact (mem_erase.mp (rs mem)).1 (congrArg C.rep ji)

/-- The two halves can be chosen independently, since their positions differ. -/
private theorem half_weights (top : C.Top i j k) (sp : C.Special i j k) :
    ∃ R, C.Both R i j ∧ (R.filter (fun v => C.pos v = i)).card = C.size i / 2 ∧
      (R.filter (fun v => C.pos v = j)).card = C.size j / 2 := by
  classical
  obtain ⟨lt,ei,ej,_,ok⟩ := sp
  have pos : 0 < C.size j := card_pos.mpr ⟨_,C.mem_fiber.mpr (C.at_rep j top.hj)⟩
  obtain ⟨A,⟨ra,⟨a,ha,pa⟩,ai⟩,ca⟩ := C.select_at top.hi
    (q := C.size i/2) (by omega) (by omega)
  obtain ⟨B,⟨rb,⟨b,hb,pb⟩,bj⟩,cb⟩ := C.select_at top.hj
    (q := C.size j/2) (by omega) (by omega)
  refine ⟨A ∪ B,⟨?_,⟨a,mem_union_left _ ha,pa⟩,⟨b,mem_union_right _ hb,pb⟩,
    fun x hx => (mem_union.mp hx).imp (ai x) (bj x),ok⟩,?_,?_⟩
  · intro t ht h
    exact (mem_union.mp h).elim (ra t ht) (rb t ht)
  · rw [← ca]
    apply congrArg Finset.card
    ext v
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨h,pv⟩
      exact h.resolve_right (fun hv => top.ij (pv.symm.trans (bj v hv)))
    exact fun h => ⟨.inl h,ai v h⟩
  rw [← cb]
  apply congrArg Finset.card
  ext v
  simp only [mem_filter,mem_union]
  constructor
  · rintro ⟨h,pv⟩
    exact h.resolve_left (fun hv => top.ij ((ai v hv).symm.trans pv))
  exact fun h => ⟨.inr h,bj v h⟩

/-- The cyclic, one-position and two-position constructions give
an orientation with score at most the proposed minimum. -/
theorem upper_goal (top : C.Top i j k) (big : 2 ≤ C.size i) :
    ∃ D, Orients C.graph D ∧ score D ≤ C.goal i j k := by
  classical
  by_cases sp : C.Special i j k
  · obtain ⟨R,both,a,b⟩ := C.half_weights top sp
    exact ⟨_,C.mark_orients R,by simpa [goal,sp] using C.two_upper top sp R both a b⟩
  have val : C.goal i j k = min (C.size i) ((C.size i + C.size j + 2)/2) := by
    simp [goal,sp]
  have le := top.a
  by_cases tie : C.size i = C.size j
  · refine ⟨_,C.cyclic_orients,(C.cyclic_le _).mpr ⟨by omega,?_⟩⟩
    intro u hu
    change C.size u ≤ _
    by_cases ui : u = i
    · rw [ui]; omega
    by_cases uj : u = j
    · rw [uj]; omega
    have := (top.rest u hu ui uj).trans top.b
    omega
  have pos : 0 < C.size j := card_pos.mpr ⟨_,C.mem_fiber.mpr (C.at_rep j top.hj)⟩
  let q := (C.size i + 1 - C.size j)/2
  obtain ⟨R,only,count⟩ := C.select_at top.hi (q := q)
    (by unfold q; omega) (by unfold q; omega)
  unfold q at count
  exact ⟨_,C.mark_orients R,(C.one_upper top R only).trans (by omega)⟩

end GPInterval.Copies.Cycle
