import GPCycleTransit

/-! # Numbering a cycle from a specified position -/

namespace GPInterval.Copies
open Finset Two

variable {m h a b i : ℕ}

/-- Record positions from h, with h itself numbered one. -/
def turn (m h a : ℕ) : ℕ :=
  if h ≤ a then a - h + 1 else a + m - h + 1

theorem turn_bounds (hh : h < m) (ha : a < m) :
    1 ≤ turn m h a ∧ turn m h a ≤ m := by
  unfold turn
  split <;> omega

theorem turn_start (hh : h < m) :
    turn m h a = 1 ↔ h = a := by
  unfold turn
  split <;> omega

theorem turn_inj (hh : h < m) (ha : a < m) (hb : b < m)
    (eq : turn m h a = turn m h b) : a = b := by
  unfold turn at eq
  split_ifs at eq <;> omega

theorem turn_next (hh : h < m) (ha : a < m) (hb : b < m) :
    Next m a b ↔ turn m h a + 1 = turn m h b ∨ turn m h a = m ∧ turn m h b = 1 := by
  unfold Next turn
  split_ifs <;> omega

theorem turn_onto (hh : h < m) (hi : 1 ≤ i) (im : i ≤ m) :
    ∃ a < m, turn m h a = i := by
  by_cases endpt : h + i ≤ m
  · exact ⟨h+i-1, by omega, by unfold turn; split <;> omega⟩
  exact ⟨h+i-1-m, by omega, by unfold turn; split <;> omega⟩

variable {V : Type*} {D : Arcs V} {ρ : V → ℕ} {P : V → Prop}

/-- The intermediate ranks need only be present on the chosen path. -/
theorem up_of_ranks
    (next : ∀ u, P u → ∀ v, P v → ρ u + 1 = ρ v → D u v)
    (onto : ∀ j, 0 < j → ∀ v, P v → j < ρ v → ∃ u, P u ∧ ρ u = j) :
    ∀ u, P u → ∀ v, P v → ρ u < ρ v → Walk D (ρ v - ρ u) u v := by
  intro u hu v hv lt
  induction eq : ρ v - ρ u generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases one : ρ u + 1 = ρ v
    · have : n = 0 := by omega
      subst n
      exact ⟨v, next u hu v hv one, rfl⟩
    obtain ⟨w, hw, rw⟩ := onto (ρ u + 1) (by omega) v hv (by omega)
    exact ⟨w, next u hu w hw rw.symm, ih w hw (by omega) (by omega)⟩

/-- The advance bound must also hold on arcs off the chosen path. -/
theorem bound_of_ranks (step : ∀ u v, D u v → ρ v ≤ ρ u + 1)
    {x y : V} {n : ℕ} (w : Walk D n x y) : ρ y ≤ ρ x + n := by
  induction n generalizing x with
  | zero => rw [show x = y from w, Nat.add_zero]
  | succ n ih =>
    obtain ⟨z, xz, tail⟩ := w
    have := ih tail
    have := step x z xz
    omega

/-- Distinct ranks force three chosen vertices onto one geodesic. -/
theorem col_of_ranks (step : ∀ u v, D u v → ρ v ≤ ρ u + 1)
    (up : ∀ u, P u → ∀ v, P v → ρ u < ρ v → Walk D (ρ v - ρ u) u v)
    {x y z : V} (hx : P x) (hy : P y) (hz : P z)
    (xy : ρ x ≠ ρ y) (xz : ρ x ≠ ρ z) (yz : ρ y ≠ ρ z) : Col D x y z := by
  have path {u v w : V} (hu : P u) (hv : P v) (hw : P w)
      (uv : ρ u < ρ v) (vw : ρ v < ρ w) : Between D u v w := by
    refine ⟨_, _, up u hu v hv uv, up v hv w hw vw, ?_⟩
    intro k short walk
    have := bound_of_ranks step walk
    omega
  unfold Col
  rcases lt_or_gt_of_ne xy with h|h
  · rcases lt_or_gt_of_ne yz with i|i
    · exact .inl (path hx hy hz h i)
    rcases lt_or_gt_of_ne xz with j|j
    · exact .inr (.inl (path hx hz hy j i))
    exact .inr (.inr (.inr (.inr (.inl (path hz hx hy j h)))))
  rcases lt_or_gt_of_ne xz with j|j
  · exact .inr (.inr (.inl (path hy hx hz h j)))
  rcases lt_or_gt_of_ne yz with i|i
  · exact .inr (.inr (.inr (.inl (path hy hz hx i j))))
  exact .inr (.inr (.inr (.inr (.inr (path hz hy hx i h)))))

end GPInterval.Copies

/-!
# Counting the types used by a general position set

Three distinct tags in the image give three distinct copies in the
set. Collinearity in any of the six orders then excludes that choice.
-/

namespace GPInterval.Copies
open Finset Two

/-- The copies can have arbitrary multiplicities. Only triples of
pairwise different tags are needed for this bound. -/
theorem two_of_tags {V W : Type*} [DecidableEq W] {D : Arcs V}
    (tag : V → W) (S : Finset V) (gen : General D S)
    (col : ∀ x y z, tag x ≠ tag y → tag x ≠ tag z → tag y ≠ tag z → Col D x y z) :
    (S.image tag).card ≤ 2 := by
  by_contra! many
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp many
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  have xy := ne_of_apply_ne tag ab
  have xz := ne_of_apply_ne tag ac
  have yz := ne_of_apply_ne tag bc
  rcases col x y z ab ac bc with bet | bet | bet | bet | bet | bet
  · exact gen x hx y hy z hz xy yz xz bet
  · exact gen x hx z hz y hy xz yz.symm xy bet
  · exact gen y hy x hx z hz xy.symm xz yz bet
  · exact gen y hy z hz x hx yz xz.symm xy.symm bet
  · exact gen z hz x hx y hy xz.symm xy yz.symm bet
  · exact gen z hz y hy x hx yz.symm xy.symm xz.symm bet

end GPInterval.Copies

/-! # A geodesic through all types when one position is split -/

namespace GPInterval.Copies.Cycle
open Finset Two

variable {V : Type*} {m : ℕ} (C : Cycle V m)

/-- Give the reverse copies rank zero. Number the forward copies
clockwise from one, starting with the predecessor of the split position.
Each rank then represents one type and no arc advances more than one rank. -/
theorem one_tags [DecidableEq V] (R : Finset V) {i : ℕ} (only : C.Only R i)
    (S : Finset V) (gen : General (C.markArc R) S) : (S.image (C.tag R)).card ≤ 2 := by
  obtain ⟨ready, ⟨w, hw, wi⟩, placed⟩ := only
  have hi : i < m := wi ▸ C.lt w
  let h := prev m i
  have hh : h < m := by unfold h prev; split <;> omega
  have prior {a} (ha : a < m) : Next m a i ↔ h = a := by
    unfold Next h prev
    split <;> omega
  let r (v : V) := if v ∈ R then 0 else turn m h (C.pos v)
  have step (x y) (xy : C.markArc R x y) : r y ≤ r x + 1 := by
    rcases xy with ⟨hx, hy, edge⟩ | ⟨hx | hy, edge⟩
    · have := (turn_next hh (C.lt x) (C.lt y)).mp edge
      simp [r, hx, hy]
      omega
    · unfold cyclic at edge
      rw [placed x hx, prior (C.lt y), ← turn_start hh] at edge
      by_cases hy : y ∈ R <;> simp [r, hx, hy, edge]
    · simp [r, hy]
  have next (x) (_ : True) (y) (_ : True) (eq : r x + 1 = r y) : C.markArc R x y := by
    have hy : y ∉ R := by
      intro hy
      simp [r, hy] at eq
    by_cases hx : x ∈ R
    · refine .inr ⟨.inl hx, ?_⟩
      unfold cyclic
      rw [placed x hx, prior (C.lt y), ← turn_start hh]
      simpa [r, hx, hy] using eq.symm
    exact .inl ⟨hx, hy, (turn_next hh (C.lt x) (C.lt y)).mpr
      (.inl (by simpa [r, hx, hy] using eq))⟩
  have onto (j) (pos : 0 < j) (v) (_ : True) (lt : j < r v) :
      ∃ u, True ∧ r u = j := by
    have bound : r v ≤ m := by
      unfold r
      split
      · exact Nat.zero_le _
      exact (turn_bounds hh (C.lt v)).2
    obtain ⟨a, ha, eq⟩ := turn_onto hh pos (by omega)
    exact ⟨C.rep a, trivial, by simp [r, ready a ha, C.at_rep a ha, eq]⟩
  have same (x y) (eq : r x = r y) : C.tag R x = C.tag R y := by
    have tx := (turn_bounds hh (C.lt x)).1
    have ty := (turn_bounds hh (C.lt y)).1
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · simp [tag, hx, hy, placed x hx, placed y hy]
    · simp [r, hx, hy] at eq
      omega
    · simp [r, hx, hy] at eq
      omega
    simp [r, hx, hy] at eq
    simp [tag, hx, hy, turn_inj hh (C.lt x) (C.lt y) eq]
  apply two_of_tags _ S gen
  intro x y z xy xz yz
  exact col_of_ranks step (up_of_ranks (P := fun _ => True) next onto)
    (x := x) (y := y) (z := z) trivial trivial trivial
    (mt (same x y) xy) (mt (same x z) xz) (mt (same y z) yz)

end GPInterval.Copies.Cycle

/-!
# Two positions with reverse copies

Starting at a reverse copy over i, number the forward positions from the
predecessor of i. If the two positions are far apart, the two steps across
j occur without wrapping. On a five-cycle one of the two choices of start
also puts the successor of j last.
-/

namespace GPInterval.Copies.Cycle
open Finset Two

variable {m i j a b : ℕ}

private theorem prior_lt (hi : i < m) : prev m i < m := by
  unfold prev
  split <;> omega

private theorem after_lt (hi : i < m) : post m i < m := by
  unfold post
  split <;> omega

private theorem prior_iff (ha : a < m) (hi : i < m) : Next m a i ↔ a = prev m i := by
  unfold Next prev
  split <;> omega

private theorem after_iff (ha : a < m) : Next m i a ↔ a = post m i := by
  unfold Next post
  split <;> omega

private def Across (m i j : ℕ) : Prop :=
  turn m (prev m i) (prev m j) + 2 = turn m (prev m i) (post m j)

private theorem far_across (hi : i < m) (hj : j < m)
    (ji : ¬ Next m j i) (away : ¬ Next m (post m j) i) : Across m i j := by
  have step {u v : ℕ} (hu : u < m) (hv : v < m) (link : Next m u v)
      (off : ¬ Next m v i) : turn m (prev m i) u + 1 = turn m (prev m i) v := by
    rcases (turn_next (prior_lt hi) hu hv).mp link with h | h
    · exact h
    exact (off ((prior_iff hv hi).mpr ((turn_start (prior_lt hi)).mp h.2).symm)).elim
  have h := step (prior_lt hj) hj ((prior_iff (prior_lt hj) hj).mpr rfl) ji
  have k := step hj (after_lt hj) ((after_iff (i := j) (after_lt hj)).mpr rfl) away
  unfold Across
  omega

private theorem five_across (hi : i < 5) (hj : j < 5) (apart : Apart 5 i j) :
    Across 5 i j ∧ turn 5 (prev 5 i) (post 5 j) = 5 ∨
    Across 5 j i ∧ turn 5 (prev 5 j) (post 5 i) = 5 := by
  have all : ∀ u v : Fin 5, Apart 5 u v →
      Across 5 u v ∧ turn 5 (prev 5 u) (post 5 v) = 5 ∨
      Across 5 v u ∧ turn 5 (prev 5 v) (post 5 u) = 5 := by
    unfold Across Apart Next
    decide
  exact all ⟨i, hi⟩ ⟨j, hj⟩ apart

private theorem cover_turns (ha : a < m) (hb : b < m) (ne : a ≠ b) (hi : i < m) :
    turn m a i ≤ turn m a b ∨ turn m b i ≤ turn m b a := by
  unfold turn
  split_ifs <;> omega

variable {V : Type*} [DecidableEq V] (C : Cycle V m) (R : Finset V)

/-- The second reverse type receives one more than the rank of its unique
incoming position. All arcs, including those off the path, respect the bound. -/
private def height (i j : ℕ) (x : V) : ℕ :=
  if x ∈ R then
    if C.pos x = i then 0 else turn m (prev m i) (post m j) + 1
  else turn m (prev m i) (C.pos x)

private theorem advances (hi : i < m) (hj : j < m)
    (both : C.Both R i j) (cross : Across m i j) :
    ∀ u v, C.markArc R u v → C.height R i j v ≤ C.height R i j u + 1 := by
  intro u v edge
  obtain ⟨ready, _, _, marked, _⟩ := both
  rcases edge with ⟨hu, hv, edge⟩ | ⟨rev, edge⟩
  · simp only [height, ite_eq_right hu, ite_eq_right hv]
    have := (turn_next (prior_lt hi) (C.lt u) (C.lt v)).mp edge
    omega
  have main : u ∉ R ∨ v ∉ R :=
    (C.one_main (u := u) (v := v) (Or.inr edge)).imp
      (fun h => by rw [show u = _ from h]; exact ready _ (C.lt u))
      (fun h => by rw [show v = _ from h]; exact ready _ (C.lt v))
  change Next m (C.pos v) (C.pos u) at edge
  rcases rev with hu | hv
  · have hv := main.resolve_left (not_not.mpr hu)
    simp only [height, ite_eq_left hu, ite_eq_right hv]
    split
    · rename_i eq
      rw [eq] at edge
      rw [(prior_iff (C.lt v) hi).mp edge]
      exact le_of_eq ((turn_start (prior_lt hi)).mpr rfl)
    · rename_i ne
      rw [(marked u hu).resolve_left ne] at edge
      rw [(prior_iff (C.lt v) hj).mp edge]
      unfold Across at cross
      omega
  · have hu := main.resolve_right (not_not.mpr hv)
    simp only [height, ite_eq_left hv, ite_eq_right hu]
    split
    · exact Nat.zero_le _
    · rename_i ne
      rw [(marked v hv).resolve_left ne] at edge
      rw [(after_iff (i := j) (C.lt u)).mp edge]

/-- A path starts in reverse type i and uses the first d forward ranks.
It can then finish at reverse type j exactly when rank d sits at the
successor of j. -/
private def Visit (i j d : ℕ) (x : V) : Prop :=
  let r := C.height R i j x
  (x ∈ R ∧ C.pos x = i ∧ r = 0) ∨
  (x ∉ R ∧ r = turn m (prev m i) (C.pos x) ∧ 1 ≤ r ∧ r ≤ d) ∨
  (x ∈ R ∧ C.pos x = j ∧ r = d + 1 ∧ d = turn m (prev m i) (post m j))

private theorem visits_forward (hi : i < m) {x : V} (hx : x ∉ R)
    {d : ℕ} (le : turn m (prev m i) (C.pos x) ≤ d) : C.Visit R i j d x := by
  refine .inr (.inl ⟨hx, ?_⟩)
  simp only [height, ite_eq_right hx]
  exact ⟨trivial, (turn_bounds (prior_lt hi) (C.lt x)).1, le⟩

private theorem trail_col (hi : i < m) (hj : j < m)
    (both : C.Both R i j) (cross : Across m i j) {d : ℕ} (hd : 1 ≤ d) (dm : d ≤ m)
    {x y z : V} (hx : C.Visit R i j d x) (hy : C.Visit R i j d y)
    (hz : C.Visit R i j d z) (xy : C.tag R x ≠ C.tag R y)
    (xz : C.tag R x ≠ C.tag R z) (yz : C.tag R y ≠ C.tag R z) :
    Col (C.markArc R) x y z := by
  let r := C.height R i j
  let P := C.Visit R i j d
  have next : ∀ u, P u → ∀ v, P v → r u + 1 = r v → C.markArc R u v := by
    unfold P r Visit
    intro u hu v hv step
    rcases hu with ⟨a, b, c⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;>
      rcases hv with ⟨f, g, h⟩ | ⟨f, g, h, k⟩ | ⟨f, g, h, k⟩ <;> try omega
    · refine .inr ⟨.inl a, ?_⟩
      unfold cyclic
      rw [b, prior_iff (C.lt v) hi]
      exact ((turn_start (prior_lt hi)).mp (by omega)).symm
    · exact .inl ⟨a, f, (turn_next (prior_lt hi) (C.lt u) (C.lt v)).mpr (.inl (by omega))⟩
    · refine .inr ⟨.inr f, ?_⟩
      unfold cyclic
      rw [g, after_iff (C.lt u)]
      exact turn_inj (prior_lt hi) (C.lt u) (after_lt hj) (by omega)
  have onto : ∀ n, 0 < n → ∀ v, P v → n < r v → ∃ u, P u ∧ r u = n := by
    unfold P r Visit
    intro n hn v hv lt
    have nd : n ≤ d := by rcases hv with h|h|h <;> omega
    obtain ⟨a, ha, eq⟩ := turn_onto (prior_lt hi) hn (nd.trans dm)
    have out := both.1 a ha
    refine ⟨C.rep a, C.visits_forward R hi out ?_, ?_⟩
    · rwa [C.at_rep a ha, eq]
    · simp [height, out, C.at_rep a ha, eq]
  have sep {u v} (hu : P u) (hv : P v) (ne : C.tag R u ≠ C.tag R v) : r u ≠ r v := by
    unfold r
    intro eq
    apply ne
    unfold P Visit at hu hv
    rcases hu with ⟨a, b, c⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ <;>
      rcases hv with ⟨f, g, h⟩ | ⟨f, g, h, k⟩ | ⟨f, g, h, k⟩ <;> try omega
    · simp [tag, a, f, b, g]
    · have same := turn_inj (prior_lt hi) (C.lt u) (C.lt v) (by omega)
      simp [tag, a, f, same]
    · simp [tag, a, f, b, g]
  exact col_of_ranks (C.advances R hi hj both cross) (up_of_ranks next onto)
    hx hy hz (sep hx hy xy) (sep hx hz xz) (sep hy hz yz)

private theorem visits_lap (hi : i < m) {x : V} (hx : x ∈ R → C.pos x = i) :
    C.Visit R i j m x := by
  by_cases a : x ∈ R
  · exact .inl ⟨a, hx a, by simp [height, a, hx a]⟩
  exact C.visits_forward R hi a (turn_bounds (prior_lt hi) (C.lt x)).2

private theorem visits_pair (hi : i < m) (both : C.Both R i j)
    {x : V} (hx : x ∉ R → turn m (prev m i) (C.pos x) ≤ turn m (prev m i) (post m j)) :
    C.Visit R i j (turn m (prev m i) (post m j)) x := by
  by_cases a : x ∈ R
  · by_cases b : C.pos x = i
    · exact .inl ⟨a, b, by simp [height, a, b]⟩
    exact .inr (.inr ⟨a, (both.2.2.2.1 x a).resolve_left b, by simp [height, a, b], rfl⟩)
  exact C.visits_forward R hi a (hx a)

private theorem visits_all (hi : i < m) (both : C.Both R i j)
    (eq : turn m (prev m i) (post m j) = m) (w : V) : C.Visit R i j m w := by
  have h := C.visits_pair R hi both (x := w) (fun _ =>
    (turn_bounds (prior_lt hi) (C.lt w)).2.trans_eq eq.symm)
  rwa [eq] at h

omit [DecidableEq V] in
/-- Each vertex misses at most one of four routes. Hence three vertices
have a common route. -/
private theorem common_route {A B P Q : V → Prop}
    (many : ∀ v, (A v ∧ B v) ∧ (P v ∨ Q v) ∨ (A v ∨ B v) ∧ (P v ∧ Q v))
    (x y z : V) :
    (A x ∧ A y ∧ A z) ∨ (B x ∧ B y ∧ B z) ∨
    (P x ∧ P y ∧ P z) ∨ (Q x ∧ Q y ∧ Q z) := by
  have hx := many x
  have hy := many y
  have hz := many z
  clear many
  grind

/-- For two separated splits the directed laps and the two paths between
reverse types cover every triple of types. On the five-cycle one of the
paths between reverse types already covers all types. -/
theorem two_tags {V : Type*} {m : ℕ} (C : Cycle V m) [DecidableEq V]
    (R : Finset V) {i j : ℕ} (both : C.Both R i j)
    (S : Finset V) (gen : General (C.markArc R) S) : (S.image (C.tag R)).card ≤ 2 := by
  obtain ⟨ready, mi, mj, marked, ok⟩ := both
  have both : C.Both R i j := ⟨ready, mi, mj, marked, ok⟩
  have flip : C.Both R j i := by
    refine ⟨ready, mj, mi, fun x hx => (marked x hx).symm, ?_⟩
    have apart : Apart m j i := ⟨ok.1.1.symm, ok.1.2.2, ok.1.2.1⟩
    exact ⟨apart, ok.2.imp_right fun far => ⟨apart, far.2.2, far.2.1⟩⟩
  obtain ⟨u, _, ui⟩ := mi
  obtain ⟨v, _, vj⟩ := mj
  have hi : i < m := ui ▸ C.lt u
  have hj : j < m := vj ▸ C.lt v
  apply two_of_tags (C.tag R) S gen
  intro x y z xy xz yz
  have pos : 1 ≤ m := by omega
  rcases ok.2 with five | far
  · subst m
    rcases five_across hi hj ok.1 with ⟨cross, eq⟩ | ⟨cross, eq⟩
    · have all := C.visits_all R hi both eq
      exact C.trail_col R hi hj both cross pos le_rfl (all x) (all y) (all z) xy xz yz
    · have all := C.visits_all R hj flip eq
      exact C.trail_col R hj hi flip cross pos le_rfl (all x) (all y) (all z) xy xz yz
  have ij := far_across hi hj far.1.2.2 far.2.2
  have ji := far_across hj hi far.1.2.1 far.2.1
  have ne : prev m i ≠ prev m j := by
    have := far.1.1
    unfold prev
    split_ifs <;> omega
  let a := turn m (prev m i) (post m j)
  let b := turn m (prev m j) (post m i)
  have many (w : V) :
      (C.Visit R i j m w ∧ C.Visit R j i m w) ∧ (C.Visit R i j a w ∨ C.Visit R j i b w) ∨
      (C.Visit R i j m w ∨ C.Visit R j i m w) ∧ (C.Visit R i j a w ∧ C.Visit R j i b w) := by
    by_cases h : w ∈ R
    · refine .inr ⟨?_, C.visits_pair R hi both (fun n => (n h).elim),
        C.visits_pair R hj flip (fun n => (n h).elim)⟩
      exact (marked w h).imp (fun e => C.visits_lap R hi (fun _ => e))
        (fun e => C.visits_lap R hj (fun _ => e))
    refine .inl ⟨⟨C.visits_lap R hi (fun p => (h p).elim),
      C.visits_lap R hj (fun p => (h p).elim)⟩, ?_⟩
    unfold Across at ij ji
    rcases cover_turns (prior_lt hi) (prior_lt hj) ne (C.lt w) with le | le
    · exact .inl (C.visits_pair R hi both (fun _ => by omega))
    exact .inr (C.visits_pair R hj flip (fun _ => by omega))
  rcases common_route many x y z with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
  · exact C.trail_col R hi hj both ij pos le_rfl p q r xy xz yz
  · exact C.trail_col R hj hi flip ji pos le_rfl p q r xy xz yz
  · have h := turn_bounds (prior_lt hi) (after_lt hj)
    exact C.trail_col R hi hj both ij h.1 h.2 p q r xy xz yz
  · have h := turn_bounds (prior_lt hj) (after_lt hi)
    exact C.trail_col R hj hi flip ji h.1 h.2 p q r xy xz yz

end GPInterval.Copies.Cycle
