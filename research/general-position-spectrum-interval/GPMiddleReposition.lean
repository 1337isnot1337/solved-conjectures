import GPTwinPath

/-!
# Placing a separated set between its attachments

Suppose a spanning path exists, and a prescribed path through X can
be entered from p and left at q. Each stretch of the spanning path
avoiding p and q lies wholly inside or wholly outside X. If X meets
the stretch before p, the remaining vertices form two paths starting
at p and q. Reverse the first and insert the prescribed path. The case
after q is symmetric. This argument needs no assumption on scores.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U : Arcs V} {X A B : Finset V} {p q : V}
  {r s : V → ℕ}

private theorem turn_segment (sym : ∀ u v, U u v ↔ U v u) (a : PathOrder U A r) :
    PathOrder U A (fun x => A.card - 1 - r x) := by
  constructor
  · intro x hx
    have := a.lt x hx
    omega
  · intro i hi
    obtain ⟨x, hx, pos⟩ := a.onto (A.card - 1 - i) (by omega)
    exact ⟨x, hx, by omega⟩
  · intro x hx y hy eq
    have := a.lt x hx
    have := a.lt y hy
    exact a.inj x hx y hy (by omega)
  intro x hx y hy step
  have := a.lt x hx
  have := a.lt y hy
  exact (sym x y).mpr (a.next y hy x hx (by omega))

variable [DecidableEq V]

private theorem concatenate (a : PathOrder U A r) (b : PathOrder U B s)
    (dis : Disjoint A B)
    (link : ∀ x ∈ A, r x + 1 = A.card → ∀ y ∈ B, s y = 0 → U x y) :
    ∃ f, PathOrder U (A ∪ B) f ∧ (∀ x ∈ A, f x = r x) ∧
      ∀ y ∈ B, f y = A.card + s y := by
  let f (x : V) := if x ∈ A then r x else A.card + s x
  have fa (x) (hx : x ∈ A) : f x = r x := ite_eq_left hx
  have fb (y) (hy : y ∈ B) : f y = A.card + s y := ite_eq_right (disjoint_right.mp dis hy)
  have size := card_union_of_disjoint dis
  refine ⟨f, ?_, fa, fb⟩
  constructor
  · intro x hx
    rcases mem_union.mp hx with h | h
    · rw [fa x h]
      have := a.lt x h
      omega
    rw [fb x h]
    have := b.lt x h
    omega
  · intro i hi
    by_cases small : i < A.card
    · obtain ⟨x, hx, eq⟩ := a.onto i small
      exact ⟨x, mem_union_left _ hx, (fa x hx).trans eq⟩
    obtain ⟨x, hx, eq⟩ := b.onto (i - A.card) (by omega)
    exact ⟨x, mem_union_right _ hx, by rw [fb x hx]; omega⟩
  · intro x hx y hy eq
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
    · rw [fa x h, fa y g] at eq
      exact a.inj x h y g eq
    · rw [fa x h, fb y g] at eq
      have := a.lt x h
      omega
    · rw [fb x h, fa y g] at eq
      have := a.lt y g
      omega
    rw [fb x h, fb y g] at eq
    exact b.inj x h y g (by omega)
  intro x hx y hy step
  rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g
  · rw [fa x h, fa y g] at step
    exact a.next x h y g step
  · rw [fa x h, fb y g] at step
    have := a.lt x h
    exact link x h (by omega) y g (by omega)
  · rw [fb x h, fa y g] at step
    have := a.lt y g
    omega
  rw [fb x h, fb y g] at step
  exact b.next x h y g (by omega)

variable [Fintype V]

/-- Two disjoint paths partitioning the exterior, starting at p and q. -/
private def Wings (U : Arcs V) (X : Finset V) (p q : V) : Prop :=
  ∃ A B r s, PathOrder U A r ∧ PathOrder U B s ∧ p ∈ A ∧ q ∈ B ∧ r p = 0 ∧
    s q = 0 ∧ Disjoint A B ∧ A ∪ B = univ \ X

private theorem Wings.rev (e : Wings U X p q) : Wings U X q p := by
  obtain ⟨A, B, r, s, a, b, hp, hq, first, last, dis, all⟩ := e
  exact ⟨B, A, s, r, b, a, hq, hp, last, first, dis.symm, (union_comm _ _).trans all⟩

/-- An interval without either attachment cannot cross the boundary of X. -/
private theorem whole_piece (sym : ∀ u v, U u v ↔ U v u)
    (edge : Gap.Boundary U X p q) (ord : PathOrder U univ r)
    (i j : ℕ) (le : i ≤ j) (hi : j ≤ Fintype.card V)
    (avoid : ∀ y, i ≤ r y → r y < j → y ≠ p ∧ y ≠ q)
    (touch : ∃ x ∈ X, i ≤ r x ∧ r x < j) :
    ∀ y, i ≤ r y → r y < j → y ∈ X := by
  let H := univ.filter fun z => i ≤ r z ∧ r z < j
  have inside (z) : z ∈ H ↔ i ≤ r z ∧ r z < j := by simp [H]
  have path : HasPath U H := ⟨_, middle_order ord H i j le hi inside⟩
  obtain ⟨x, hx, pos⟩ := touch
  have all : H ∩ X = H := by
    by_contra diff
    obtain ⟨a, ha, b, hb, out, ab⟩ := path_connected sym path _ (inter_subset_left)
      ⟨x, mem_inter.mpr ⟨(inside x).mpr pos, hx⟩⟩ diff
    obtain ⟨bp, bq⟩ := avoid b ((inside b).mp hb).1 ((inside b).mp hb).2
    have bx := (edge.adj _ (mem_inter.mp ha).2 _ ab).resolve_right
      (fun h => h.elim bp bq)
    exact out (mem_inter.mpr ⟨hb, bx⟩)
  intro y lo lt
  have h := (inside y).mpr ⟨lo, lt⟩
  exact (mem_inter.mp (show y ∈ H ∩ X from all.symm ▸ h)).2

/-- From an attachment up to the next cut, the exterior is an initial
segment. It may consist only of the attachment itself. -/
private theorem outer_piece (sym : ∀ u v, U u v ↔ U v u)
    (edge : Gap.Boundary U X p q) (ord : PathOrder U univ r)
    (j : ℕ) (le : r p < j) (hi : j ≤ Fintype.card V)
    (avoid : r q < r p ∨ j ≤ r q) :
    ∃ A s, PathOrder U A s ∧ p ∈ A ∧ s p = 0 ∧
      ∀ z, z ∈ A ↔ r p ≤ r z ∧ r z < j ∧ z ∉ X := by
  let A := univ.filter fun z => r p ≤ r z ∧ r z < j ∧ z ∉ X
  have inside (z) : z ∈ A ↔ r p ≤ r z ∧ r z < j ∧ z ∉ X := by simp [A]
  refine ⟨A, fun z => r z - r p, ?_, (inside _).mpr ⟨le_rfl, le, edge.px⟩,
    Nat.sub_self _, inside⟩
  by_cases meet : ∃ x ∈ X, r p + 1 ≤ r x ∧ r x < j
  · have all := whole_piece sym edge ord (r p + 1) j le hi (by
      intro z lo lt
      constructor <;> intro e <;> subst z <;> omega) meet
    apply middle_order ord A (r p) (r p + 1) (by omega) (by omega)
    intro z
    rw [inside]
    refine ⟨fun ⟨lo, lt, out⟩ => ⟨lo, lt_of_not_ge fun h => out (all z h lt)⟩, ?_⟩
    intro h
    rw [ord.inj z (mem_univ _) p (mem_univ _) (by omega)]
    exact ⟨le_rfl, le, edge.px⟩
  apply middle_order ord A (r p) j le.le hi
  intro z
  rw [inside]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨lo, lt⟩ => ⟨lo, lt, fun hz => ?_⟩⟩
  have diff : r z ≠ r p := fun e => edge.px (ord.inj z (mem_univ _) p (mem_univ _) e ▸ hz)
  exact meet ⟨z, hz, by omega, lt⟩

private theorem wings_of_prefix (sym : ∀ u v, U u v ↔ U v u)
    (edge : Gap.Boundary U X p q) (ord : PathOrder U univ r)
    (pq : r p < r q) (touch : ∃ x ∈ X, r x < r p) : Wings U X p q := by
  have lt (z : V) : r z < Fintype.card V := by simpa using ord.lt z (mem_univ _)
  obtain ⟨x, hx, low⟩ := touch
  have early := whole_piece sym edge ord 0 (r p) (Nat.zero_le _) (lt p).le (by
    intro z _ h
    constructor <;> intro e <;> subst z <;> omega) ⟨x, hx, Nat.zero_le _, low⟩
  obtain ⟨A, a, pa, hp, ap, ma⟩ := outer_piece sym edge ord (r q) pq (lt q).le (.inr le_rfl)
  obtain ⟨B, b, pb, hq, bq, mb⟩ := outer_piece sym edge.rev ord _ (lt q) le_rfl (.inl pq)
  refine ⟨A, B, a, b, pa, pb, hp, hq, ap, bq, ?_, ?_⟩
  · exact disjoint_left.mpr fun z ha hb => ((ma z).mp ha).2.1.not_ge ((mb z).mp hb).1
  ext z
  simp only [mem_union, ma, mb, mem_sdiff, mem_univ, true_and]
  refine ⟨fun h => h.elim (·.2.2) (·.2.2), fun out => ?_⟩
  rcases lt_or_ge (r z) (r q) with before | after
  · exact .inl ⟨le_of_not_gt fun h => out (early z (Nat.zero_le _) h), before, out⟩
  exact .inr ⟨after, lt z, out⟩

/-- Concatenate the reversed first path, the prescribed block, and the second path. -/
private theorem Wings.insert_path (sym : ∀ u v, U u v ↔ U v u) (e : Wings U X p q)
    (ord : PathOrder U X s) (left : ∀ z ∈ X, s z = 0 → U p z)
    (right : ∀ z ∈ X, s z + 1 = X.card → U z q) (ne : X.Nonempty) :
    ∃ r, PathOrder U univ r ∧ r p + 1 < r q ∧ ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q := by
  obtain ⟨A, B, a, b, pa, pb, hp, hq, ap, bq, dis, cover⟩ := e
  have sep : Disjoint (A ∪ B) X := by rw [cover]; exact sdiff_disjoint
  obtain ⟨ax, bx⟩ := disjoint_union_left.mp sep
  have start := pa.lt p hp
  obtain ⟨c, pc, ca, cx⟩ := concatenate (turn_segment sym pa) ord ax (by
    intro x hx last y hy first
    have := pa.lt x hx
    rw [pa.inj x hx p hp (by omega)]
    exact left y hy first)
  have size := card_union_of_disjoint ax
  obtain ⟨f, pf, fc, fb⟩ := concatenate pc pb (disjoint_union_left.mpr ⟨dis, bx.symm⟩) (by
    intro x hx last y hy first
    rw [pb.inj y hy q hq (first.trans bq.symm)]
    rcases mem_union.mp hx with ha | g
    · rw [ca _ ha] at last
      have := card_pos.mpr ne
      omega
    exact right x g (by rw [cx _ g] at last; omega))
  have all : A ∪ X ∪ B = univ := by
    rw [union_right_comm, cover, sdiff_union_of_subset (subset_univ _)]
  rw [all] at pf
  have fp : f p + 1 = A.card := by rw [fc p (mem_union_left X hp), ca p hp]; omega
  have fq : f q = A.card + X.card := by rw [fb q hq, bq, size, Nat.add_zero]
  refine ⟨f, pf, by have := card_pos.mpr ne; omega, ?_⟩
  intro z
  constructor
  · intro hz
    rw [fc z (mem_union_right A hz), cx z hz]
    have := ord.lt z hz
    omega
  intro hz
  by_contra out
  have exterior : z ∈ A ∪ B := cover.symm ▸ mem_sdiff.mpr ⟨mem_univ z, out⟩
  rcases mem_union.mp exterior with ha | hb
  · rw [fc z (mem_union_left X ha), ca _ ha] at hz
    omega
  rw [fb z hb] at hz
  omega

/-- If X admits a spanning path between its two possible attachments, some
Hamilton order of the whole graph places exactly X between those attachments. -/
theorem place_middle (sym : ∀ u v, U u v ↔ U v u) (path : HasPath U univ)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (ord : PathOrder U X s) (left : ∀ z ∈ X, s z = 0 → U p z)
    (right : ∀ z ∈ X, s z + 1 = X.card → U z q) (ne : X.Nonempty) :
    ∃ r, PathOrder U univ r ∧ r p + 1 < r q ∧ ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q := by
  have edge : Gap.Boundary U X p q := ⟨adj, px, qx, pq⟩
  obtain ⟨r, h, prior⟩ : ∃ r, PathOrder U univ r ∧ r p < r q := by
    obtain ⟨a, ha⟩ := path
    rcases lt_or_gt_of_ne (show a p ≠ a q from fun e =>
      pq (ha.inj p (mem_univ _) q (mem_univ _) e)) with lt | gt
    · exact ⟨a, ha, lt⟩
    have : a p < Fintype.card V := by simpa using ha.lt p (mem_univ _)
    exact ⟨_, reverse_order sym ha, by unfold reverseRank; omega⟩
  have lt (x : V) : r x < Fintype.card V := by simpa using h.lt x (mem_univ _)
  by_cases early : ∃ x ∈ X, r x < r p
  · exact Wings.insert_path sym (wings_of_prefix sym edge h prior early) ord left right ne
  by_cases late : ∃ x ∈ X, r q < r x
  · obtain ⟨x, hx, after⟩ := late
    have := lt x
    have rev := wings_of_prefix sym edge.rev (reverse_order sym h)
      (by unfold reverseRank; omega) ⟨x, hx, by unfold reverseRank; omega⟩
    exact Wings.insert_path sym rev.rev ord left right ne
  have bound (x) (hx : x ∈ X) : r p < r x ∧ r x < r q := by
    have lo : r p ≤ r x := le_of_not_gt fun e => early ⟨x, hx, e⟩
    have hi : r x ≤ r q := le_of_not_gt fun e => late ⟨x, hx, e⟩
    refine ⟨lo.lt_of_ne fun e => px ?_, hi.lt_of_ne fun e => qx ?_⟩
    · rwa [h.inj p (mem_univ _) x (mem_univ _) e]
    rwa [h.inj q (mem_univ _) x (mem_univ _) e.symm]
  obtain ⟨x, hx⟩ := ne
  obtain ⟨lo, hi⟩ := bound x hx
  have all := whole_piece sym edge h (r p+1) (r q) prior (lt q).le (by
    intro z l g
    constructor <;> intro e <;> subst z <;> omega) ⟨x, hx, lo, hi⟩
  exact ⟨r, h, by omega, fun z => ⟨bound z, fun g => all z g.1 g.2⟩⟩

end GPInterval.Rank.Pair
