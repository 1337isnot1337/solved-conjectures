import GPBridges

/-! # A uniform bound on missing scores at bounded degree

The main theorem is `GPInterval.Rank.bounded_degree`. For the obstruction
count, delete the vertices at distance exactly two from an induced path.
At least one of the remaining intervals meets its closed neighbourhood.
Only the other intervals need to be counted as distant cliques. -/

namespace GPInterval.Rank
open Finset
open scoped Classical

variable {V : Type*} {U : Arcs V} {r : V → ℕ} {H B X C : Finset V}
variable {Δ : ℕ} {a b c : V}

section
variable [Fintype V]

private noncomputable def neighbours (U : Arcs V) (x : V) : Finset V :=
  univ.filter (U x)

private theorem in_neighbours {x y : V} : y ∈ neighbours U x ↔ U x y := by
  simp [neighbours]

variable [DecidableEq V]

/-- B is the closed neighbourhood of a,b,c and X is the next layer.
The ends have a common neighbour. Every vertex of B outside the triple
has a neighbour in the triple, so at most Δ−1 of its neighbours lie in X. -/
private theorem layers (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (deg : ∀ x, (neighbours U x).card ≤ Δ) (ab : U a b) (bc : U b c) (ac : a ≠ c) :
    ∃ B X : Finset V, (∀ u, u ∈ B ↔ u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) ∧
      (∀ u ∈ B, u ∉ X) ∧ (∀ u ∈ B, ∀ v, U u v → v ∈ B ∨ v ∈ X) ∧
      B.card + 1 ≤ 3 * Δ ∧ X.card ≤ (3 * Δ - 4) * (Δ - 1) := by
  let B := (neighbours U a ∪ neighbours U c) ∪ neighbours U b
  let T : Finset V := {a,b,c}
  let F := fun x => neighbours U x \ B
  let X := (B \ T).biUnion F
  have near (u : V) : u ∈ B ↔ U u a ∨ U u b ∨ U u c := by
    simp only [B, mem_union, in_neighbours, sym a u, sym b u, sym c u]
    tauto
  have sub : T ⊆ B := by
    intro u hu
    apply (near u).mpr
    simp only [T, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact .inr (.inl ab)
    · exact .inr (.inr bc)
    exact .inr (.inl ((sym _ _).mp bc))
  have cardB : B.card + 1 ≤ 3 * Δ := by
    have common : b ∈ neighbours U a ∩ neighbours U c :=
      mem_inter.mpr ⟨in_neighbours.mpr ab, in_neighbours.mpr ((sym b c).mp bc)⟩
    have := card_pos.mpr ⟨b, common⟩
    have := card_union_add_card_inter (neighbours U a) (neighbours U c)
    have := card_union_le (neighbours U a ∪ neighbours U c) (neighbours U b)
    have := deg a
    have := deg b
    have := deg c
    unfold B
    omega
  refine ⟨B, X, ?_, ?_, ?_, cardB, ?_⟩
  · intro u
    refine ⟨fun h => .inr (.inr (.inr ((near u).mp h))), ?_⟩
    rintro (ua | ub | uc | adj)
    · exact sub (by simp [T, ua])
    · exact sub (by simp [T, ub])
    · exact sub (by simp [T, uc])
    exact (near u).mpr adj
  · intro u hu hx
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp h).2 hu
  · intro u hu v uv
    by_cases h : v ∈ B
    · exact .inl h
    have out : u ∉ T := by
      intro ut
      apply h
      apply (near v).mpr
      have vu := (sym u v).mp uv
      simp only [T, mem_insert, mem_singleton] at ut
      rcases ut with rfl | rfl | rfl <;> simp [vu]
    exact .inr (mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨hu, out⟩,
      mem_sdiff.mpr ⟨in_neighbours.mpr uv, h⟩⟩)
  have sizeT : T.card = 3 := by
    have ne : a ≠ b := by rintro rfl; exact loopless a ab
    have ne' : b ≠ c := by rintro rfl; exact loopless b bc
    unfold T
    rw [card_insert_of_notMem (by simp [ne, ac]), card_pair ne']
  have outer : (B \ T).card ≤ 3 * Δ - 4 := by
    rw [card_sdiff_of_subset sub, sizeT]
    omega
  refine (card_biUnion_le_card_mul (B \ T) F (Δ - 1) ?_).trans
    (Nat.mul_le_mul_right (Δ - 1) outer)
  intro x hx
  have old : ∃ y ∈ T, U x y := by
    rcases (near x).mp (mem_sdiff.mp hx).1 with h | h | h
    · exact ⟨a, by simp [T], h⟩
    · exact ⟨b, by simp [T], h⟩
    exact ⟨c, by simp [T], h⟩
  obtain ⟨y, hy, xy⟩ := old
  have miss : y ∉ F x := fun h => (mem_sdiff.mp h).2 (sub hy)
  have inside : insert y (F x) ⊆ neighbours U x := insert_subset (in_neighbours.mpr xy) sdiff_subset
  have h := (card_le_card inside).trans (deg x)
  rw [card_insert_of_notMem miss] at h
  omega

end

/-- Every nonempty proper subset of a path has an edge to its complement. -/
private theorem path_boundary (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r)
    (sub : C ⊆ H) (ne : C.Nonempty) (ha : a ∈ H) (miss : a ∉ C) :
    ∃ x ∈ C, ∃ y ∈ H, y ∉ C ∧ U x y := by
  by_contra no
  have same {u v : V} (hu : u ∈ H) (hv : v ∈ H) (uv : U u v) : u ∈ C ↔ v ∈ C := by
    constructor
    · intro h
      by_contra out
      exact no ⟨u, h, v, hv, out, uv⟩
    intro h
    by_contra out
    exact no ⟨v, h, u, hu, out, (sym u v).mp uv⟩
  obtain ⟨p, hp, first⟩ := ord.onto 0 (card_pos.mpr ⟨a, ha⟩)
  have connected (u : V) (hu : u ∈ H) : u ∈ C ↔ p ∈ C := by
    induction e : r u generalizing u with
    | zero =>
      rw [ord.inj u hu p hp (e.trans first.symm)]
    | succ n ih =>
      obtain ⟨v, hv, eq⟩ := ord.onto n (by have := ord.lt u hu; omega)
      exact (same hv hu (ord.next v hv u hu (by omega))).symm.trans (ih v hv eq)
  obtain ⟨x, hx⟩ := ne
  exact miss ((connected a ha).mpr ((connected x (sub hx)).mp hx))

variable [DecidableEq V]

section
variable [Fintype V]

private theorem clique_neighbours (clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → U x y)
    (hx : a ∈ C) : C.erase a ⊆ neighbours U a := by
  intro y hy
  exact in_neighbours.mpr (clique a hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)

/-- A proper clique has a vertex with an extra neighbour outside the clique. -/
private theorem proper_clique_bound (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r)
    (deg : ∀ x, (neighbours U x).card ≤ Δ)
    (sub : C ⊆ H) (ne : C.Nonempty) (ha : a ∈ H) (miss : a ∉ C)
    (clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → U x y) : C.card ≤ Δ := by
  obtain ⟨x, hx, y, _, hy, xy⟩ := path_boundary sym ord sub ne ha miss
  have out : y ∉ C.erase x := fun h => hy (mem_of_mem_erase h)
  have cover := insert_subset (in_neighbours.mpr xy) (clique_neighbours clique hx)
  have bound := (card_le_card cover).trans (deg x)
  rwa [card_insert_of_notMem out, card_erase_add_one hx] at bound

end

/-- Count X vertices up to a given rank. Two surviving path vertices
with the same count have no deleted vertex between them. -/
private def label (X : Finset V) (r : V → ℕ) (u : V) : ℕ :=
  (X.filter fun w => r w ≤ r u).card

omit [DecidableEq V] in
private theorem no_deleted {u v : V} (ux : u ∉ X)
    (lt : r u ≤ r v) (eq : label X r u = label X r v) (ord : PathOrder U H r)
    (hu : u ∈ H) (w : V) (hw : w ∈ H) (lo : r u ≤ r w) (hi : r w ≤ r v) :
    w ∉ X := by
  intro wx
  have sub : (X.filter fun x => r x ≤ r u) ⊆ (X.filter fun x => r x ≤ r v) := by
    intro x hx
    obtain ⟨inX, h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨inX, h.trans lt⟩
  have same := eq_of_subset_of_card_le sub eq.symm.le
  have h : w ∈ X.filter (fun x => r x ≤ r u) := same.symm ▸ (mem_filter.mpr ⟨wx, hi⟩)
  exact ux ((ord.inj w hw u hu (le_antisymm (mem_filter.mp h).2 lo)) ▸ wx)

/-- A path interval avoiding X cannot mix B with distant vertices.
In the absence of a distant induced three-vertex path, adjacency
propagates to all pairs of distant vertices in the interval. -/
private theorem through_interval (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r)
    (cut : ∀ u ∈ B, ∀ v, U u v → v ∈ B ∨ v ∈ X)
    (far : ∀ u ∈ H \ (B ∪ X), ∀ v ∈ H \ (B ∪ X), ∀ w ∈ H \ (B ∪ X),
      U u v → U v w → u ≠ w → U u w)
    {u v : V} (hu : u ∈ H) (hv : v ∈ H) (lt : r u < r v)
    (avoid : ∀ w ∈ H, r u ≤ r w → r w ≤ r v → w ∉ X) :
    (u ∈ B ↔ v ∈ B) ∧ (u ∉ B → U u v) := by
  induction eq : r v generalizing v with
  | zero => omega
  | succ n ih =>
    obtain ⟨p, hp, pe⟩ := ord.onto n (by have := ord.lt v hv; omega)
    have pv := ord.next p hp v hv (by omega)
    have px := avoid p hp (by omega) (by omega)
    have vx := avoid v hv lt.le le_rfl
    have same : p ∈ B ↔ v ∈ B :=
      ⟨fun h => (cut p h v pv).resolve_right vx,
        fun h => (cut v h p ((sym p v).mp pv)).resolve_right px⟩
    by_cases up : u = p
    · subst p
      exact ⟨same, fun _ => pv⟩
    have smaller : r u < r p := by
      have ne : r u ≠ r p := fun e => up (ord.inj u hu p hp e)
      omega
    obtain ⟨before, adj⟩ := ih hp smaller (fun w hw lo hi => avoid w hw lo (by omega)) pe
    refine ⟨before.trans same, ?_⟩
    intro ub
    have pb := mt before.mpr ub
    have vb := mt same.mpr pb
    have ux := avoid u hu le_rfl lt.le
    exact far u (by simp [hu, ub, ux]) p (by simp [hp, pb, px]) v (by simp [hv, vb, vx])
      (adj ub) pv (fun e => lt.ne (congrArg r e))

private theorem same_interval (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r)
    (cut : ∀ u ∈ B, ∀ v, U u v → v ∈ B ∨ v ∈ X)
    (far : ∀ u ∈ H \ (B ∪ X), ∀ v ∈ H \ (B ∪ X), ∀ w ∈ H \ (B ∪ X),
      U u v → U v w → u ≠ w → U u w)
    {u v : V} (hu : u ∈ H) (hv : v ∈ H) (ux : u ∉ X) (vx : v ∉ X)
    (eq : label X r u = label X r v) (ne : u ≠ v) :
    (u ∈ B ↔ v ∈ B) ∧ (u ∉ B → U u v) := by
  have diff : r u ≠ r v := fun e => ne (ord.inj u hu v hv e)
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact through_interval sym ord cut far hu hv lt (no_deleted ux lt.le eq ord hu)
  obtain ⟨same, adj⟩ := through_interval sym ord cut far hv hu gt
    (no_deleted vx gt.le eq.symm ord hv)
  exact ⟨same.symm, fun h => (sym v u).mp (adj (mt same.mp h))⟩

variable [Fintype V]

/-- At most |X| intervals are distant. Indeed the label of a vertex
of the original path is one of the |X|+1 possible labels and is never
used by a distant vertex. Each distant interval has order at most Δ. -/
private theorem distant_count (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r)
    (deg : ∀ x, (neighbours U x).card ≤ Δ) (ha : a ∈ H) (ab : a ∈ B) (ax : a ∉ X)
    (cut : ∀ u ∈ B, ∀ v, U u v → v ∈ B ∨ v ∈ X)
    (far : ∀ u ∈ H \ (B ∪ X), ∀ v ∈ H \ (B ∪ X), ∀ w ∈ H \ (B ∪ X),
      U u v → U v w → u ≠ w → U u w) :
    (H \ (B ∪ X)).card ≤ Δ * X.card := by
  let Y := H \ (B ∪ X)
  let f := label X r
  have parts {u : V} (h : u ∈ Y) : u ∈ H ∧ u ∉ B ∧ u ∉ X := by
    simpa [Y, not_or] using h
  have unused : f a ∉ Y.image f := by
    intro h
    obtain ⟨u, hu, eq⟩ := mem_image.mp h
    obtain ⟨huH, ub, ux⟩ := parts hu
    have ua : u ≠ a := fun e => ub (e.symm ▸ ab)
    exact ub ((same_interval sym ord cut far huH ha ux ax eq ua).1.mpr ab)
  have labels : (Y.image f).card ≤ X.card := by
    have small (u : V) : f u ∈ range (X.card + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))
    have sub : insert (f a) (Y.image f) ⊆ range (X.card + 1) := by
      apply insert_subset (small a)
      intro i hi
      obtain ⟨u, _, rfl⟩ := mem_image.mp hi
      exact small u
    have h := card_le_card sub
    rw [card_insert_of_notMem unused, card_range] at h
    omega
  refine (card_le_mul_card_image Y Δ ?_).trans (Nat.mul_le_mul_left Δ labels)
  intro i hi
  obtain ⟨w, hw, eq⟩ := mem_image.mp hi
  have sub : (Y.filter fun u => f u = i) ⊆ H := (filter_subset _ _).trans sdiff_subset
  have miss : a ∉ Y.filter (fun u => f u = i) :=
    fun h => (parts (mem_filter.mp h).1).2.1 ab
  refine proper_clique_bound sym ord deg sub ⟨w, mem_filter.mpr ⟨hw, eq⟩⟩ ha miss ?_
  intro u hu v hv ne
  obtain ⟨hu, eu⟩ := mem_filter.mp hu
  obtain ⟨hv, ev⟩ := mem_filter.mp hv
  obtain ⟨uh, ub, ux⟩ := parts hu
  obtain ⟨vh, _, vx⟩ := parts hv
  exact (same_interval sym ord cut far uh vh ux vx (eu.trans ev.symm) ne).2 ub

omit [Fintype V] in
private theorem obstruction_size (low : 2 ≤ Δ)
    (bsize : B.card + 1 ≤ 3 * Δ) (xsize : X.card ≤ (3 * Δ - 4) * (Δ - 1))
    (far : (H \ (B ∪ X)).card ≤ Δ * X.card) :
    H.card ≤ 3 * Δ^3 - 4 * Δ^2 + 3 := by
  have part := card_inter_add_card_sdiff H (B ∪ X)
  have bound : (H ∩ (B ∪ X)).card ≤ B.card + X.card :=
    (card_le_card inter_subset_right).trans (card_union_le B X)
  have count : X.card + Δ * X.card ≤ (3 * Δ - 4) * (Δ - 1) * (Δ + 1) := by
    rw [Nat.mul_comm Δ, add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ xsize
  have step : (Δ - 1) * (Δ + 1) + 1 = Δ^2 := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, sq]
    have := Nat.mul_le_mul_left Δ low
    omega
  have factor : (3 * Δ - 4) * (Δ - 1) * (Δ + 1) + (3 * Δ - 4) =
      3 * Δ^3 - 4 * Δ^2 := by
    rw [Nat.mul_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, step, Nat.sub_mul,
      Nat.mul_assoc, ← pow_succ']
  omega

/-- When the terminal set and its complement both have spanning paths,
the terminal capacity is attained above the obstruction bound. -/
theorem bounded_cut (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (H : Finset V) (inside : HasPath U H) (path : HasPath U (univ \ H))
    (Δ : ℕ) (low : 2 ≤ Δ) (deg : ∀ x, (univ.filter (U x)).card ≤ Δ)
    (t : ℕ) (target : cap U H = t) (large : 3 * Δ^3 - 4 * Δ^2 + 4 ≤ t) :
    ∃ E, Orients U E ∧ score E = t := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨R, _, sub, _, _, size⟩ := cap_attained U D o H
  have upper := card_le_card sub
  have degree : ∀ x, (neighbours U x).card ≤ Δ := deg
  rcases clique_or_path sym inside with clique | ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩
  · have small : H.card ≤ Δ + 1 := by
      rcases H.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h]
      have := (card_le_card (clique_neighbours clique hx)).trans (degree x)
      have := card_erase_add_one hx
      omega
    have ge : Δ ≤ Δ^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
    have pos : 1 ≤ 3 * Δ - 4 := by omega
    have h := Nat.mul_le_mul_right (Δ^2) pos
    rw [one_mul, Nat.sub_mul, Nat.mul_assoc, ← pow_succ'] at h
    change Δ^2 ≤ 3 * Δ^3 - 4 * Δ^2 at h
    omega
  obtain ⟨B, X, near, disj, cut, bsize, xsize⟩ := layers sym loopless degree ab bc ac
  by_contra miss
  have far : ∀ d ∈ H \ (B ∪ X), ∀ e ∈ H \ (B ∪ X), ∀ f ∈ H \ (B ∪ X),
      U d e → U e f → d ≠ f → U d f := by
    intro d hd e he f hf de ef df
    by_contra gap
    apply miss
    refine separated_score U sym loopless H path ha hb hc ab bc ac no
      (mem_sdiff.mp hd).1 (mem_sdiff.mp he).1 (mem_sdiff.mp hf).1 de ef df gap ?_ target
    intro u _ adj
    have ub := (near u).mpr adj
    have apart (v : V) (hv : v ∈ H \ (B ∪ X)) : u ≠ v ∧ ¬ U u v :=
      ⟨fun h => (mem_sdiff.mp hv).2 (mem_union.mpr (.inl (h ▸ ub))),
       fun edge => (mem_sdiff.mp hv).2 (mem_union.mpr (cut u ub v edge))⟩
    simp only [not_or]
    exact ⟨(apart d hd).1, (apart e he).1, (apart f hf).1,
      (apart d hd).2, (apart e he).2, (apart f hf).2⟩
  obtain ⟨_, ord⟩ := inside
  have aB := (near a).mpr (.inl rfl)
  have count := distant_count sym ord degree ha aB (disj a aB) cut far
  have := obstruction_size low bsize xsize count
  omega

omit [DecidableEq V] in
/-- In every traceable graph of maximum degree at most Δ, all scores
from 3Δ³ − 4Δ² + 4 through the transitive capacity are attained.
The threshold is a sufficient bound. -/
theorem bounded_degree (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (Δ : ℕ) (low : 2 ≤ Δ) (deg : ∀ x, (univ.filter (U x)).card ≤ Δ)
    (t : ℕ) (large : 3 * Δ^3 - 4 * Δ^2 + 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ E, Orients U E ∧ score E = t := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have total : front r (Fintype.card V) = univ := by
    ext x
    simp [mem_front, lt x]
  obtain ⟨i, cut, target⟩ :=
    prefix_cut ord o (Fintype.card V) t le_rfl (by rwa [total])
  have rest : HasPath U (univ \ front r i) := by
    refine ⟨_, middle_order ord _ i (Fintype.card V) cut le_rfl ?_⟩
    intro x
    simp [mem_front, lt x]
  exact bounded_cut U sym loopless _ ⟨r, front_order ord i cut⟩ rest Δ low deg t target large

end GPInterval.Rank
