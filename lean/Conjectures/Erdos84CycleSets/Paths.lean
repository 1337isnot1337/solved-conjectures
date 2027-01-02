import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Cycle lengths, rims and detours

`cycleLengths G` is the set of lengths of simple cycles. A rim is a cycle whose vertices are numbered
`c 1, …, c h`. The lemmas below replace parts of a rim interval by links, that is by paths with
interior off the rim.
-/

set_option linter.style.header false

open Set SimpleGraph

namespace Erdos84CycleSets

variable {V : Type*} {G H : SimpleGraph V} {A B C W W' : Set V} {u v w x : V} {ℓ m s : ℕ}

/-- The set of lengths of the simple cycles of a graph. -/
def cycleLengths (G : SimpleGraph V) : Set ℕ :=
  {k | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = k}

lemma cycleLengths_mono (h : G ≤ H) : cycleLengths G ⊆ cycleLengths H := by
  rintro k ⟨v, p, hp, rfl⟩
  exact ⟨v, p.mapLe h, hp.mapLe h, by simp⟩

/-- There is a path from `u` to `v` of length `ℓ` with all its vertices in `A`. -/
def PathIn (G : SimpleGraph V) (A : Set V) (u v : V) (ℓ : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = ℓ ∧ ∀ x ∈ p.support, x ∈ A

lemma PathIn.mono (h : PathIn G A u v ℓ) (hA : A ⊆ B) : PathIn G B u v ℓ := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, fun x hx => hA (h3 x hx)⟩

lemma PathIn.mono_graph (h : PathIn G A u v ℓ) (hG : G ≤ H) : PathIn H A u v ℓ := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p.mapLe hG, h1.mapLe hG, by simpa, by simpa using h3⟩

lemma PathIn.cast (h : PathIn G A u v ℓ) (e : ℓ = m) : PathIn G A u v m := e ▸ h

lemma PathIn.left_mem (h : PathIn G A u v ℓ) : u ∈ A := by
  obtain ⟨p, -, -, h3⟩ := h
  exact h3 _ p.start_mem_support

lemma PathIn.right_mem (h : PathIn G A u v ℓ) : v ∈ A := by
  obtain ⟨p, -, -, h3⟩ := h
  exact h3 _ p.end_mem_support

lemma PathIn.refl (h : u ∈ A) : PathIn G A u u 0 :=
  ⟨.nil, .nil, rfl, by simpa using h⟩

lemma PathIn.symm (h : PathIn G A u v ℓ) : PathIn G A v u ℓ := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p.reverse, h1.reverse, by simpa, by simpa using h3⟩

lemma PathIn.append (h : PathIn G A u v ℓ) (h' : PathIn G B v w m) (hd : A ∩ B ⊆ {v}) :
    PathIn G (A ∪ B) u w (ℓ + m) := by
  obtain ⟨p, p1, rfl, p3⟩ := h
  obtain ⟨q, q1, rfl, q3⟩ := h'
  refine ⟨p.append q, ?_, by simp, fun x hx => ?_⟩
  · refine (Walk.isPath_append p q).2 ⟨p1, q1.tail, ?_⟩
    intro x hx hx'
    have h1 : x ∈ q.support := List.mem_of_mem_tail hx'
    have h2 : x = v := hd ⟨p3 x hx, q3 x h1⟩
    have h3 := q1.support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at h3
    exact h3.1 (h2 ▸ hx')
  · rw [Walk.mem_support_append_iff] at hx
    exact hx.imp (p3 x) (q3 x)

lemma PathIn.of_adj (h : G.Adj u v) : PathIn G {u, v} u v 1 :=
  ⟨.cons h .nil, by simp [h.ne], rfl, by simp⟩

/-- Close a path of length at least two by an edge. -/
lemma PathIn.close (h : PathIn G A u v ℓ) (hl : 2 ≤ ℓ) (ha : G.Adj v u) :
    ℓ + 1 ∈ cycleLengths G := by
  obtain ⟨p, p1, rfl, -⟩ := h
  refine ⟨v, .cons ha p, (Walk.cons_isCycle_iff p ha).2 ⟨p1, fun h => ?_⟩, rfl⟩
  have := p1.length_eq_one_of_mem_edges (by rwa [Sym2.eq_swap] at h)
  omega

/-- A link from `u` to `v` of length `s` with interior in `W`. -/
def Link (G : SimpleGraph V) (W : Set V) (u v : V) (s : ℕ) : Prop :=
  u ≠ v ∧ PathIn G (insert u (insert v W)) u v s

lemma Link.symm (h : Link G W u v s) : Link G W v u s :=
  ⟨h.1.symm, by rw [insert_comm]; exact h.2.symm⟩

lemma Link.pos (h : Link G W u v s) : 0 < s := by
  obtain ⟨h1, p, -, rfl, -⟩ := h
  exact Nat.pos_of_ne_zero fun h2 => h1 (Walk.eq_of_length_eq_zero h2)

/-- Join two disjoint paths by a link. -/
lemma PathIn.link (h : PathIn G A u v ℓ) (hl : Link G W v w s) (h' : PathIn G B w x m)
    (hAB : Disjoint A B) (hWA : Disjoint W A) (hWB : Disjoint W B) :
    PathIn G (A ∪ B ∪ W) u x (ℓ + s + m) := by
  have hv := h.right_mem
  have hw := h'.left_mem
  have h1 := h.append hl.2 (fun y hy => by
    rcases hy.2 with h2 | h2 | h2
    · exact h2
    · exact absurd (h2 ▸ hy.1) fun h3 => disjoint_left.1 hAB h3 hw
    · exact absurd hy.1 (disjoint_left.1 hWA h2))
  have h2 := h1.append h' (fun y hy => by
    rcases hy.1 with h2 | h2 | h2 | h2
    · exact absurd hy.2 (disjoint_left.1 hAB h2)
    · exact absurd (h2 ▸ hy.2) (disjoint_left.1 hAB hv)
    · exact h2
    · exact absurd hy.2 (disjoint_left.1 hWB h2))
  refine h2.mono fun y hy => ?_
  rcases hy with (h2 | h2 | h2 | h2) | h2
  · exact .inl (.inl h2)
  · exact .inl (.inl (h2 ▸ hv))
  · exact .inl (.inr (h2 ▸ hw))
  · exact .inr h2
  · exact .inl (.inr h2)

/-- Close a path by a link. -/
lemma PathIn.close_link (h : PathIn G A u v ℓ) (hl : Link G W v u s) (hWA : Disjoint W A)
    (h3 : 3 ≤ ℓ + s) : ℓ + s ∈ cycleLengths G := by
  obtain ⟨p, p1, rfl, p3⟩ := h
  obtain ⟨hne, q, q1, rfl, q3⟩ := hl
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ y _ hy q =>
    rw [Walk.cons_isPath_iff] at q1
    rcases eq_or_ne y u with rfl | hyu
    · have : q.length = 0 := by
        have h1 := q1.1
        cases q with
        | nil => rfl
        | cons _ r => exact absurd r.end_mem_support ((Walk.cons_isPath_iff _ _).1 h1).2
      have h4 : PathIn G A y v p.length := ⟨p, p1, rfl, p3⟩
      have := h4.close (by simp at h3; omega) hy
      simpa [‹q.length = 0›] using this
    · have h5 : (q.append p).IsPath := by
        refine (Walk.isPath_append q p).2 ⟨q1.1, p1.tail, ?_⟩
        intro z hz hz'
        have hzA := p3 z (List.mem_of_mem_tail hz')
        have hnd := p1.support_nodup
        rw [← Walk.cons_tail_support, List.nodup_cons] at hnd
        rcases q3 z (by simp [hz]) with h2 | h2 | h2
        · exact q1.2 (h2 ▸ hz)
        · exact hnd.1 (h2 ▸ hz')
        · exact disjoint_left.1 hWA h2 hzA
      have hql : 0 < q.length := Nat.pos_of_ne_zero fun h2 => hyu (Walk.eq_of_length_eq_zero h2)
      have hpl : 0 < p.length := Nat.pos_of_ne_zero fun h2 => hne (Walk.eq_of_length_eq_zero h2).symm
      have := PathIn.close (A := univ) ⟨q.append p, h5, rfl, fun _ _ => mem_univ _⟩
        (by rw [Walk.length_append]; omega) hy
      rw [Walk.length_append] at this
      convert this using 1
      simp; omega

/-! ## Rims -/

/-- The vertices `c 1, …, c h` form a cycle in this order. -/
structure Rim (G : SimpleGraph V) (c : ℕ → V) (h : ℕ) : Prop where
  three_le : 3 ≤ h
  inj : InjOn c (Icc 1 h)
  adj : ∀ i, 1 ≤ i → i < h → G.Adj (c i) (c (i + 1))
  wrap : G.Adj (c h) (c 1)

/-- Every cycle gives a rim with the same edges. -/
lemma exists_rim {p : G.Walk v v} (hp : p.IsCycle) : Rim G p.getVert p.length where
  three_le := hp.three_le_length
  inj := hp.getVert_injOn.mono fun i hi => hi
  adj i _ hi := p.adj_getVert_succ hi
  wrap := by
    rw [Walk.getVert_length]
    simpa using p.adj_getVert_succ (i := 0) (by have := hp.three_le_length; omega)

/-- The vertices of an interval of a rim. -/
def seg (c : ℕ → V) (a b : ℕ) : Set V := c '' Icc a b

variable {c : ℕ → V} {h : ℕ}

lemma seg_subset {a b a' b' : ℕ} (h1 : a' ≤ a) (h2 : b ≤ b') : seg c a b ⊆ seg c a' b' :=
  image_mono (Icc_subset_Icc h1 h2)

lemma Rim.disjoint (hr : Rim G c h) {a b a' b' : ℕ} (h1 : 1 ≤ a) (h2 : b < a') (h3 : b' ≤ h) :
    Disjoint (seg c a b) (seg c a' b') := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
  simp only [mem_Icc] at hi hj
  have := hr.inj (show j ∈ Icc 1 h from ⟨by omega, by omega⟩)
    (show i ∈ Icc 1 h from ⟨by omega, by omega⟩) hij
  omega

lemma Rim.disjoint' (hr : Rim G c h) {a b a' b' : ℕ} (h1 : 1 ≤ a') (h2 : b' < a) (h3 : b ≤ h) :
    Disjoint (seg c a b) (seg c a' b') := (hr.disjoint h1 h2 h3).symm

lemma Rim.path (hr : Rim G c h) {a b : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ h) :
    PathIn G (seg c a b) (c a) (c b) (b - a) := by
  induction b, h2 using Nat.le_induction with
  | base => exact (PathIn.refl (G := G) (show c a ∈ seg c a a from ⟨a, by simp⟩)).cast (by omega)
  | succ b hab ih =>
    have h4 := (ih (by omega)).append (PathIn.of_adj (hr.adj b (by omega) (by omega))) (by
      rintro _ ⟨⟨i, hi, rfl⟩, h5 | h5⟩
      · exact h5
      · simp only [mem_Icc] at hi
        have := hr.inj (show i ∈ Icc 1 h from ⟨by omega, by omega⟩)
          (show b + 1 ∈ Icc 1 h from ⟨by omega, by omega⟩) h5
        omega)
    refine (h4.cast (by omega)).mono ?_
    rintro _ (⟨i, hi, rfl⟩ | rfl | rfl)
    · exact ⟨i, ⟨hi.1, by have := hi.2; omega⟩, rfl⟩
    · exact ⟨b, ⟨hab, by omega⟩, rfl⟩
    · exact ⟨b + 1, ⟨by omega, le_rfl⟩, rfl⟩

lemma Rim.path' (hr : Rim G c h) {a b : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ h) :
    PathIn G (seg c a b) (c b) (c a) (b - a) := (hr.path h1 h2 h3).symm

lemma seg_ne_of_disjoint (hW : Disjoint W (seg c 1 h)) {a b : ℕ} (h1 : 1 ≤ a) (h2 : b ≤ h) :
    Disjoint W (seg c a b) := hW.mono_right (seg_subset h1 h2)

lemma Rim.reflect (hr : Rim G c h) : Rim G (fun i => c (h + 1 - i)) h := by
  have := hr.three_le
  refine ⟨hr.three_le, fun i hi j hj hij => ?_, fun i h1 h2 => ?_, ?_⟩
  · simp only [mem_Icc] at hi hj
    have := hr.inj (show h + 1 - i ∈ Icc 1 h from ⟨by omega, by omega⟩)
      (show h + 1 - j ∈ Icc 1 h from ⟨by omega, by omega⟩) hij
    omega
  · have := (hr.adj (h - i) (by omega) (by omega)).symm
    simpa only [show h - i + 1 = h + 1 - i by omega, show h + 1 - (i + 1) = h - i by omega]
      using this
  · simpa using hr.wrap.symm

/-! ## Detours through one interval of the rim -/

/-- Close the disjointness goals between rim intervals and link interiors. -/
macro "tour_disj" : tactic => `(tactic| (
  try simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  repeat' apply And.intro
  all_goals first
    | assumption
    | (apply Disjoint.symm; assumption)
    | (refine Rim.disjoint ‹_› ?_ ?_ ?_ <;> omega)
    | (refine Rim.disjoint' ‹_› ?_ ?_ ?_ <;> omega)
    | (refine seg_ne_of_disjoint ‹_› ?_ ?_ <;> omega)
    | (refine (seg_ne_of_disjoint ‹_› ?_ ?_).symm <;> omega)))

macro "tour_sub" : tactic => `(tactic| (
  simp only [Set.union_subset_iff]
  repeat' apply And.intro
  all_goals first
    | (refine (seg_subset ?_ ?_).trans Set.subset_union_left <;> omega)
    | (intro x hx; simp [hx])))

section Tours

variable {W₁ W₂ W₃ W₄ : Set V} {lo hi a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℕ}

/-- One link. -/
lemma Rim.tour_one (hr : Rim G c h) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (h1 : Link G W₁ (c a₁) (c b₁) s) (d1 : Disjoint W₁ (seg c 1 h))
    (o1 : lo ≤ a₁) (o2 : a₁ < b₁) (o3 : b₁ ≤ hi) :
    PathIn G (seg c lo hi ∪ W₁) (c lo) (c hi) (a₁ - lo + s + (hi - b₁)) := by
  have p1 := hr.path (a := lo) (b := a₁) hlo o1 (by omega)
  have p2 := hr.path (a := b₁) (b := hi) (by omega) o3 hhi
  exact (p1.link h1 p2 (by tour_disj) (by tour_disj) (by tour_disj)).mono (by tour_sub)

/-- Two crossing links. -/
lemma Rim.tour_cross (hr : Rim G c h) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (h1 : Link G W₁ (c a₁) (c b₁) s) (h2 : Link G W₂ (c a₂) (c b₂) s)
    (d1 : Disjoint W₁ (seg c 1 h)) (d2 : Disjoint W₂ (seg c 1 h)) (d12 : Disjoint W₁ W₂)
    (o1 : lo ≤ a₁) (o2 : a₁ < a₂) (o3 : a₂ ≤ b₁) (o4 : b₁ < b₂) (o5 : b₂ ≤ hi) :
    PathIn G (seg c lo hi ∪ (W₁ ∪ W₂)) (c lo) (c hi)
      (a₁ - lo + s + (b₁ - a₂) + s + (hi - b₂)) := by
  have p1 := hr.path (a := lo) (b := a₁) hlo o1 (by omega)
  have p2 := hr.path' (a := a₂) (b := b₁) (by omega) o3 (by omega)
  have p3 := hr.path (a := b₂) (b := hi) (by omega) o5 hhi
  have q1 := p1.link h1 p2 (by tour_disj) (by tour_disj) (by tour_disj)
  exact (q1.link h2 p3 (by tour_disj) (by tour_disj) (by tour_disj)).mono (by tour_sub)

/-- Two crossing links and a third link strictly inside both of them. -/
lemma Rim.tour_three (hr : Rim G c h) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (h1 : Link G W₁ (c a₁) (c b₁) s) (h2 : Link G W₂ (c a₂) (c b₂) s)
    (h3 : Link G W₃ (c a₃) (c b₃) s)
    (d1 : Disjoint W₁ (seg c 1 h)) (d2 : Disjoint W₂ (seg c 1 h)) (d3 : Disjoint W₃ (seg c 1 h))
    (d12 : Disjoint W₁ W₂) (d13 : Disjoint W₁ W₃) (d23 : Disjoint W₂ W₃)
    (o1 : lo ≤ a₁) (o2 : a₁ < a₂) (o3 : a₂ < a₃) (o4 : a₃ < b₃) (o5 : b₃ < b₁) (o6 : b₁ < b₂)
    (o7 : b₂ ≤ hi) :
    PathIn G (seg c lo hi ∪ (W₁ ∪ W₂ ∪ W₃)) (c lo) (c hi)
      (a₁ - lo + s + (b₁ - b₃) + s + (a₃ - a₂) + s + (hi - b₂)) := by
  have p1 := hr.path (a := lo) (b := a₁) hlo o1 (by omega)
  have p2 := hr.path' (a := b₃) (b := b₁) (by omega) o5.le (by omega)
  have p3 := hr.path' (a := a₂) (b := a₃) (by omega) o3.le (by omega)
  have p4 := hr.path (a := b₂) (b := hi) (by omega) o7 hhi
  have q1 := p1.link h1 p2 (by tour_disj) (by tour_disj) (by tour_disj)
  have q2 := q1.link h3.symm p3 (by tour_disj) (by tour_disj) (by tour_disj)
  exact (q2.link h2 p4 (by tour_disj) (by tour_disj) (by tour_disj)).mono (by tour_sub)

/-- A nested pair `1 ⊃ 2` and a crossing pair `3, 4` to its right. -/
lemma Rim.tour_four (hr : Rim G c h) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (h1 : Link G W₁ (c a₁) (c b₁) s) (h2 : Link G W₂ (c a₂) (c b₂) s)
    (h3 : Link G W₃ (c a₃) (c b₃) s) (h4 : Link G W₄ (c a₄) (c b₄) s)
    (d1 : Disjoint W₁ (seg c 1 h)) (d2 : Disjoint W₂ (seg c 1 h)) (d3 : Disjoint W₃ (seg c 1 h))
    (d4 : Disjoint W₄ (seg c 1 h)) (d12 : Disjoint W₁ W₂) (d13 : Disjoint W₁ W₃)
    (d14 : Disjoint W₁ W₄) (d23 : Disjoint W₂ W₃) (d24 : Disjoint W₂ W₄) (d34 : Disjoint W₃ W₄)
    (o1 : lo ≤ a₁) (o2 : a₁ < a₂) (o3 : a₂ < a₃) (o4 : a₃ < a₄) (o5 : a₄ < b₂) (o6 : b₂ < b₁)
    (o7 : b₁ < b₃) (o8 : b₃ < b₄) (o9 : b₄ ≤ hi) :
    PathIn G (seg c lo hi ∪ (W₁ ∪ W₂ ∪ W₃ ∪ W₄)) (c lo) (c hi)
      (a₁ - lo + s + (b₃ - b₁) + s + (a₃ - a₂) + s + (b₂ - a₄) + s + (hi - b₄)) := by
  have p1 := hr.path (a := lo) (b := a₁) hlo o1 (by omega)
  have p2 := hr.path (a := b₁) (b := b₃) (by omega) o7.le (by omega)
  have p3 := hr.path' (a := a₂) (b := a₃) (by omega) o3.le (by omega)
  have p4 := hr.path' (a := a₄) (b := b₂) (by omega) o5.le (by omega)
  have p5 := hr.path (a := b₄) (b := hi) (by omega) o9 hhi
  have q1 := p1.link h1 p2 (by tour_disj) (by tour_disj) (by tour_disj)
  have q2 := q1.link h3.symm p3 (by tour_disj) (by tour_disj) (by tour_disj)
  have q3 := q2.link h2 p4 (by tour_disj) (by tour_disj) (by tour_disj)
  exact (q3.link h4 p5 (by tour_disj) (by tour_disj) (by tour_disj)).mono (by tour_sub)

/-- A nested pair `1 ⊃ 2` and a crossing pair `3, 4` to its left. -/
lemma Rim.tour_four_left (hr : Rim G c h) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (h1 : Link G W₁ (c a₁) (c b₁) s) (h2 : Link G W₂ (c a₂) (c b₂) s)
    (h3 : Link G W₃ (c a₃) (c b₃) s) (h4 : Link G W₄ (c a₄) (c b₄) s)
    (d1 : Disjoint W₁ (seg c 1 h)) (d2 : Disjoint W₂ (seg c 1 h)) (d3 : Disjoint W₃ (seg c 1 h))
    (d4 : Disjoint W₄ (seg c 1 h)) (d12 : Disjoint W₁ W₂) (d13 : Disjoint W₁ W₃)
    (d14 : Disjoint W₁ W₄) (d23 : Disjoint W₂ W₃) (d24 : Disjoint W₂ W₄) (d34 : Disjoint W₃ W₄)
    (o1 : lo ≤ a₃) (o2 : a₃ < a₄) (o3 : a₄ < a₁) (o4 : a₁ < a₂) (o5 : a₂ < b₃) (o6 : b₃ < b₄)
    (o7 : b₄ < b₂) (o8 : b₂ < b₁) (o9 : b₁ ≤ hi) :
    PathIn G (seg c lo hi ∪ (W₁ ∪ W₂ ∪ W₃ ∪ W₄)) (c lo) (c hi)
      (a₃ - lo + s + (b₃ - a₂) + s + (b₂ - b₄) + s + (a₁ - a₄) + s + (hi - b₁)) := by
  have p1 := hr.path (a := lo) (b := a₃) hlo o1 (by omega)
  have p2 := hr.path' (a := a₂) (b := b₃) (by omega) o5.le (by omega)
  have p3 := hr.path' (a := b₄) (b := b₂) (by omega) o7.le (by omega)
  have p4 := hr.path (a := a₄) (b := a₁) (by omega) o3.le (by omega)
  have p5 := hr.path (a := b₁) (b := hi) (by omega) o9 hhi
  have q1 := p1.link h3 p2 (by tour_disj) (by tour_disj) (by tour_disj)
  have q2 := q1.link h2 p3 (by tour_disj) (by tour_disj) (by tour_disj)
  have q3 := q2.link h4.symm p4 (by tour_disj) (by tour_disj) (by tour_disj)
  exact (q3.link h1 p5 (by tour_disj) (by tour_disj) (by tour_disj)).mono (by tour_sub)

/-- A nested pair `1 ⊃ 2` and a nested pair `3 ⊃ 4` to its left. -/
lemma Rim.tour_four_nested_left (hr : Rim G c h) (hlo : 1 ≤ lo) (hhi : hi ≤ h)
    (h1 : Link G W₁ (c a₁) (c b₁) s) (h2 : Link G W₂ (c a₂) (c b₂) s)
    (h3 : Link G W₃ (c a₃) (c b₃) s) (h4 : Link G W₄ (c a₄) (c b₄) s)
    (d1 : Disjoint W₁ (seg c 1 h)) (d2 : Disjoint W₂ (seg c 1 h)) (d3 : Disjoint W₃ (seg c 1 h))
    (d4 : Disjoint W₄ (seg c 1 h)) (d12 : Disjoint W₁ W₂) (d13 : Disjoint W₁ W₃)
    (d14 : Disjoint W₁ W₄) (d23 : Disjoint W₂ W₃) (d24 : Disjoint W₂ W₄) (d34 : Disjoint W₃ W₄)
    (o1 : lo ≤ a₃) (o2 : a₃ < a₄) (o3 : a₄ < a₁) (o4 : a₁ < a₂) (o5 : a₂ < b₄) (o6 : b₄ < b₃)
    (o7 : b₃ < b₂) (o8 : b₂ < b₁) (o9 : b₁ ≤ hi) :
    PathIn G (seg c lo hi ∪ (W₁ ∪ W₂ ∪ W₃ ∪ W₄)) (c lo) (c hi)
      (a₃ - lo + s + (b₂ - b₃) + s + (b₄ - a₂) + s + (a₁ - a₄) + s + (hi - b₁)) := by
  have p1 := hr.path (a := lo) (b := a₃) hlo o1 (by omega)
  have p2 := hr.path (a := b₃) (b := b₂) (by omega) o7.le (by omega)
  have p3 := hr.path (a := a₂) (b := b₄) (by omega) o5.le (by omega)
  have p4 := hr.path (a := a₄) (b := a₁) (by omega) o3.le (by omega)
  have p5 := hr.path (a := b₁) (b := hi) (by omega) o9 hhi
  have q1 := p1.link h3 p2 (by tour_disj) (by tour_disj) (by tour_disj)
  have q2 := q1.link h2.symm p3 (by tour_disj) (by tour_disj) (by tour_disj)
  have q3 := q2.link h4.symm p4 (by tour_disj) (by tour_disj) (by tour_disj)
  exact (q3.link h1 p5 (by tour_disj) (by tour_disj) (by tour_disj)).mono (by tour_sub)

/-- The cycle formed by two links of a cut and the two rim intervals between their endpoints. -/
lemma Rim.pair_cycle (hr : Rim G c h) {j : ℕ}
    (h1 : Link G W₁ (c a₁) (c b₁) s) (h2 : Link G W₂ (c a₂) (c b₂) s)
    (d1 : Disjoint W₁ (seg c 1 h)) (d2 : Disjoint W₂ (seg c 1 h)) (d12 : Disjoint W₁ W₂)
    (o1 : 1 ≤ a₁) (o2 : a₁ ≤ j) (o3 : j < b₁) (o4 : b₁ ≤ h) (o5 : 1 ≤ a₂) (o6 : a₂ ≤ j)
    (o7 : j < b₂) (o8 : b₂ ≤ h) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    (max a₁ a₂ - min a₁ a₂) + (max b₁ b₂ - min b₁ b₂) + 2 * s ∈ cycleLengths G := by
  have p1 : PathIn G (seg c (min a₁ a₂) (max a₁ a₂)) (c a₂) (c a₁) (max a₁ a₂ - min a₁ a₂) := by
    have := hr.path (a := min a₁ a₂) (b := max a₁ a₂) (by omega) (by omega) (by omega)
    rcases le_total a₁ a₂ with h | h
    · rw [min_eq_left h, max_eq_right h] at this ⊢; exact this.symm
    · rw [min_eq_right h, max_eq_left h] at this ⊢; exact this
  have p2 : PathIn G (seg c (min b₁ b₂) (max b₁ b₂)) (c b₁) (c b₂) (max b₁ b₂ - min b₁ b₂) := by
    have := hr.path (a := min b₁ b₂) (b := max b₁ b₂) (by omega) (by omega) (by omega)
    rcases le_total b₁ b₂ with h | h
    · rw [min_eq_left h, max_eq_right h] at this ⊢; exact this
    · rw [min_eq_right h, max_eq_left h] at this ⊢; exact this.symm
  have q := p1.link h1 p2 (hr.disjoint (by omega) (by omega) (by omega))
    (by tour_disj) (by tour_disj)
  have hs := h1.pos
  have := q.close_link h2.symm (by tour_disj) (by omega)
  convert this using 1
  omega

end Tours

end Erdos84CycleSets
