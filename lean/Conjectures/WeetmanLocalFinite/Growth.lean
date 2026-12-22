import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The growth of spheres

`LocalLinks G v k q` says, inside `G` itself, that all links have `v` vertices, degree `k`, `q - 1`
common neighbours for adjacent vertices and one for distinct nonadjacent vertices. A root `o` is
fixed, and the level of a vertex `x` is `G.dist o x`.

For an outward edge `xy` the lower common neighbours are those at the distance of `x`. They split
into cliques, `cls o x y w`. The states of level `i` are the triples `(x, y, B)` with `xy` an
outward edge from level `i` and `B` a largest class. The defect of `xy` is the number of lower
common neighbours outside a largest class. `card_states_succ_le` is the recurrence for the number
of states with a given defect, and `summable_sphere` the resulting bound on the spheres.
-/

open Finset

noncomputable section

open scoped Classical

namespace WeetmanLocalFinite

variable {V : Type*} {G : SimpleGraph V}

/-- Local parameters, written with neighbourhoods in `G`. -/
structure LocalLinks (G : SimpleGraph V) [G.LocallyFinite] (v k q : ℕ) : Prop where
  deg : ∀ x, #(G.neighborFinset x) = v
  edge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k
  tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) + 1 = q
  ex : ∀ x a b, G.Adj x a → G.Adj x b → a ≠ b → ¬ G.Adj a b →
    ∃ w, G.Adj x w ∧ G.Adj a w ∧ G.Adj b w
  un : ∀ x a b u w, G.Adj x a → G.Adj x b → G.Adj x u → G.Adj x w → u ≠ w →
    G.Adj a u → G.Adj a w → G.Adj b u → G.Adj b w → a = b ∨ G.Adj a b

/-! ### Distances from the root -/

theorem dist_le_succ (hc : G.Connected) (o : V) {a b : V} (h : G.Adj a b) :
    G.dist o b ≤ G.dist o a + 1 := by
  have := hc.dist_triangle (u := o) (v := a) (w := b)
  rwa [SimpleGraph.dist_eq_one_iff_adj.2 h] at this

theorem exists_pred (hc : G.Connected) (o : V) {x : V} (hx : 1 ≤ G.dist o x) :
    ∃ p, G.Adj p x ∧ G.dist o p + 1 = G.dist o x := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x o
  cases w with
  | nil => simp at hx
  | cons h t =>
    rename_i p
    refine ⟨p, h.symm, ?_⟩
    have h1 := SimpleGraph.dist_le t
    have h2 := dist_le_succ hc o h.symm
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hw
    rw [SimpleGraph.dist_comm] at h1
    omega

/-- Balls in a connected locally finite graph are finite. (The same statement is
`finite_setOf_dist_le` in the percolation files taken from Lean Pool; the proof here is
separate.) -/
theorem finite_ball [G.LocallyFinite] (hc : G.Connected) (o : V) (n : ℕ) :
    {x | G.dist o x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton o).subset fun x hx => ?_
    exact (hc.dist_eq_zero_iff.1 (Nat.le_zero.1 hx)).symm
  | succ n ih =>
    refine (ih.union (ih.biUnion fun u _ => (G.neighborSet u).toFinite)).subset fun x hx => ?_
    by_cases h : G.dist o x ≤ n
    · exact Or.inl h
    · obtain ⟨p, hp, hd⟩ := exists_pred hc o (by omega : 1 ≤ G.dist o x)
      refine Or.inr (Set.mem_biUnion (?_ : G.dist o p ≤ n) hp)
      have : G.dist o x ≤ n + 1 := hx
      omega

section

variable [G.LocallyFinite]

/-- The sphere of radius `i` about `o`. -/
def sphere (hc : G.Connected) (o : V) (i : ℕ) : Finset V :=
  ((finite_ball hc o i).subset (fun _ hx => le_of_eq hx : {x | G.dist o x = i} ⊆ _)).toFinset

theorem mem_sphere (hc : G.Connected) {o x : V} {i : ℕ} : x ∈ sphere hc o i ↔ G.dist o x = i := by
  simp [sphere]

/-- The lower common neighbours of `x, y`: those at the distance of `x` from `o`. -/
def lower (o x y : V) : Finset V :=
  {w ∈ G.neighborFinset x ∩ G.neighborFinset y | G.dist o w = G.dist o x}

theorem mem_lower {o x y w : V} :
    w ∈ lower (G := G) o x y ↔ G.Adj x w ∧ G.Adj y w ∧ G.dist o w = G.dist o x := by
  simp [lower, and_assoc]

/-- Equal or adjacent. -/
def Near (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

omit [G.LocallyFinite] in
theorem Near.symm {a b : V} (h : Near G a b) : Near G b a :=
  h.imp Eq.symm SimpleGraph.Adj.symm

/-- The lower part of the clique of `w` among the common neighbours of `x, y`. -/
def cls (o x y w : V) : Finset V := {a ∈ lower (G := G) o x y | Near G a w}

theorem mem_cls {o x y w a : V} :
    a ∈ cls (G := G) o x y w ↔ a ∈ lower (G := G) o x y ∧ Near G a w := by
  simp [cls]

/-- The size of a largest class. -/
def top (o x y : V) : ℕ := (lower (G := G) o x y).sup fun w => #(cls (G := G) o x y w)

/-- The number of lower common neighbours outside a largest class. -/
def defect (o x y : V) : ℕ := #(lower (G := G) o x y) - top (G := G) o x y

variable {v k q : ℕ}

theorem LocalLinks.near_trans (h : LocalLinks G v k q) {x y a b c : V} (hxy : G.Adj x y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxb : G.Adj x b) (hyb : G.Adj y b)
    (hxc : G.Adj x c) (hyc : G.Adj y c) (h1 : Near G a b) (h2 : Near G b c) : Near G a c := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  exact h.un x a c y b hxa hxc hxy hxb hyb.ne hya.symm h1 hyc.symm h2.symm

theorem LocalLinks.cls_eq (h : LocalLinks G v k q) {o x y w w' : V} (hxy : G.Adj x y)
    (hw : G.Adj x w) (hw2 : G.Adj y w) (hw' : G.Adj x w') (hw2' : G.Adj y w')
    (hn : Near G w w') : cls (G := G) o x y w = cls (G := G) o x y w' := by
  ext a
  simp only [mem_cls, and_congr_right_iff]
  intro ha
  rw [mem_lower] at ha
  exact ⟨fun h1 => h.near_trans hxy ha.1 ha.2.1 hw hw2 hw' hw2' h1 hn,
    fun h1 => h.near_trans hxy ha.1 ha.2.1 hw' hw2' hw hw2 h1 hn.symm⟩

theorem LocalLinks.card_cls_le_top (h : LocalLinks G v k q) {o x y w : V} (hxy : G.Adj x y)
    (hw : G.Adj x w) (hw2 : G.Adj y w) : #(cls (G := G) o x y w) ≤ top (G := G) o x y := by
  rcases (cls (G := G) o x y w).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0]; simp
  · obtain ⟨ha1, ha2⟩ := mem_cls.1 ha
    have ha3 := mem_lower.1 ha1
    rw [← h.cls_eq hxy ha3.1 ha3.2.1 hw hw2 ha2]
    exact le_sup (f := fun w => #(cls (G := G) o x y w)) ha1

theorem top_le (o x y : V) : top (G := G) o x y ≤ #(lower (G := G) o x y) :=
  Finset.sup_le fun _ _ => card_le_card (filter_subset _ _)

/-- An outward edge that does not start at the root has a lower common neighbour. -/
theorem LocalLinks.lower_nonempty (h : LocalLinks G v k q) (hc : G.Connected) {o x y : V}
    (hx : 1 ≤ G.dist o x) (hxy : G.Adj x y) (hy : G.dist o y = G.dist o x + 1) :
    (lower (G := G) o x y).Nonempty := by
  obtain ⟨p, hp, hd⟩ := exists_pred hc o hx
  have hne : p ≠ y := by rintro rfl; omega
  have hna : ¬ G.Adj p y := fun hh => by have := dist_le_succ hc o hh; omega
  obtain ⟨w, h1, h2, h3⟩ := h.ex x p y hp.symm hxy hne hna
  have e1 := dist_le_succ hc o h2
  have e2 := dist_le_succ hc o h3.symm
  exact ⟨w, mem_lower.2 ⟨h1, h3, by omega⟩⟩

/-! ### The matching along a geodesic step -/

/-- The matching lemma, restricted to lower points. For `p → x → y` with common neighbour `w` of
`p, y` in the link of `x`, the lower points of `px` off the class of `w` go injectively to lower
points of `xy` off the class of `w`. -/
theorem LocalLinks.matching (h : LocalLinks G v k q) (hc : G.Connected) {o p x y w : V}
    (hpx : G.Adj p x) (hxy : G.Adj x y) (hp : G.dist o p + 1 = G.dist o x)
    (hy : G.dist o y = G.dist o x + 1) (hxw : G.Adj x w) (hpw : G.Adj p w) (hyw : G.Adj y w) :
    ∃ f : V → V, Set.InjOn f (lower (G := G) o p x \ cls (G := G) o p x w) ∧
      ∀ a ∈ lower (G := G) o p x \ cls (G := G) o p x w,
        f a ∈ lower (G := G) o x y ∧ G.Adj a (f a) ∧ ¬ Near G (f a) w := by
  have hw : G.dist o w = G.dist o x := by
    have e1 := dist_le_succ hc o hpw
    have e2 := dist_le_succ hc o hyw.symm
    omega
  have hex : ∀ a, ∃ b, a ∈ lower (G := G) o p x \ cls (G := G) o p x w →
      b ∈ lower (G := G) o x y ∧ G.Adj a b ∧ ¬ Near G b w := by
    intro a
    by_cases ha : a ∈ lower (G := G) o p x \ cls (G := G) o p x w
    swap
    · exact ⟨a, fun hh => absurd hh ha⟩
    rw [mem_sdiff, mem_cls, not_and] at ha
    have ha' := mem_lower.1 ha.1
    have hn := ha.2 ha.1
    have hay : a ≠ y := by rintro rfl; omega
    have hay' : ¬ G.Adj a y := fun hh => by have := dist_le_succ hc o hh; omega
    obtain ⟨b, h1, h2, h3⟩ := h.ex x a y ha'.2.1 hxy hay hay'
    have e1 := dist_le_succ hc o h2
    have e2 := dist_le_succ hc o h3.symm
    refine ⟨b, fun _ => ⟨mem_lower.2 ⟨h1, h3, by omega⟩, h2, ?_⟩⟩
    rintro (rfl | hbw)
    · exact hn (Or.inr h2)
    · -- `a, w` have the two common neighbours `p` and `b`
      have hpb : p ≠ b := by rintro rfl; omega
      exact hn (h.un x a w p b ha'.2.1 hxw hpx.symm h1 hpb ha'.1.symm h2 hpw.symm hbw.symm)
  choose f hf using hex
  refine ⟨f, ?_, hf⟩
  intro a ha b hb hab
  rw [← coe_sdiff, mem_coe] at ha hb
  by_contra hne
  obtain ⟨f1, f2, f3⟩ := hf a ha
  obtain ⟨g1, g2, g3⟩ := hf b hb
  have ha' := mem_lower.1 (mem_sdiff.1 ha).1
  have hb' := mem_lower.1 (mem_sdiff.1 hb).1
  have f1' := mem_lower.1 f1
  rcases h.un x p (f a) a b hpx.symm f1'.1 ha'.2.1 hb'.2.1 hne ha'.1 hb'.1 f2.symm
    (hab ▸ g2.symm) with h1 | h1
  · have := f1'.2.2; rw [← h1] at this; omega
  · -- `f a` would be the common neighbour `w` of `p, y`
    have hfw : f a ≠ w := fun hh => f3 (Or.inl hh)
    rcases h.un x p y (f a) w hpx.symm hxy f1'.1 hxw hfw h1 hpw f1'.2.1 hyw with h2 | h2
    · subst h2; omega
    · have := dist_le_succ hc o h2; omega

/-- Inequality (2) with the classes of the witness. -/
theorem LocalLinks.off_class_le (h : LocalLinks G v k q) (hc : G.Connected) {o p x y w : V}
    (hpx : G.Adj p x) (hxy : G.Adj x y) (hp : G.dist o p + 1 = G.dist o x)
    (hy : G.dist o y = G.dist o x + 1) (hxw : G.Adj x w) (hpw : G.Adj p w) (hyw : G.Adj y w) :
    #(lower (G := G) o p x) - #(cls (G := G) o p x w)
      ≤ #(lower (G := G) o x y) - #(cls (G := G) o x y w) := by
  obtain ⟨f, hinj, hf⟩ := h.matching hc hpx hxy hp hy hxw hpw hyw
  have hs : ∀ a b, cls (G := G) o a b w ⊆ lower (G := G) o a b := fun _ _ => filter_subset _ _
  rw [← card_sdiff_of_subset (hs _ _), ← card_sdiff_of_subset (hs _ _)]
  refine card_le_card_of_injOn f (fun a ha => ?_) (by simpa using hinj)
  have := hf a (by simpa using ha)
  simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_cls]
  exact ⟨this.1, fun hh => this.2.2 hh.2⟩

/-- If every edge into `x` has defect at least that of `xy`, some predecessor of `x` has its
witness in the given largest class `B`. -/
theorem LocalLinks.exists_witness (h : LocalLinks G v k q) (hc : G.Connected) {o x y : V}
    {B : Finset V} (hx : 1 ≤ G.dist o x) (hxy : G.Adj x y) (hy : G.dist o y = G.dist o x + 1)
    (hB : B ⊆ lower (G := G) o x y) (hBt : #B = top (G := G) o x y)
    (hdef : ∀ p, G.Adj p x → G.dist o p + 1 = G.dist o x →
      defect (G := G) o x y ≤ defect (G := G) o p x) :
    ∃ p w, G.Adj p x ∧ G.dist o p + 1 = G.dist o x ∧ G.Adj x w ∧ G.Adj p w ∧ G.Adj y w ∧
      w ∈ B := by
  by_contra! hcon
  obtain ⟨p, hpx, hp⟩ := exists_pred hc o hx
  have hne : p ≠ y := by rintro rfl; omega
  have hna : ¬ G.Adj p y := fun hh => by have := dist_le_succ hc o hh; omega
  obtain ⟨w, hxw, hpw, hyw⟩ := h.ex x p y hpx.symm hxy hne hna
  have hwB := hcon p w hpx hp hxw hpw hyw
  have hw : G.dist o w = G.dist o x := by
    have e1 := dist_le_succ hc o hpw
    have e2 := dist_le_succ hc o hyw.symm
    omega
  obtain ⟨f, hinj, hf⟩ := h.matching hc hpx hxy hp hy hxw hpw hyw
  have hsub : insert w ((lower (G := G) o p x \ cls (G := G) o p x w).image f)
      ⊆ lower (G := G) o x y \ B := by
    intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · exact mem_sdiff.2 ⟨mem_lower.2 ⟨hxw, hyw, hw⟩, hwB⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      obtain ⟨f1, f2, -⟩ := hf a ha
      have f1' := mem_lower.1 f1
      have ha' := mem_lower.1 (mem_sdiff.1 ha).1
      exact mem_sdiff.2 ⟨f1, hcon a (f a) ha'.2.1.symm (by omega) f1'.1 f2 f1'.2.1⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem, card_image_of_injOn (by simpa using hinj), card_sdiff_of_subset hB,
    card_sdiff_of_subset (fun _ ha => (mem_cls.1 ha).1)] at h1
  · have h2 := hdef p hpx hp
    have h3 := h.card_cls_le_top (o := o) hpx hpw hxw
    have h4 := top_le (G := G) o p x
    simp only [defect] at h2
    omega
  · intro hh
    obtain ⟨a, ha, he⟩ := mem_image.1 hh
    exact (hf a ha).2.2 (Or.inl he)

/-! ### States -/

/-- The states of level `i`: triples `(x, y, B)` where `xy` is an edge from level `i` to level
`i + 1` and `B` is a largest class of lower common neighbours. -/
def states (hc : G.Connected) (o : V) (i : ℕ) : Finset (V × V × Finset V) :=
  (sphere hc o i).biUnion fun x => (G.neighborFinset x).biUnion fun y =>
    ((lower (G := G) o x y).filter fun w => G.dist o y = i + 1 ∧
      #(cls (G := G) o x y w) = top (G := G) o x y).image fun w => (x, y, cls (G := G) o x y w)

theorem mem_states (hc : G.Connected) {o x y : V} {B : Finset V} {i : ℕ} :
    (x, y, B) ∈ states hc o i ↔ G.dist o x = i ∧ G.Adj x y ∧ G.dist o y = i + 1 ∧
      #B = top (G := G) o x y ∧ ∃ w ∈ lower (G := G) o x y, B = cls (G := G) o x y w := by
  simp only [states, mem_biUnion, mem_sphere, SimpleGraph.mem_neighborFinset, mem_image, mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x, h1, y, h2, w, ⟨h3, h4, h5⟩, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h4, h5, w, h3, rfl⟩
  · rintro ⟨h1, h2, h3, h4, w, h5, rfl⟩
    exact ⟨x, h1, y, h2, w, ⟨h5, h3, h4⟩, rfl, rfl, rfl⟩

/-- Every outward edge that does not start at the root carries a state. -/
theorem LocalLinks.exists_state (h : LocalLinks G v k q) (hc : G.Connected) {o x y : V}
    (hx : 1 ≤ G.dist o x) (hxy : G.Adj x y) (hy : G.dist o y = G.dist o x + 1) :
    ∃ B, (x, y, B) ∈ states hc o (G.dist o x) := by
  obtain ⟨w, hw, hw'⟩ := exists_mem_eq_sup _ (h.lower_nonempty hc hx hxy hy)
    (fun w => #(cls (G := G) o x y w))
  exact ⟨cls (G := G) o x y w, (mem_states hc).2 ⟨rfl, hxy, hy, hw'.symm, w, hw, rfl⟩⟩

/-- The states of level `i` and defect `d`. -/
def statesAt (hc : G.Connected) (o : V) (i d : ℕ) : Finset (V × V × Finset V) :=
  {e ∈ states hc o i | defect (G := G) o e.1 e.2.1 = d}

/-- The transitions between states: the same witness `w` defines both classes. -/
def Step (G : SimpleGraph V) [G.LocallyFinite] (o : V) (e e' : V × V × Finset V) : Prop :=
  e'.1 = e.2.1 ∧ ∃ w, G.Adj e.2.1 w ∧ G.Adj e.1 w ∧ G.Adj e'.2.1 w ∧
    e.2.2 = cls (G := G) o e.1 e.2.1 w ∧ e'.2.2 = cls (G := G) o e'.1 e'.2.1 w

/-- A state all of whose predecessor edges have defect at least its own receives total weight at
least one, where a state with class `I` sends weight `1 / (|I| + 1)` along each transition. -/
theorem LocalLinks.one_le_incoming (h : LocalLinks G v k q) (hc : G.Connected) {o : V} {i d : ℕ}
    (hi : 1 ≤ i) {e : V × V × Finset V} (he : e ∈ statesAt hc o (i + 1) d)
    (hdef : ∀ p, G.Adj p e.1 → G.dist o p = i → d ≤ defect (G := G) o p e.1) :
    (1 : ℝ) ≤ ∑ e' ∈ statesAt hc o i d with Step G o e' e, 1 / ((#e'.2.2 : ℝ) + 1) := by
  obtain ⟨x, y, B⟩ := e
  simp only [statesAt, mem_filter, mem_states] at he hdef
  obtain ⟨⟨hx, hxy, hy, hBt, w₀, hw₀, hB₀⟩, hd⟩ := he
  have hBl : B ⊆ lower (G := G) o x y := by rw [hB₀]; exact filter_subset _ _
  obtain ⟨p, w, hpx, hp, hxw, hpw, hyw, hwB⟩ := h.exists_witness hc (by omega) hxy (by omega) hBl
    hBt (fun p h1 h2 => by rw [hd]; exact hdef p h1 (by omega))
  have hBw : B = cls (G := G) o x y w := by
    rw [hB₀] at hwB ⊢
    have h1 := mem_lower.1 hw₀
    exact (h.cls_eq hxy hxw hyw h1.1 h1.2.1 (mem_cls.1 hwB).2).symm
  have hw : G.dist o w = G.dist o x := (mem_lower.1 (hBl hwB)).2.2
  -- every predecessor with witness `w` gives a state of defect `d`
  have key : ∀ p', G.Adj p' x → G.dist o p' + 1 = G.dist o x → G.Adj p' w →
      #(cls (G := G) o p' x w) = top (G := G) o p' x ∧ defect (G := G) o p' x = d ∧
        (p', x, cls (G := G) o p' x w) ∈ states hc o i := by
    intro p' h1 h2 h3
    have e1 := h.off_class_le hc h1 hxy h2 (by omega) hxw h3 hyw
    rw [← hBw] at e1
    have e2 := h.card_cls_le_top (o := o) h1 h3 hxw
    have e3 := top_le (G := G) o p' x
    have e4 := hdef p' h1 (by omega)
    have e5 : #(lower (G := G) o x y) - #B = d := by rw [hBt]; exact hd
    have e6 : #(cls (G := G) o p' x w) = top (G := G) o p' x := by
      simp only [defect] at e4; omega
    refine ⟨e6, by simp only [defect] at e4 ⊢; omega, ?_⟩
    obtain ⟨b, hb⟩ := h.lower_nonempty hc (by omega : 1 ≤ G.dist o p') h1 (by omega)
    have h5 : 0 < top (G := G) o p' x := by
      refine lt_of_lt_of_le ?_ (le_sup (f := fun w => #(cls (G := G) o p' x w)) hb)
      exact card_pos.2 ⟨b, mem_cls.2 ⟨hb, Or.inl rfl⟩⟩
    rw [← e6] at h5
    obtain ⟨a, ha⟩ := card_pos.1 h5
    have ha1 := mem_lower.1 (mem_cls.1 ha).1
    exact (mem_states hc).2 ⟨by omega, h1, by omega, e6, a, (mem_cls.1 ha).1,
      (h.cls_eq h1 ha1.1 ha1.2.1 h3 hxw (mem_cls.1 ha).2).symm⟩
  set I := cls (G := G) o p x w with hI
  have hIp : p ∉ I := fun hh => (mem_lower.1 (mem_cls.1 hh).1).1.ne rfl
  have hpred : ∀ p' ∈ insert p I,
      G.Adj p' x ∧ G.dist o p' + 1 = G.dist o x ∧ G.Adj p' w ∧ Near G p' p := by
    intro p' hp'
    rcases mem_insert.1 hp' with rfl | hp'
    · exact ⟨hpx, hp, hpw, Or.inl rfl⟩
    · have h1 := mem_cls.1 hp'
      have h2 := mem_lower.1 h1.1
      refine ⟨h2.2.1.symm, by omega, h1.2.resolve_left ?_, Or.inr h2.1.symm⟩
      rintro rfl; omega
  have hsize : ∀ p' ∈ insert p I, #(cls (G := G) o p' x w) = #I := by
    intro p' hp'
    have h1 : insert p' (cls (G := G) o p' x w) = insert p I := by
      obtain ⟨g1, g2, g3, g4⟩ := hpred p' hp'
      ext a
      constructor
      · intro ha
        rcases mem_insert.1 ha with rfl | ha
        · exact hp'
        obtain ⟨a1, a2⟩ := mem_cls.1 ha
        have a3 := mem_lower.1 a1
        have a4 : G.Adj a w := a2.resolve_left (by rintro rfl; omega)
        rcases h.near_trans hxw a3.2.1 a4.symm g1.symm g3.symm hpx.symm hpw.symm
          (Or.inr a3.1.symm) g4 with rfl | h5
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_cls.2 ⟨mem_lower.2 ⟨h5.symm, a3.2.1, by omega⟩, a2⟩)
      · intro ha
        obtain ⟨a1, a2, a3, a4⟩ := hpred a ha
        rcases h.near_trans hxw a1.symm a3.symm hpx.symm hpw.symm g1.symm g3.symm a4 g4.symm
          with rfl | h5
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_cls.2 ⟨mem_lower.2 ⟨h5.symm, a1.symm, by omega⟩, Or.inr a3⟩)
    have h2 : p' ∉ cls (G := G) o p' x w := fun hh => (mem_lower.1 (mem_cls.1 hh).1).1.ne rfl
    have h3 := congrArg card h1
    rw [card_insert_of_notMem h2, card_insert_of_notMem hIp] at h3
    omega
  have hinj : Set.InjOn (fun p' => (p', x, cls (G := G) o p' x w))
      (insert p I : Finset V) := fun a _ b _ hh => (Prod.mk.inj hh).1
  have hsub : (insert p I).image (fun p' => (p', x, cls (G := G) o p' x w))
      ⊆ {e' ∈ statesAt hc o i d | Step G o e' (x, y, B)} := by
    intro e' he'
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    obtain ⟨g1, g2, g3, -⟩ := hpred p' hp'
    obtain ⟨k1, k2, k3⟩ := key p' g1 g2 g3
    exact mem_filter.2 ⟨mem_filter.2 ⟨k3, k2⟩, rfl, w, hxw, g3, hyw, rfl, hBw⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  rw [sum_image hinj, sum_congr rfl (g := fun _ => 1 / ((#I : ℝ) + 1)), sum_const,
    card_insert_of_notMem hIp, nsmul_eq_mul]
  · push_cast
    rw [mul_one_div_cancel (by positivity)]
  · intro p' hp'
    simp only [hsize p' hp']

/-- A state with class `I` has at most `(q - |I|) (k - q)` outgoing transitions. -/
theorem LocalLinks.outgoing_le (h : LocalLinks G v k q) (hc : G.Connected) {o : V} {i d : ℕ}
    {e : V × V × Finset V} (he : e ∈ statesAt hc o i d) :
    (#{e' ∈ statesAt hc o (i + 1) d | Step G o e e'} : ℝ) ≤ (q - #e.2.2) * (k - q) := by
  obtain ⟨p, x, I⟩ := e
  simp only [statesAt, mem_filter, mem_states] at he
  obtain ⟨⟨hp, hpx, hx, hIt, a₀, ha₀, hI₀⟩, hd⟩ := he
  set W : Finset V := {w ∈ G.neighborFinset p ∩ G.neighborFinset x |
    G.dist o w = i + 1 ∧ I = cls (G := G) o p x w} with hW
  let Y : V → Finset V := fun w =>
    {y ∈ G.neighborFinset x ∩ G.neighborFinset w | ¬ Near G y p}
  have hIsub : ∀ a ∈ I, G.Adj p a ∧ G.Adj x a ∧ G.dist o a = i ∧ Near G a a₀ := by
    intro a ha
    rw [hI₀] at ha
    have h1 := mem_cls.1 ha
    have h2 := mem_lower.1 h1.1
    exact ⟨h2.1, h2.2.1, by omega, h1.2⟩
  have hclique : ∀ x y w, G.Adj x y → G.Adj x w → G.Adj y w →
      #({z ∈ G.neighborFinset x ∩ G.neighborFinset y | Near G z w}) = q := by
    intro x y w h1 h2 h3
    rw [← h.tri x y w h1 h2 h3, ← card_insert_of_notMem (a := w) (by simp)]
    congr 1; ext z
    simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset, mem_insert]
    constructor
    · rintro ⟨h4, h5 | h5⟩
      · exact Or.inl h5
      · exact Or.inr ⟨h4, h5.symm⟩
    · rintro (rfl | ⟨h4, h5⟩)
      · exact ⟨⟨h2, h3⟩, Or.inl rfl⟩
      · exact ⟨h4, Or.inr h5.symm⟩
  have hWI : #W + #I ≤ q := by
    have ha := mem_lower.1 ha₀
    rw [← hclique p x a₀ hpx ha.1 ha.2.1, ← card_union_of_disjoint]
    · refine card_le_card fun z hz => ?_
      simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      rcases mem_union.1 hz with hz | hz
      · simp only [hW, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset] at hz
        refine ⟨hz.1, ?_⟩
        have : a₀ ∈ I := by rw [hI₀]; exact mem_cls.2 ⟨ha₀, Or.inl rfl⟩
        rw [hz.2.2] at this
        exact (mem_cls.1 this).2.symm
      · have := hIsub z hz
        exact ⟨⟨this.1, this.2.1⟩, this.2.2.2⟩
    · rw [disjoint_left]; intro z hz hz'
      have h1 := (hIsub z hz').2.2.1
      simp only [hW, mem_filter] at hz
      omega
  have hY : ∀ w ∈ W, (#(Y w) : ℝ) = k - q := by
    intro w hw
    simp only [hW, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset] at hw
    have h1 := card_filter_add_card_filter_not (s := G.neighborFinset x ∩ G.neighborFinset w)
      (fun y => Near G y p)
    rw [hclique x w p hw.1.2 hpx.symm hw.1.1.symm, h.edge x w hw.1.2] at h1
    rw [← h1]; push_cast; simp only [Y]; ring
  have hsub : {e' ∈ statesAt hc o (i + 1) d | Step G o (p, x, I) e'}
      ⊆ (W.sigma Y).image fun e => (x, e.2, cls (G := G) o x e.2 e.1) := by
    rintro ⟨x', y, B⟩ he'
    simp only [statesAt, mem_filter, mem_states] at he'
    obtain ⟨⟨⟨h1, h2, h3, -⟩, -⟩, hxx, w, w1, w2, w3, w4, w5⟩ := he'
    dsimp only at hxx w1 w2 w3 w4 w5
    subst hxx w5
    refine mem_image.2 ⟨⟨w, y⟩, mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
    · simp only [hW, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      have e1 := dist_le_succ hc o w2
      have e2 := dist_le_succ hc o w3.symm
      exact ⟨⟨w2, w1⟩, by omega, w4⟩
    · simp only [Y, mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
      refine ⟨⟨h2, w3.symm⟩, ?_⟩
      rintro (rfl | hyp)
      · omega
      · have := dist_le_succ hc o hyp.symm; omega
  have h1 : (#{e' ∈ statesAt hc o (i + 1) d | Step G o (p, x, I) e'} : ℝ)
      ≤ #W * (k - q) := by
    calc (#{e' ∈ statesAt hc o (i + 1) d | Step G o (p, x, I) e'} : ℝ)
        ≤ #(W.sigma Y) := by exact_mod_cast (card_le_card hsub).trans card_image_le
      _ = _ := by
        rw [card_sigma]; push_cast
        rw [sum_congr rfl hY, sum_const, nsmul_eq_mul]
  rcases W.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · have hq : (#I : ℝ) ≤ q := by exact_mod_cast (by omega : #I ≤ q)
    have hqk : (q : ℝ) ≤ k := by
      have ha := mem_lower.1 ha₀
      rw [← hclique p x a₀ hpx ha.1 ha.2.1, ← h.edge p x hpx]
      exact_mod_cast card_le_card (filter_subset _ _)
    rw [h0] at h1
    simp only [card_empty, Nat.cast_zero, zero_mul] at h1
    exact h1.trans (mul_nonneg (by simpa using hq) (by linarith))
  · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by rw [← hY w hw]; positivity))
    have : (#W : ℝ) + #I ≤ q := by exact_mod_cast hWI
    simp only; linarith

/-- **The growth recurrence (3).** -/
theorem LocalLinks.card_states_succ_le (h : LocalLinks G v k q) (hc : G.Connected) (o : V)
    {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    (#(statesAt hc o (i + 1) d) : ℝ) ≤ ((q - 1) * (k - q) / 2) * #(statesAt hc o i d)
      + v * v * ∑ j ∈ range d, (#(statesAt hc o i j) : ℝ) := by
  let good : V × V × Finset V → Prop := fun e =>
    ∀ p, G.Adj p e.1 → G.dist o p = i → d ≤ defect (G := G) o p e.1
  rw [← card_filter_add_card_filter_not (s := statesAt hc o (i + 1) d) good]
  push_cast
  refine add_le_add ?_ ?_
  · calc (#{e ∈ statesAt hc o (i + 1) d | good e} : ℝ)
        = ∑ e ∈ statesAt hc o (i + 1) d with good e, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ statesAt hc o (i + 1) d with good e,
            ∑ e' ∈ statesAt hc o i d with Step G o e' e, 1 / ((#e'.2.2 : ℝ) + 1) :=
          sum_le_sum fun e he =>
            h.one_le_incoming hc hi (mem_filter.1 he).1 (mem_filter.1 he).2
      _ ≤ ∑ e ∈ statesAt hc o (i + 1) d,
            ∑ e' ∈ statesAt hc o i d with Step G o e' e, 1 / ((#e'.2.2 : ℝ) + 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => sum_nonneg fun _ _ => by positivity
      _ = ∑ e' ∈ statesAt hc o i d,
            #{e ∈ statesAt hc o (i + 1) d | Step G o e' e} * (1 / ((#e'.2.2 : ℝ) + 1)) := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun e' _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ e' ∈ statesAt hc o i d, ((q - 1) * (k - q) / 2 : ℝ) := by
          refine sum_le_sum fun e he => ?_
          have h1 := h.outgoing_le hc he
          obtain ⟨p, x, I⟩ := e
          simp only [statesAt, mem_filter, mem_states] at he h1 ⊢
          obtain ⟨⟨hp, hpx, hx, hIt, a₀, ha₀, hI₀⟩, hd⟩ := he
          have hI : (1 : ℝ) ≤ #I := by
            have : 0 < #I := card_pos.2 ⟨a₀, by rw [hI₀]; exact mem_cls.2 ⟨ha₀, Or.inl rfl⟩⟩
            exact_mod_cast this
          have ha := mem_lower.1 ha₀
          have hq : (1 : ℝ) ≤ q := by
            rw [← h.tri p x a₀ hpx ha.1 ha.2.1]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤
              (#(G.neighborFinset p ∩ G.neighborFinset x ∩ G.neighborFinset a₀) : ℕ))]
          have hqk : (0 : ℝ) ≤ k - q := by
            rw [← h.tri p x a₀ hpx ha.1 ha.2.1, ← h.edge p x hpx, sub_nonneg]
            have : a₀ ∉ G.neighborFinset p ∩ G.neighborFinset x ∩ G.neighborFinset a₀ := by simp
            rw [← card_insert_of_notMem this]
            exact_mod_cast card_le_card (insert_subset (by simp [ha.1, ha.2.1]) inter_subset_left)
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          refine h1.trans ?_
          have h3 : (q - #I : ℝ) ≤ (q - 1) / 2 * (#I + 1) := by nlinarith
          calc (q - #I : ℝ) * (k - q) ≤ (q - 1) / 2 * (#I + 1) * (k - q) :=
                mul_le_mul_of_nonneg_right h3 hqk
            _ = _ := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · have hsum : ∑ j ∈ range d, #(statesAt hc o i j)
        = #{e ∈ states hc o i | defect (G := G) o e.1 e.2.1 < d} := by
      rw [card_eq_sum_card_fiberwise (f := fun e => defect (G := G) o e.1 e.2.1) (t := range d)]
      · refine sum_congr rfl fun j hj => ?_
        rw [filter_filter]; congr 1; ext e
        simp only [statesAt, mem_filter, and_congr_right_iff]
        intro _
        exact ⟨fun hh => ⟨hh ▸ mem_range.1 hj, hh⟩, fun hh => hh.2⟩
      · intro e he; simpa using (mem_filter.1 he).2
    have hN : #{e ∈ statesAt hc o (i + 1) d | ¬ good e}
        ≤ v * v * #{e ∈ states hc o i | defect (G := G) o e.1 e.2.1 < d} := by
      have hex : ∀ e : V × V × Finset V, ∃ s : V × V × Finset V,
          e ∈ statesAt hc o (i + 1) d → ¬ good e →
            s ∈ states hc o i ∧ defect (G := G) o s.1 s.2.1 < d ∧ s.2.1 = e.1 := by
        intro e
        by_cases hh : e ∈ statesAt hc o (i + 1) d ∧ ¬ good e
        swap
        · exact ⟨e, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
        obtain ⟨h1, h2⟩ := hh
        obtain ⟨x, y, B⟩ := e
        simp only [good, not_forall, not_le, statesAt, mem_filter, mem_states] at h1 h2
        obtain ⟨p, hpx, hp, hlt⟩ := h2
        obtain ⟨I, hI⟩ := h.exists_state hc (by omega : 1 ≤ G.dist o p) hpx (by omega)
        rw [hp] at hI
        exact ⟨(p, x, I), fun _ _ => ⟨hI, hlt, rfl⟩⟩
      choose f hf using hex
      refine card_le_mul_card_image_of_maps_to (f := f) ?_ _ ?_
      · intro e he
        have he' := mem_filter.1 he
        have := hf e he'.1 he'.2
        exact mem_filter.2 ⟨this.1, this.2.1⟩
      · rintro ⟨p, x, I⟩ -
        have hsub : {e ∈ {e ∈ statesAt hc o (i + 1) d | ¬ good e} | f e = (p, x, I)}
            ⊆ (G.neighborFinset x ×ˢ G.neighborFinset x).image
              fun e => (x, e.1, cls (G := G) o x e.1 e.2) := by
          rintro ⟨x', y, B⟩ he
          simp only [mem_filter] at he
          have h1 := hf _ he.1.1 he.1.2
          rw [he.2] at h1
          simp only at h1
          obtain ⟨-, -, rfl⟩ := h1
          simp only [statesAt, mem_filter, mem_states] at he
          obtain ⟨⟨⟨⟨-, h2, -, -, w, hw, rfl⟩, -⟩, -⟩, -⟩ := he
          refine mem_image.2 ⟨(y, w), ?_, rfl⟩
          simp [h2, (mem_lower.1 hw).1]
        refine (card_le_card hsub).trans (card_image_le.trans ?_)
        rw [card_product, h.deg]
    rw [← Nat.cast_sum, hsum]
    exact_mod_cast hN

/-- Each vertex of level `i + 1` is the head of a state of level `i`, and defects are at most
`k`. -/
theorem LocalLinks.card_sphere_le (h : LocalLinks G v k q) (hc : G.Connected) (o : V)
    {i : ℕ} (hi : 1 ≤ i) :
    #(sphere hc o (i + 1)) ≤ ∑ d ∈ range (k + 1), #(statesAt hc o i d) := by
  have h1 : ∑ d ∈ range (k + 1), #(statesAt hc o i d) = #(states hc o i) := by
    rw [card_eq_sum_card_fiberwise (f := fun e => defect (G := G) o e.1 e.2.1)
      (t := range (k + 1))]
    · rfl
    · rintro ⟨x, y, B⟩ he
      have he' := (mem_states hc).1 he
      simp only [coe_range, Set.mem_Iio, defect]
      have : #(lower (G := G) o x y) ≤ k := by
        rw [← h.edge x y he'.2.1]; exact card_le_card (filter_subset _ _)
      omega
  rw [h1]
  refine card_le_card_of_surjOn (fun e => e.2.1) ?_
  intro y hy
  have hy' := (mem_sphere hc).1 hy
  obtain ⟨x, hxy, hx⟩ := exists_pred hc o (by omega : 1 ≤ G.dist o y)
  have hx' : G.dist o x = i := by omega
  obtain ⟨B, hB⟩ := h.exists_state hc (by omega : 1 ≤ G.dist o x) hxy (by omega)
  rw [hx'] at hB
  exact ⟨(x, y, B), hB, rfl⟩

/-! ### Consequences -/

omit [G.LocallyFinite] in
/-- A nonnegative sequence with `a (i + 1) ≤ L a i + b i` is summable with weights `z ^ i` if
`b` is and `L z < 1`. -/
theorem summable_of_recurrence {a b : ℕ → ℝ} {L z : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hz : 0 ≤ z) (hLz : L * z < 1) (h : ∀ i, a (i + 1) ≤ L * a i + b i)
    (hb0 : ∀ i, 0 ≤ b i) (hb : Summable fun i => b i * z ^ i) :
    Summable fun i => a i * z ^ i := by
  set T := ∑' i, b i * z ^ i
  refine summable_of_sum_range_le (c := (a 0 + z * T) / (1 - L * z))
    (fun i => mul_nonneg (ha i) (pow_nonneg hz i)) fun n => ?_
  rw [le_div_iff₀ (by linarith)]
  have h1 : ∑ i ∈ range n, a i * z ^ i ≤ ∑ i ∈ range (n + 1), a i * z ^ i :=
    sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ)
      fun i _ _ => mul_nonneg (ha i) (pow_nonneg hz i)
  have h2 : ∑ i ∈ range (n + 1), a i * z ^ i
      ≤ z * (L * ∑ i ∈ range n, a i * z ^ i + ∑ i ∈ range n, b i * z ^ i) + a 0 := by
    rw [sum_range_succ', pow_zero, mul_one, mul_sum, ← sum_add_distrib, mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) le_rfl
    calc a (i + 1) * z ^ (i + 1) ≤ (L * a i + b i) * z ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (h i) (by positivity)
      _ = _ := by ring
  have h3 : ∑ i ∈ range n, b i * z ^ i ≤ T :=
    hb.sum_le_tsum _ fun i _ => mul_nonneg (hb0 i) (pow_nonneg hz i)
  have h4 := mul_le_mul_of_nonneg_left h3 hz
  linarith

/-- **The growth bound (4).** The spheres are summable with weights `z ^ i` whenever
`z (q - 1) (k - q) / 2 < 1`. -/
theorem LocalLinks.summable_sphere (h : LocalLinks G v k q) (hc : G.Connected) (o : V) {z : ℝ}
    (hz : 0 ≤ z)
    (hLz : ((q - 1) * (k - q) / 2 : ℝ) * z < 1) :
    Summable fun i => (#(sphere hc o i) : ℝ) * z ^ i := by
  have h1 : ∀ d, Summable fun i => (#(statesAt hc o (i + 1) d) : ℝ) * z ^ i := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      refine summable_of_recurrence (fun _ => Nat.cast_nonneg _) hz hLz
        (fun i => h.card_states_succ_le hc o (by omega) d) (fun i => by positivity) ?_
      simp_rw [mul_assoc, sum_mul]
      exact ((summable_sum fun j hj => ih j (mem_range.1 hj)).mul_left _).mul_left _
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((summable_sum fun d (_ : d ∈ range (k + 1)) => h1 d).mul_left (z ^ 2))
  have h2 : (#(sphere hc o (i + 2)) : ℝ)
      ≤ ∑ d ∈ range (k + 1), (#(statesAt hc o (i + 1) d) : ℝ) := by
    exact_mod_cast h.card_sphere_le hc o (by omega : 1 ≤ i + 1)
  calc (#(sphere hc o (i + 2)) : ℝ) * z ^ (i + 2)
      ≤ (∑ d ∈ range (k + 1), (#(statesAt hc o (i + 1) d) : ℝ)) * z ^ (i + 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← sum_mul]; ring

/-- When links have no triangles (`q = 1`), the recurrence has no diagonal term and the graph is
finite. -/
theorem LocalLinks.finite_of_q_eq_one (h : LocalLinks G v k 1) (hc : G.Connected) : Finite V := by
  obtain ⟨o⟩ := hc.nonempty
  have h1 : ∀ d i, d + 2 ≤ i → #(statesAt hc o i d) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h2 := h.card_states_succ_le hc o (by omega : 1 ≤ j) d
      rw [sum_eq_zero (fun a ha => by
        rw [ih a (mem_range.1 ha) j (by have := mem_range.1 ha; omega), Nat.cast_zero])] at h2
      simp only [Nat.cast_one, sub_self, zero_mul, zero_div, mul_zero, add_zero] at h2
      exact_mod_cast le_antisymm h2 (Nat.cast_nonneg _)
  have h2 : ∀ x, G.dist o x ≤ k + 2 := by
    intro x
    by_contra! hx
    obtain ⟨i, hi⟩ : ∃ i, G.dist o x = i + 1 := ⟨G.dist o x - 1, by omega⟩
    have h3 := h.card_sphere_le hc o (by omega : 1 ≤ i)
    rw [sum_eq_zero fun d hd => h1 d i (by have := mem_range.1 hd; omega)] at h3
    have : x ∈ sphere hc o (i + 1) := (mem_sphere hc).2 hi
    rw [card_eq_zero.1 (Nat.le_zero.1 h3)] at this
    simp at this
  exact Set.finite_univ_iff.1 ((finite_ball hc o (k + 2)).subset fun x _ => h2 x)

end

end WeetmanLocalFinite
