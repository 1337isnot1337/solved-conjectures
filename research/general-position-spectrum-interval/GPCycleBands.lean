import GPCyclePaths

/-!
# Even numbers of selected representatives

The edges on the complementary path alternate from a source at zero to
a sink at l. Each extra copy is a source or sink according to the same
direction bit as its representative. In the interior of the long path
this makes every extra copy a source.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} [Fintype V] (C : Cycle V m)

private def evenDir (m l i : ℕ) : Prop := i < l ∨ (m - i) % 2 = 0

omit [Fintype V] in
/-- Every arc leaves a true position. An arc reaching a copy, or a
representative outside the strict interior, ends at a false position.
An extra copy at position one could send an arc to zero, so we require
that position to be a singleton. -/
private theorem even_arc {l : ℕ} (hl : 1 ≤ l) (hr : l + 3 ≤ m)
    (odd : (m-l) % 2 = 1) (h1 : C.Single 1)
    {u v : V} (arc : C.patched (evenDir m l) (evenDir m l) u v) :
    evenDir m l (C.pos u) ∧
      ((C.Main v → C.pos v = 0 ∨ l ≤ C.pos v) → ¬ evenDir m l (C.pos v)) := by
  obtain ⟨adj, bits⟩ := arc
  have one := C.one_main adj
  have := C.lt u
  have := C.lt v
  unfold graph Next at adj
  have tail : evenDir m l (C.pos u) := by
    suffices evenDir m l (C.pos u) ∨ ¬ evenDir m l (C.pos v) by
      unfold evenDir at this ⊢
      omega
    rcases bits with ⟨_,_,e⟩ | e | e
    · exact e.imp And.right And.right
    · exact .inl e.2
    exact .inr e.2
  refine ⟨tail, ?_⟩
  intro selected
  rcases bits with ⟨_,hv,e⟩ | ⟨ex,_⟩ | e
  · have := selected hv
    unfold Next evenDir at e
    unfold evenDir
    omega
  · have := selected (one.resolve_left ex)
    have ne : C.pos u ≠ 1 := by
      intro eq
      apply ex
      unfold Main
      rw [eq]
      exact h1 u eq
    unfold evenDir at tail ⊢
    omega
  exact e.2

/-- Select all vertices except the l−1 strict interior representatives.
Each selected vertex has no incoming arcs or no outgoing arcs. -/
theorem even_lower (l : ℕ) (hl : 1 ≤ l) (hr : l + 3 ≤ m) (odd : (m-l) % 2 = 1)
    (h1 : C.Single 1) :
    ∃ f a : ℕ → Prop, (∀ i < l, f i) ∧ (∃ j, l ≤ j ∧ j < m ∧ f j) ∧
      Fintype.card V - l + 1 ≤ score (C.patched f a) := by
  classical
  let f := evenDir m l
  let E := ((range l).erase 0).image C.rep
  let S := univ \ E
  refine ⟨f,f,fun _ hi => .inl hi,⟨m-2,by omega,by omega,.inr (by omega)⟩,?_⟩
  have selected (v : V) (hv : v ∈ S) (main : C.Main v) : C.pos v = 0 ∨ l ≤ C.pos v := by
    by_contra! h
    apply (mem_sdiff.mp hv).2
    exact mem_image.mpr ⟨_,mem_erase.mpr ⟨h.1,mem_range.mpr h.2⟩,main.symm⟩
  have gen : General (C.patched f f) S := by
    rintro x _ y hy z _ xy yz _ ⟨i,j,left,right,_⟩
    cases i with
    | zero => exact xy left
    | succ i =>
      cases j with
      | zero => exact yz right
      | succ j =>
        obtain ⟨u,_,uy⟩ := Two.last_arc left
        obtain ⟨v,yv,_⟩ := right
        exact (C.even_arc hl hr odd h1 uy).2 (selected y hy) (C.even_arc hl hr odd h1 yv).1
  have live : 0 < S.card := by
    refine card_pos.mpr ⟨C.rep 0,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    intro hit
    obtain ⟨i,hi,eq⟩ := mem_image.mp hit
    obtain ⟨ne,lt⟩ := mem_erase.mp hi
    have := mem_range.mp lt
    exact ne ((C.at_rep i (by omega)).symm.trans
      ((congrArg C.pos eq).trans (C.at_rep 0 (by omega))))
  have count : S.card + E.card = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ E)).trans card_univ
  have lim : E.card ≤ l - 1 := by
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_range.mpr hl),card_range]
  exact le_trans (by omega) (score_bound _ _ gen)

end GPInterval.Copies.Cycle

/-!
# The odd number of selected representatives on a cycle with copies

Select every vertex except representatives 2 through l. The two
singleton positions 1 and l+1 may send edges to omitted vertices.
Within the selection, every arc goes from a source to a sink, and no
arc enters the selection from outside.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} (C : Cycle V m)

/-- Clockwise along the first l edges. The alternating segment begins
at 0 in the reverse direction. Its last vertex l+1 sends an edge to l. -/
private def oddDirection (m l i : ℕ) : Prop := i < l ∨ l < i ∧ (m-i)%2 = 0

/-- Copies off the alternating segment are sources. -/
private def oddCopy (m l i : ℕ) : Prop := i ≤ l ∨ (m-i)%2 = 0

private def keepOdd (l : ℕ) (v : V) : Prop :=
  ¬ C.Main v ∨ C.pos v ≤ 1 ∨ l < C.pos v

private def oddSource (m l i : ℕ) : Prop := i ≠ 1 ∧ oddCopy m l i

private theorem odd_arc {l : ℕ} (hl : 2 ≤ l) (hr : l + 4 ≤ m)
    (even : (m-l) % 2 = 0) (h1 : C.Single 1) (h2 : C.Single (l+1))
    {u v : V} (hv : C.keepOdd l v)
    (arc : C.patched (oddDirection m l) (oddCopy m l) u v) :
    C.keepOdd l u ∧ oddSource m l (C.pos u) ∧ ¬ oddSource m l (C.pos v) := by
  have lu := C.lt u
  have lv := C.lt v
  obtain ⟨edge,h⟩ := arc
  unfold graph Next at edge
  unfold keepOdd at hv ⊢
  unfold oddSource oddCopy
  rcases h with ⟨_,mv,d⟩ | ⟨nu,out⟩ | ⟨nv,inward⟩
  · have := hv.resolve_left (not_not.mpr mv)
    refine ⟨.inr ?_, ?_⟩ <;> unfold Next oddDirection at d <;> omega
  · have mv := (C.one_main edge).resolve_left nu
    have := hv.resolve_left (not_not.mpr mv)
    have diff : C.pos u ≠ 1 := by
      intro eq
      exact nu (by unfold Main; rw [eq]; exact h1 u eq)
    unfold oddCopy at out
    exact ⟨.inl nu, ⟨diff,out⟩, by omega⟩
  · have diff : C.pos v ≠ l + 1 := by
      intro eq
      exact nv (by unfold Main; rw [eq]; exact h2 v eq)
    unfold oddCopy at inward
    exact ⟨.inr (by omega), by omega⟩

/-- An incoming arc is internal with a source tail and a sink head.
Consequently no two consecutive arcs can end inside the selection. -/
private theorem incoming_general {D : Arcs V} {S : Finset V} {source : V → Prop}
    (arc : ∀ ⦃u v⦄, v ∈ S → D u v → u ∈ S ∧ source u ∧ ¬ source v) : General D S := by
  have arrive {a b : V} {k : ℕ} (hb : b ∈ S) (walk : Walk D k a b) :
      a = b ∨ a ∈ S ∧ source a ∧ ¬ source b := by
    induction k generalizing a with
    | zero => exact .inl walk
    | succ k ih =>
      obtain ⟨u,au,rest⟩ := walk
      rcases ih rest with rfl | ⟨hu,src,_⟩
      · exact .inr (arc hb au)
      exact ((arc hu au).2.2 src).elim
  rintro a _ b hb c hc ab bc _ ⟨_,_,p,q,_⟩
  exact ((arrive hb p).resolve_left ab).2.2 ((arrive hc q).resolve_left bc).2.1

variable [Fintype V]

/-- For odd t = m − l + 1, the alternating segment and the first
successor together supply t representatives, in addition to every copy. -/
theorem odd_lower (l : ℕ) (hl : 2 ≤ l) (hr : l + 4 ≤ m) (even : (m-l) % 2 = 0)
    (h1 : C.Single 1) (h2 : C.Single (l+1)) :
    ∃ f a : ℕ → Prop, (∀ i < l, f i) ∧ (∃ j, l ≤ j ∧ j < m ∧ f j) ∧
      Fintype.card V - l + 1 ≤ score (C.patched f a) := by
  classical
  refine ⟨oddDirection m l,oddCopy m l,fun _ lt => .inl lt,
    ⟨m-2,by omega,by omega,.inr ⟨by omega,by omega⟩⟩,?_⟩
  let S := univ.filter (C.keepOdd l)
  have general : General (C.patched (oddDirection m l) (oddCopy m l)) S := by
    apply incoming_general (source := fun v => oddSource m l (C.pos v))
    intro u v hv edge
    obtain ⟨hu,src,sink⟩ := C.odd_arc hl hr even h1 h2 (mem_filter.mp hv).2 edge
    exact ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,src,sink⟩
  apply le_trans _ (score_bound _ S general)
  have omitted : Sᶜ ⊆ (range (l-1)).image (fun i => C.rep (i+2)) := by
    intro v hv
    have absent : ¬ C.keepOdd l v := fun h =>
      mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,h⟩)
    have main : C.Main v := not_not.mp (fun h => absent (.inl h))
    have lo : 1 < C.pos v := lt_of_not_ge fun le => absent (.inr (.inl le))
    have hi : C.pos v ≤ l := le_of_not_gt fun gt => absent (.inr (.inr gt))
    refine mem_image.mpr ⟨C.pos v - 2,mem_range.mpr (by omega),?_⟩
    rw [show C.pos v - 2 + 2 = C.pos v by omega]
    exact Eq.symm main
  have small := (card_le_card omitted).trans card_image_le
  rw [card_range,card_compl] at small
  have pos : 0 < S.card := card_pos.mpr ⟨C.rep 0,mem_filter.mpr
    ⟨mem_univ _,.inr (.inl (by rw [C.at_rep 0 (by omega)]; omega))⟩⟩
  omega

end GPInterval.Copies.Cycle

/-!
# The odd cycle obstruction

On three consecutive positions a directed two-step path would need
a shortcut in a transitive set. Hence an orientation that is transitive
on a set meeting every position would force sources and sinks to
alternate around the cycle.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ}

/-- The obstruction applies to any choice of one vertex per position. -/
private theorem odd_gap (C : Cycle V m) (odd : m % 2 = 1)
    {D : Arcs V} (o : Orients C.graph D) {S : Finset V} (tr : TransitiveOn D S) :
    ∃ i < m, ∀ x ∈ S, C.pos x ≠ i := by
  by_contra! hit
  have no_path {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (xy : D x y) (yz : D y z) : False := by
    have a := (o x y).1 xy
    have b := (o y z).1 yz
    have c := (o x z).1 (tr x hx y hy z hz xy yz)
    have := C.hm
    unfold graph Next at a b c
    omega
  let out (i : ℕ) := ∃ x ∈ S, C.pos x = i ∧ ∃ y ∈ S, D x y
  have alt (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) (step : Next m i j) :
      out i ↔ ¬out j := by
    have edge {x u : V} (xi : C.pos x = i) (uj : C.pos u = j) : D x u ∨ D u x :=
      (o x u).2.2 (Or.inl (by rw [xi, uj]; exact step))
    constructor
    · rintro ⟨x, hx, xi, y, hy, xy⟩ ⟨u, hu, uj, v, hv, uv⟩
      rcases edge xi uj with xu | ux
      · exact no_path hx hu hv xu uv
      · exact no_path hu hx hy ux xy
    intro off
    obtain ⟨x, hx, xi⟩ := hit i hi
    obtain ⟨u, hu, uj⟩ := hit j hj
    rcases edge xi uj with xu | ux
    · exact ⟨x, hx, xi, u, hu, xu⟩
    · exact (off ⟨u, hu, uj, x, hx, ux⟩).elim
  have even (t : ℕ) (lt : 2*t < m) : out (2*t) ↔ out 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have first := ih (by omega)
      rw [alt (2*t) (by omega) (2*t+1) (by omega) (.inl rfl),
        alt (2*t+1) (by omega) (2*t+2) (by omega) (.inl rfl), not_not] at first
      rwa [show 2*(t+1) = 2*t+2 by omega]
  obtain ⟨t, ht⟩ := Nat.odd_iff.mpr odd
  have close := alt (2*t) (by omega) 0 (by omega) (.inr ⟨by omega, rfl⟩)
  rw [even t (by omega)] at close
  exact iff_not_self close

/-- Every orientation of an odd cycle with independent copies misses
at least one vertex in a largest general position set. -/
theorem odd_upper [Fintype V] (C : Cycle V m) (odd : m % 2 = 1)
    {D : Arcs V} (o : Orients C.graph D) : score D ≤ Fintype.card V - 1 := by
  obtain ⟨S, gen, size⟩ := score_max D
  obtain ⟨T, E, sub, orient, tr, eq⟩ := cap_attained C.graph D o univ
  obtain ⟨i, hi, gap⟩ := C.odd_gap odd orient tr
  have proper : T ⊂ univ :=
    ⟨sub, fun full => gap (C.rep i) (full (mem_univ _)) (C.at_rep i hi)⟩
  have bound := card_lt_card proper
  rw [eq, card_univ] at bound
  rw [← size]
  exact (cap_upper C.graph D o univ S (subset_univ _) gen).trans (Nat.le_sub_one_of_lt bound)

end GPInterval.Copies.Cycle

/-! # Combining the cycle constructions -/

namespace GPInterval.Copies.Cycle
open Finset Two

variable {V : Type*} {m : ℕ} [Fintype V] (C : Cycle V m)

include C in
theorem two_le (D : Arcs V) : 2 ≤ score D := by
  classical
  have hm := C.hm
  have ne : C.rep 0 ≠ C.rep 1 := fun h => (by decide : (0 : ℕ) ≠ 1)
    (C.inj_rep (by omega) (by omega) h)
  rw [← card_pair ne]
  apply score_bound
  intro x hx y hy z hz xy yz xz
  exact False.elim (not_lt_of_ge (card_pair ne).le
    (two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩))

/-- In the cyclic orientation each position is in general position. -/
theorem general_fiber (i : ℕ) : General C.cyclic (C.fiber i) := by
  intro x hx y hy z hz xy yz xz h
  obtain ⟨r, s, g, h, t⟩ := geo_between h
  have a := geo_unique g (C.cyclic_geo x y xy)
  have b := geo_unique h (C.cyclic_geo y z yz)
  have c := geo_unique t (C.cyclic_geo x z xz)
  have hm := C.hm
  have xi := C.mem_fiber.mp hx
  have yi := C.mem_fiber.mp hy
  have zi := C.mem_fiber.mp hz
  simp only [gap, xi, yi, zi, lt_self_iff_false, ite_false] at a b c
  omega

/-- The cyclic score is exactly the maximum of two and the largest position size. -/
theorem cyclic_le (k : ℕ) :
    score C.cyclic ≤ k ↔ 2 ≤ k ∧ ∀ i < m, (C.fiber i).card ≤ k := by
  refine ⟨fun h => ⟨(C.two_le _).trans h, fun i _ =>
    (score_bound _ _ (C.general_fiber i)).trans h⟩, ?_⟩
  rintro ⟨hk, bound⟩
  obtain ⟨S, gen, eq⟩ := score_max C.cyclic
  rw [← eq]
  by_cases big : 2 < S.card
  · obtain ⟨i, hi, -, sub⟩ := C.cyclic_fiber gen big
    exact (card_le_card sub).trans (bound i hi)
  omega

/-- From any starting orientation the two sets of source moves reach
all scores up through the number of extra copies plus one. -/
theorem lower_band (D : Arcs V) (o : Orients C.graph D) (k : ℕ)
    (lo : score D ≤ k) (hi : k ≤ Fintype.card V - m + 1) : C.HasScore k := by
  classical
  by_cases le : score C.cyclic ≤ k
  · exact C.cyclic_band k le (by rwa [C.extra_card])
  obtain ⟨S, gen, eq⟩ := score_max C.cyclic
  have := C.two_le D
  obtain ⟨i, hi, big, sub⟩ := C.cyclic_fiber gen (by omega)
  exact C.fiber_band D o i hi big k lo ((show k ≤ S.card by omega).trans (card_le_card sub))

theorem ceiling {D : Arcs V} (o : Orients C.graph D) : score D ≤ Fintype.card V - m%2 := by
  by_cases odd : m%2 = 1
  · rw [odd]
    exact C.odd_upper odd o
  obtain ⟨S, -, eq⟩ := score_max D
  have := card_le_univ S
  omega

theorem transfer {B : Cycle V m} {k : ℕ} (eq : B.graph = C.graph)
    (h : B.HasScore k) : C.HasScore k := by
  unfold HasScore at *
  rwa [← eq]

/-- Long paths and alternating complementary edges realize the upper range. -/
theorem long_band (k : ℕ) (lo : Fintype.card V - m + 4 ≤ k)
    (hi : k ≤ Fintype.card V - m%2) : C.HasScore k := by
  classical
  let l := Fintype.card V - k + 1
  have hm := C.hm
  have hv := C.order_le
  have hl : 1 ≤ l := by unfold l; omega
  have hr : l + 3 ≤ m := by unfold l; omega
  have eq : k = Fintype.card V - l + 1 := by unfold l; omega
  rw [eq]
  by_cases odd : (m-l)%2 = 1
  · by_cases h1 : C.Single 1
    · exact C.path_score l (by omega) (C.even_lower l hl hr odd h1)
    obtain ⟨B, graph, big⟩ := C.enlarged_at 1 (by omega) h1 0 (by omega)
    have single := (B.sparse 0 (by omega) 1 (by omega) (.inl rfl)).resolve_left big
    exact C.transfer graph (B.path_score l (by omega) (B.even_lower l hl hr odd single))
  have lo' : 2 ≤ l := by omega
  have hi' : l + 4 ≤ m := by omega
  obtain ⟨B, graph, h1, h2⟩ := C.pair_at l lo' (by omega) (by omega)
  exact C.transfer graph (B.path_score l (by omega) (B.odd_lower l lo' hi' (by omega) h1 h2))

end GPInterval.Copies.Cycle
