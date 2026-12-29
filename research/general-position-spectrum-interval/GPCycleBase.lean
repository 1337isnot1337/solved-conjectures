import GPValueTwo

/-! # A cycle with independent copies of nonadjacent positions -/

namespace GPInterval.Copies
open Finset

variable {V : Type*} {m : ℕ}

/-- Consecutive positions in cyclic order, numbered from zero. -/
def Next (m i j : ℕ) : Prop := i + 1 = j ∨ i + 1 = m ∧ j = 0

/-- A position map, one chosen representative at each position and the condition
that no two consecutive positions are both enlarged. -/
structure Cycle (V : Type*) (m : ℕ) where
  hm : 4 ≤ m
  pos : V → ℕ
  lt : ∀ x, pos x < m
  rep : ℕ → V
  at_rep : ∀ i < m, pos (rep i) = i
  sparse : ∀ i < m, ∀ j < m, Next m i j →
    (∀ v, pos v = i → v = rep i) ∨ (∀ v, pos v = j → v = rep j)

namespace Cycle
variable (C : Cycle V m)

def graph : Arcs V := fun u v => Next m (C.pos u) (C.pos v) ∨ Next m (C.pos v) (C.pos u)

def cyclic : Arcs V := fun u v => Next m (C.pos u) (C.pos v)

def Single (i : ℕ) : Prop := ∀ v, C.pos v = i → v = C.rep i

def Main (v : V) : Prop := v = C.rep (C.pos v)

/-- A direction bit at position i chooses the direction of the edge from
representative i to its successor. True means clockwise. -/
def patched (f a : ℕ → Prop) : Arcs V := fun u v =>
  C.graph u v ∧
    ((C.Main u ∧ C.Main v ∧
      ((Next m (C.pos u) (C.pos v) ∧ f (C.pos u)) ∨
       (Next m (C.pos v) (C.pos u) ∧ ¬f (C.pos v)))) ∨
     (¬ C.Main u ∧ a (C.pos u)) ∨ (¬ C.Main v ∧ ¬a (C.pos v)))

theorem sym (x y : V) : C.graph x y ↔ C.graph y x := or_comm

theorem one_main {u v : V} (edge : C.graph u v) : C.Main u ∨ C.Main v := by
  have H : C.Single (C.pos u) ∨ C.Single (C.pos v) := by
    rcases edge with e | e
    · exact C.sparse _ (C.lt u) _ (C.lt v) e
    · exact (C.sparse _ (C.lt v) _ (C.lt u) e).symm
  exact H.imp (fun h => h u rfl) (fun h => h v rfl)

theorem main_rep {i : ℕ} (hi : i < m) : C.Main (C.rep i) := by
  unfold Main
  rw [C.at_rep i hi]

theorem cyclic_orients : Orients C.graph C.cyclic := by
  intro x y
  refine ⟨Or.inl, ?_, id⟩
  have := C.hm
  unfold cyclic Next
  omega

variable [Fintype V]

def fiber (i : ℕ) : Finset V := univ.filter (fun x => C.pos x = i)

noncomputable def extra : Finset V := by
  classical
  exact univ.filter (fun x => ¬C.Main x)

@[simp] theorem mem_fiber {i : ℕ} {x : V} : x ∈ C.fiber i ↔ C.pos x = i := by
  simp [fiber]

@[simp] theorem mem_extra {x : V} : x ∈ C.extra ↔ ¬C.Main x := by
  classical
  simp [extra]

def HasScore (k : ℕ) : Prop := ∃ D, Orients C.graph D ∧ score D = k

end Cycle
end GPInterval.Copies

/-! # Cycles described by a position map -/

namespace GPInterval.Copies

/-- The position map takes every value from 0 through m − 1. For each
consecutive pair of positions, at least one has a unique preimage.
In particular, enlarged positions are pairwise nonadjacent. -/
structure Presentation (V : Type*) (m : ℕ) (pos : V → ℕ) : Prop where
  hm : 4 ≤ m
  lt : ∀ v, pos v < m
  onto : ∀ i < m, ∃ v, pos v = i
  sparse : ∀ i < m, ∀ j < m, Next m i j →
    (∀ u v, pos u = i → pos v = i → u = v) ∨ (∀ u v, pos u = j → pos v = j → u = v)

variable {V : Type*} {m : ℕ} {pos : V → ℕ}

/-- Choose representatives without changing the position of any vertex. -/
theorem Presentation.to_cycle (h : Presentation V m pos) :
    ∃ C : Cycle V m, C.pos = pos := by
  have positive : 0 < m := lt_of_lt_of_le (by decide) h.hm
  choose rep atRep using fun i : ℕ => h.onto (i % m) (Nat.mod_lt _ positive)
  have fixed (i : ℕ) (hi : i < m) : pos (rep i) = i :=
    (atRep i).trans (Nat.mod_eq_of_lt hi)
  have unique (i : ℕ) (hi : i < m) (one : ∀ u v, pos u = i → pos v = i → u = v) :
      ∀ v, pos v = i → v = rep i := fun v hv => one v (rep i) hv (fixed i hi)
  refine ⟨⟨h.hm, pos, h.lt, rep, fixed, ?_⟩, rfl⟩
  intro i hi j hj edge
  exact (h.sparse i hi j hj edge).imp (unique i hi) (unique j hj)

end GPInterval.Copies

/-! # Counting the extra copies -/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} (C : Cycle V m)

theorem inj_rep {i j : ℕ} (hi : i < m) (hj : j < m) (h : C.rep i = C.rep j) : i = j := by
  rw [← C.at_rep i hi, ← C.at_rep j hj, h]

variable [Fintype V]

include C in
theorem order_le : m ≤ Fintype.card V := by
  classical
  let f : Fin m → V := fun i => C.rep i.val
  have hf : Function.Injective f := fun i j h => Fin.ext (C.inj_rep i.isLt j.isLt h)
  simpa using Fintype.card_le_of_injective f hf

theorem extra_card : C.extra.card = Fintype.card V - m := by
  classical
  have eq : C.extra = univ \ ((range m).image C.rep) := by
    ext v
    simp only [mem_extra, mem_sdiff, mem_univ, true_and, mem_image, mem_range]
    refine not_congr ⟨fun h => ⟨_, C.lt v, h.symm⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact C.main_rep hi
  rw [eq, card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injOn, card_range]
  exact fun _ hi _ hj h => C.inj_rep (mem_range.mp hi) (mem_range.mp hj) h

end GPInterval.Copies.Cycle

/-! # Distances in the orientation that advances one position on each arc -/

namespace GPInterval.Copies.Cycle
open Finset Two

variable {V : Type*} {m : ℕ} (C : Cycle V m)

/-- The clockwise spacing, with a full lap at equal positions. -/
def gap (x y : V) : ℕ :=
  if C.pos x < C.pos y then C.pos y - C.pos x else C.pos y + m - C.pos x

private theorem arc_walk (x y : V) (n : ℕ) (bound : n+1 ≤ m) :
    Walk C.cyclic (n+1) x y ↔
      C.pos x + (n+1) = C.pos y ∨ C.pos x + (n+1) = C.pos y + m := by
  induction n generalizing x with
  | zero =>
    simp only [Walk, cyclic, exists_eq_right, Next]
    have := C.lt x
    omega
  | succ n ih =>
    have hx := C.lt x
    have hy := C.lt y
    rw [Walk]
    constructor
    · rintro ⟨z, h, w⟩
      have := C.lt z
      rw [ih z (by omega)] at w
      unfold cyclic Next at h
      omega
    · intro h
      obtain ⟨z, hz⟩ : ∃ z, C.cyclic x z := by
        by_cases b : C.pos x + 1 < m
        · exact ⟨_, Or.inl (C.at_rep _ b).symm⟩
        · exact ⟨_, Or.inr ⟨by omega, C.at_rep 0 (by omega)⟩⟩
      refine ⟨z, hz, (ih z (by omega)).mpr ?_⟩
      have := C.lt z
      unfold cyclic Next at hz
      omega

theorem cyclic_geo (x y : V) (xy : x ≠ y) : Geo C.cyclic x y (C.gap x y) := by
  have hx := C.lt x
  have hy := C.lt y
  have bound : C.gap x y ≤ m := by unfold gap; split <;> omega
  constructor
  · cases h : C.gap x y with
    | zero => unfold gap at h; split at h <;> omega
    | succ n =>
      rw [C.arc_walk _ _ _ (by omega)]
      unfold gap at h
      split at h <;> omega
  · intro k hk w
    cases k with
    | zero => exact xy w
    | succ n =>
      rw [C.arc_walk _ _ _ (by omega)] at w
      unfold gap at hk
      split at hk <;> omega

private theorem add_between {x y z : V} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (eq : C.gap x y + C.gap y z = C.gap x z) : Between C.cyclic x y z :=
  ⟨_, _, (C.cyclic_geo x y xy).1, (C.cyclic_geo y z yz).1,
   fun k hk => (C.cyclic_geo x z xz).2 k (hk.trans_eq eq)⟩

private theorem triple_pos {S : Finset V} (gen : General C.cyclic S)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) : C.pos x = C.pos y ∧ C.pos x = C.pos z := by
  have nx : C.gap x y + C.gap y z ≠ C.gap x z :=
    fun h => gen x hx y hy z hz xy yz xz (C.add_between xy yz xz h)
  have ny : C.gap x z + C.gap z y ≠ C.gap x y :=
    fun h => gen x hx z hz y hy xz yz.symm xy (C.add_between xz yz.symm xy h)
  have nz : C.gap y x + C.gap x z ≠ C.gap y z :=
    fun h => gen y hy x hx z hz xy.symm xz yz (C.add_between xy.symm xz yz h)
  have := C.lt x
  have := C.lt y
  have := C.lt z
  unfold gap at nx ny nz
  split_ifs at nx ny nz <;> omega

variable [Fintype V]

/-- A general position set with at least three vertices lies in one enlarged position. -/
theorem cyclic_fiber {S : Finset V} (gen : General C.cyclic S) (big : 2 < S.card) :
    ∃ i < m, ¬ C.Single i ∧ S ⊆ C.fiber i := by
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp big
  have same := (C.triple_pos gen hx hy hz xy yz xz).1
  refine ⟨C.pos x, C.lt x, fun single => xy ((single _ rfl).trans (single _ same.symm).symm), ?_⟩
  intro u hu
  rw [mem_fiber]
  by_cases h : x = u
  · rw [h]
  by_cases g : y = u
  · rw [← g, same]
  exact (C.triple_pos gen hx hy hu xy g h).2.symm

end GPInterval.Copies.Cycle

/-! # Interpolation at the lower end of the spectrum

The twin bound applies to each enlarged position because its two
neighbouring positions are singletons. Starting from the cyclic
orientation, turn extra copies into sources. The representative of
each changed copy preserves all passages between the other vertices.
-/

namespace GPInterval.Copies.Cycle
open Finset Relation

variable {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V] (C : Cycle V m)

/-- At an enlarged position the common open neighbourhood consists
of the representatives at the two neighbouring positions. -/
private theorem neighbors (i : ℕ) (hi : i < m) (big : ¬ C.Single i) :
    ∃ Y : Finset V, Y.card = 2 ∧ ∀ u ∈ C.fiber i, ∀ v, C.graph u v ↔ v ∈ Y := by
  have hm := C.hm
  obtain ⟨a,ha,ai⟩ : ∃ a < m, Next m a i := by
    by_cases zero : i = 0
    · exact ⟨m-1, by omega, .inr ⟨by omega,zero⟩⟩
    exact ⟨i-1, by omega, .inl (by omega)⟩
  obtain ⟨b,hb,ib⟩ : ∃ b < m, Next m i b := by
    by_cases last : i+1 = m
    · exact ⟨0, by omega, .inr ⟨last,rfl⟩⟩
    exact ⟨i+1, by omega, .inl rfl⟩
  have sa := (C.sparse a ha i hi ai).resolve_right big
  have sb := (C.sparse i hi b hb ib).resolve_left big
  have ne : C.rep a ≠ C.rep b := by
    intro eq
    have := congrArg C.pos eq
    rw [C.at_rep a ha,C.at_rep b hb] at this
    unfold Next at ai ib
    omega
  refine ⟨{C.rep a,C.rep b},card_pair ne,?_⟩
  intro u hu v
  rw [graph, C.mem_fiber.mp hu, mem_insert, mem_singleton]
  constructor
  · have := C.lt v
    rintro (iv | vi)
    · exact .inr (sb v (by unfold Next at iv ib; omega))
    exact .inl (sa v (by unfold Next at vi ai; omega))
  rintro (rfl | rfl)
  · rw [C.at_rep a ha]
    exact .inr ai
  rw [C.at_rep b hb]
  exact .inl ib

/-- Starting at any orientation, attain all scores up through the size
of any specified enlarged position. -/
theorem fiber_band (D : Arcs V) (o : Orients C.graph D) (i : ℕ) (hi : i < m)
    (big : ¬ C.Single i) (k : ℕ) (lo : score D ≤ k) (hiK : k ≤ (C.fiber i).card) :
    C.HasScore k := by
  obtain ⟨Y,size,adj⟩ := C.neighbors i hi big
  let x : C.fiber i ↪ V := Function.Embedding.subtype (· ∈ C.fiber i)
  let y : Y ↪ V := Function.Embedding.subtype (· ∈ Y)
  have disj : ∀ a b, x a ≠ y b := by
    intro a b eq
    have loop := (adj (x a) a.property (x a)).mpr (eq.symm ▸ (show y b ∈ Y from b.property))
    have := C.hm
    unfold graph Next at loop
    omega
  have neigh (a) (v) : C.graph (x a) v ↔ ∃ b, v = y b := by
    rw [adj (x a) a.property v]
    exact ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,by rintro ⟨b,rfl⟩; exact b.property⟩
  have two : Fintype.card Y = 2 := (Fintype.card_coe Y).trans size
  obtain ⟨E,_,_,high,band⟩ := twin_band C.graph D C.sym o x y disj neigh two.ge
  rw [Fintype.card_coe,two] at high
  exact band k lo (by omega)

/-- Turn all vertices in S into sources, preserving cyclic arcs elsewhere. -/
private def turned (S : Finset V) : Arcs V :=
  fun u v => C.graph u v ∧ v ∉ S ∧ (u ∈ S ∨ C.cyclic u v)

private theorem turned_orients {S : Finset V} (sub : S ⊆ C.extra) :
    Orients C.graph (C.turned S) := by
  intro u v
  refine ⟨And.left,?_,?_⟩
  · intro uv vu
    exact (C.cyclic_orients u v).2.1 (uv.2.2.resolve_left vu.2.1) (vu.2.2.resolve_left uv.2.1)
  intro edge
  have apart : u ∈ S → v ∈ S → False := by
    intro hu hv
    exact (C.one_main edge).elim (C.mem_extra.mp (sub hu)) (C.mem_extra.mp (sub hv))
  by_cases hu : u ∈ S
  · exact .inl ⟨edge,apart hu,.inl hu⟩
  by_cases hv : v ∈ S
  · exact .inr ⟨(C.sym u v).mp edge,hu,.inl hv⟩
  exact ((C.cyclic_orients u v).2.2 edge).imp
    (fun h => ⟨edge,hv,.inr h⟩) (fun h => ⟨(C.sym u v).mp edge,hu,.inr h⟩)

/-- Any old two-step walk through the next copy can use its unchanged
representative instead. A new source has no incoming arcs. -/
private theorem turn_one {S : Finset V} {x : V} (fresh : x ∉ S) (sub : insert x S ⊆ C.extra) :
    SameWalk (C.turned S) (C.turned (insert x S)) x := by
  have extra := C.mem_extra.mp (sub (mem_insert_self ..))
  have away {a : V} (ha : C.Main a) : a ∉ insert x S := fun h => C.mem_extra.mp (sub h) ha
  refine reroute _ _ x ?_ ?_ ?_ ?_ ?_
  · intro u v ux vx
    simp [turned,ux,vx]
  · intro loop
    exact (C.one_main loop.1).elim extra extra
  · exact fun loop => loop.2.1 (mem_insert_self ..)
  · intro u v ux xv
    have mainU := (C.one_main ux.1).resolve_right extra
    have mainV := (C.one_main xv.1).resolve_left extra
    have before := ux.2.2.resolve_left (fun hu => away mainU (mem_insert_of_mem hu))
    have after := xv.2.2.resolve_left fresh
    have left : C.cyclic u (C.rep (C.pos x)) := by
      rwa [cyclic,C.at_rep _ (C.lt x)]
    have right : C.cyclic (C.rep (C.pos x)) v := by
      rwa [cyclic,C.at_rep _ (C.lt x)]
    exact ⟨C.rep (C.pos x), ⟨Or.inl left,away (C.main_rep (C.lt x)),Or.inr left⟩,
      ⟨Or.inl right,away mainV,Or.inr right⟩⟩
  exact fun _ _ ux _ => (ux.2.1 (mem_insert_self ..)).elim

/-- All extra copies are now sources. Adding any one representative
still gives a general position set. -/
private theorem turned_lower : C.extra.card + 1 ≤ score (C.turned C.extra) := by
  let p := C.rep 0
  have hp : p ∉ C.extra := fun h =>
    C.mem_extra.mp h (C.main_rep (show 0 < m from lt_of_lt_of_le (by decide) C.hm))
  have avoid {u v : V} {n : ℕ} (ne : u ≠ v) (w : Walk (C.turned C.extra) n u v) :
      v ∉ C.extra := by
    cases n with
    | zero => exact (ne w).elim
    | succ n =>
      obtain ⟨_,_,last⟩ := Two.last_arc w
      exact last.2.1
  rw [← card_insert_of_notMem hp]
  apply score_bound
  rintro u _ v hv w hw uv vw _ ⟨_,_,a,b,_⟩
  have vp := (mem_insert.mp hv).resolve_right (avoid uv a)
  have wp := (mem_insert.mp hw).resolve_right (avoid vw b)
  exact vw (vp.trans wp.symm)

/-- Starting from the cyclic orientation, every score up to the
number of extra copies plus one is attained. -/
theorem cyclic_band (k : ℕ) (lo : score C.cyclic ≤ k) (hi : k ≤ C.extra.card + 1) :
    C.HasScore k := by
  let step (S T : Finset V) := T ⊆ C.extra ∧ ∃ x, x ∉ S ∧ T = insert x S
  have chain (T : Finset V) (sub : T ⊆ C.extra) : ReflTransGen step ∅ T := by
    induction T using Finset.induction_on with
    | empty => exact .refl
    | @insert x S fresh ih =>
      exact .tail (ih ((subset_insert x S).trans sub)) ⟨sub,x,fresh,rfl⟩
  have unit (S T) (h : step S T) : score (C.turned T) ≤ score (C.turned S) + 1 := by
    obtain ⟨sub,x,fresh,rfl⟩ := h
    exact score_step _ _ x (C.turn_one fresh sub)
  have start : C.turned ∅ = C.cyclic := by
    funext u v
    simp [turned, graph, cyclic]
    exact Or.inl
  rw [← start] at lo
  obtain ⟨T,path,eq⟩ := intermediate (fun S => score (C.turned S)) unit
    (chain C.extra (Subset.refl _)) lo (hi.trans C.turned_lower)
  refine ⟨C.turned T,C.turned_orients ?_,eq⟩
  rcases path.cases_tail with rfl | ⟨_,_,last⟩
  · exact empty_subset _
  exact last.1

end GPInterval.Copies.Cycle
