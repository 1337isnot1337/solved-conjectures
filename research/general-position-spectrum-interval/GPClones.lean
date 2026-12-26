import GPPaths

/-! # The middle interval on a join

The theorem clone_band distributes an independent part over occupied
positions of a geodesic. It then moves repeated profiles one at a time
while keeping each original position occupied. -/

/-! ## Distributing clones among positions on an alternating path -/

namespace GPInterval

open Finset

variable {X : Type*}

/-- Assign consecutive labels modulo n. The first n labels give representatives,
and the quotient is injective on each fiber and smaller than q. -/
theorem allocate [Fintype X] {n q : ℕ} (hn : 0 < n)
    (lo : n ≤ Fintype.card X) (hi : Fintype.card X ≤ n*q) :
    ∃ (f : X → Fin n) (rep : Fin n → X), (∀ i, f (rep i) = i) ∧
      ∀ i, (univ.filter (fun x => f x = i)).card ≤ q := by
  let e := Fintype.equivFin X
  let f (x : X) : Fin n := ⟨(e x).val % n, Nat.mod_lt _ hn⟩
  let rep (i : Fin n) := e.symm (i.castLE lo)
  refine ⟨f, rep, ?_, ?_⟩
  · intro i
    apply Fin.ext
    simp [f, rep, Nat.mod_eq_of_lt i.isLt]
  intro i
  apply le_trans _ (card_range q).le
  apply card_le_card_of_injOn (fun x => (e x).val / n)
  · intro x _
    rw [Nat.mul_comm] at hi
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr ((e x).isLt.trans_le hi))
  · intro x hx y hy hdiv
    have hmod : (e x).val % n = (e y).val % n :=
      congrArg Fin.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    dsimp only at hdiv
    apply e.injective
    apply Fin.ext
    calc
      _ = _ := (Nat.mod_add_div (e x).val n).symm
      _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]

end GPInterval

/-! Directed twins have identical outgoing arcs. In a putative collinear
triple, the walk from the middle vertex can therefore start at the first
vertex instead, bypassing the entire first segment. -/

namespace GPInterval
open Finset

variable {V X Y : Type*}

/-- Any set of independent twins with equal profiles is in general position.
All walks are taken in the full orientation. -/
theorem twins_general [DecidableEq V] (D : Arcs V) (x : X ↪ V) (y : Y ↪ V)
    (disj : ∀ i b, x i ≠ y b) (P : Profile X Y) (inc : Incidence D x y P)
    (S : Finset X) (same : ∀ i ∈ S, ∀ j ∈ S, P i = P j) : General D (S.image x) := by
  intro u hu v hv w _
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  rintro hij hjw _ ⟨m, n, left, right, shortest⟩
  have hm : 2 ≤ m := by
    cases m with
    | zero => exact False.elim (hij left)
    | succ m =>
      obtain ⟨a, ha, tail⟩ := left
      obtain ⟨b, _, rfl⟩ := (inc i a).1.mp ha
      cases m with
      | zero => exact False.elim (disj j b (Eq.symm tail))
      | succ m => omega
  cases n with
  | zero => exact hjw right
  | succ n =>
    obtain ⟨a, ha, tail⟩ := right
    have shortcut : D (x i) a := by
      rw [(inc i a).1, same i hi j hj]
      exact (inc j a).1.mp ha
    exact shortest (n+1) (by omega) ⟨a, shortcut, tail⟩

end GPInterval

/-! Concentrating duplicate profiles while preserving all two-step passages. -/

namespace GPInterval
open Finset Relation

variable {X Y : Type*}

/-- Keep one or more representatives of every profile in S. Change all
other vertices, one by one, to the profile of a fixed representative. -/
theorem concentrate [Fintype X] (P : Profile X Y) (S : Finset X)
    (cover : ∀ i, ∃ j ∈ S, P i = P j) (z : X) (hz : z ∈ S) :
    ∃ Q, Relation.ReflTransGen Change P Q ∧
      (∀ i ∈ S, Q i = P i) ∧ ∀ i, i ∉ S → Q i = P z := by
  classical
  let R (T : Finset X) : Profile X Y := fun i => if i ∈ T then P z else P i
  have fixed (T : Finset X) (away : Disjoint T S) (j : X) (hj : j ∈ S) :
      R T j = P j :=
    ite_eq_right (fun h => disjoint_left.mp away h hj)
  -- The representatives in S already witness every passage at every stage.
  have passage (T : Finset X) (away : Disjoint T S) (a b : Y) :
      Passage (R T) a b ↔ ∃ j ∈ S, a ∉ P j ∧ b ∈ P j := by
    constructor
    · rintro ⟨i, ha, hb⟩
      have rep : ∃ j ∈ S, R T i = P j := by
        by_cases hi : i ∈ T
        · exact ⟨z, hz, ite_eq_left hi⟩
        · simpa only [R, ite_eq_right hi] using cover i
      obtain ⟨j, hj, heq⟩ := rep
      rw [heq] at ha hb
      exact ⟨j, hj, ha, hb⟩
    · rintro ⟨j, hj, ha, hb⟩
      exact ⟨j, by rwa [fixed T away j hj], by rwa [fixed T away j hj]⟩
  have path (T : Finset X) (away : Disjoint T S) : ReflTransGen Change P (R T) := by
    induction T using Finset.induction_on with
    | empty => rw [show R ∅ = P by funext i; simp [R]]
    | @insert i T _ ih =>
      have away' := away.mono_left (subset_insert i T)
      refine .tail (ih away') ⟨i, ?_, fun a b =>
        (passage T away' a b).trans (passage _ away a b).symm⟩
      intro j hji
      simp [R, hji]
  have away : Disjoint (univ \ S) S := sdiff_disjoint
  exact ⟨_, path _ away, fixed _ away, fun i hi => ite_eq_left (mem_sdiff.mpr ⟨mem_univ i, hi⟩)⟩

end GPInterval

/-! Alternating ranks with a nonempty class of clones at every even rank. -/

namespace GPInterval
open Finset

variable {V X Y : Type*}

/-- Orient consecutive ranks forward and every longer edge backward.
The independent side has ranks 0,2,…,2s and the other side 1,3,…,2s−1.
Vertices of the same even rank have the same profile. -/
theorem clone_order [Fintype V] [Fintype Y] (U D : Arcs V) (sym : ∀ v w, U v w ↔ U w v)
    (orient : Orients U D) (x : X ↪ V) (y : Y ↪ V) (disj : ∀ i b, x i ≠ y b)
    (neigh : ∀ i v, U (x i) v ↔ ∃ b, v = y b)
    (cover : ∀ v, (∃ i, v = x i) ∨ (∃ b, v = y b))
    {s : ℕ} (f : X → Fin (s+1)) (surj : Function.Surjective f) (g : Y ≃ Fin s) :
    ∃ (E : Arcs V) (r : V → ℕ) (P : Profile X Y),
      Orients U E ∧ Incidence E x y P ∧ (∀ i j, f i = f j → P i = P j) ∧
      Ranked E univ r (2*s+1) ∧ (∀ i, r (x i) = 2*(f i).val) ∧
      (∀ b, r (y b) = 2*(g b).val+1) := by
  classical
  have labels (v : V) : ∃ k : ℕ, (∀ i, v = x i → k = 2*(f i).val) ∧
      (∀ b, v = y b → k = 2*(g b).val+1) := by
    rcases cover v with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨2*(f i).val, fun j h => by rw [x.injective h],
        fun b h => (disj i b h).elim⟩
    · exact ⟨2*(g b).val+1, fun i h => (disj i b h.symm).elim,
        fun c h => by rw [y.injective h]⟩
  choose r hx hy using labels
  have rx (i) := hx (x i) i rfl
  have ry (b) := hy (y b) b rfl
  have different (u v) (h : U u v) : r u ≠ r v := by
    intro e
    rcases cover u with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨c, rfl⟩ := (neigh i v).mp h
      rw [rx, ry] at e
      omega
    rcases cover v with ⟨j, rfl⟩ | ⟨c, rfl⟩
    · rw [ry, rx] at e
      omega
    rw [ry, ry] at e
    have eq : b = c := g.injective (Fin.ext (by omega))
    subst c
    have o := orient (y b) (y b)
    exact (o.2.2 h).elim (fun a => o.2.1 a a) (fun a => o.2.1 a a)
  let E : Arcs V := fun u v => U u v ∧ (r u + 1 = r v ∨ r v + 1 < r u)
  have valid : Orients U E := by
    intro u v
    refine ⟨fun h => h.1, ?_, ?_⟩
    · rintro ⟨_, h⟩ ⟨_, h'⟩
      omega
    · intro h
      have ne := different u v h
      by_cases forward : r u + 1 = r v ∨ r v + 1 < r u
      · exact .inl ⟨h, forward⟩
      · exact .inr ⟨(sym u v).mp h, by omega⟩
  let P : Profile X Y := fun i => univ.filter fun b => E (x i) (y b)
  refine ⟨E, r, P, valid, ?_, ?_, ?_, rx, ry⟩
  · intro i v
    simp only [P, mem_filter, mem_univ, true_and]
    constructor
    · constructor
      · intro h
        obtain ⟨b, rfl⟩ := (neigh i v).mp h.1
        exact ⟨b, h, rfl⟩
      · rintro ⟨b, h, rfl⟩
        exact h
    · constructor
      · intro h
        obtain ⟨b, rfl⟩ := (neigh i v).mp ((sym v (x i)).mp h.1)
        exact ⟨b, (valid _ _).2.1 h, rfl⟩
      · rintro ⟨b, h, rfl⟩
        exact ((valid _ _).2.2 ((neigh i _).mpr ⟨b, rfl⟩)).resolve_left h
  · intro i j eq
    ext b
    simp [P, E, neigh, rx, eq]
  · constructor
    · intro u _
      rcases cover u with ⟨i, rfl⟩ | ⟨b, rfl⟩
      · rw [rx]
        omega
      · rw [ry]
        omega
    · intro j hj
      by_cases h : j % 2 = 0
      · obtain ⟨i, hi⟩ := surj ⟨j / 2, by omega⟩
        refine ⟨x i, mem_univ _, ?_⟩
        rw [rx, hi]
        change 2*(j / 2) = j
        omega
      · refine ⟨y (g.symm ⟨j / 2, by omega⟩), mem_univ _, ?_⟩
        rw [ry, g.apply_symm_apply]
        change 2*(j / 2) + 1 = j
        omega
    · intro u _ v _ e
      refine ⟨?_, .inl e⟩
      rcases cover u with ⟨i, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases cover v with ⟨j, rfl⟩ | ⟨c, rfl⟩
      · rw [rx, rx] at e
        omega
      · exact (neigh i _).mpr ⟨c, rfl⟩
      · exact (sym _ _).mpr ((neigh j _).mpr ⟨b, rfl⟩)
      · rw [ry, ry] at e
        omega
    · rintro u v _ ⟨_, h⟩
      exact ⟨mem_univ _, by omega⟩

end GPInterval

/-! ## Interpolation by moving repeated profiles

Allocate the independent vertices to occupied positions of a spanning
geodesic, at most q per position. Concentrating the excess at one position
preserves all two-step passages and produces a large set of twins. -/

namespace GPInterval
open Finset Relation

variable {V X Y : Type*}

private theorem profile_unique {D : Arcs V} {x : X ↪ V} {y : Y ↪ V}
    {P Q : Profile X Y} (hp : Incidence D x y P) (hq : Incidence D x y Q) :
    P = Q := by
  funext i
  ext b
  have eq := (hp i (y b)).1.symm.trans (hq i (y b)).1
  simpa [y.injective.eq_iff] using eq

private theorem clone_low [Fintype V] [Fintype X]
    (D : Arcs V) (x : X ↪ V) (y : Y ↪ V)
    (cover : ∀ v, (∃ i, v = x i) ∨ (∃ b, v = y b))
    {s q : ℕ} (hq : 0 < q) (f : X → Fin (s+1)) (g : Y ≃ Fin s)
    (fib : ∀ i, (univ.filter (fun u => f u = i)).card ≤ q)
    (r : V → ℕ) (rank : Ranked D univ r (2*s+1))
    (rx : ∀ i, r (x i) = 2*(f i).val) (ry : ∀ b, r (y b) = 2*(g b).val+1) :
    score D ≤ 2*q := by
  classical
  obtain ⟨S, gen, size⟩ := score_max D
  rw [← size]
  apply rank_count D S r q gen
  · exact fun u _ v _ w _ => ranked_between D univ r _ rank
      (mem_univ u) (mem_univ v) (mem_univ w)
  intro j
  by_cases hx : ∃ i, r (x i) = j
  · obtain ⟨i, rfl⟩ := hx
    let T := univ.filter (fun u => f u = f i)
    have sub : (S.filter (fun v => r v = r (x i))) ⊆ T.image x := by
      intro v hv
      have eq := (mem_filter.mp hv).2
      rcases cover v with ⟨u, rfl⟩ | ⟨b, rfl⟩
      · rw [rx, rx] at eq
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, Fin.ext (by omega)⟩, rfl⟩
      · rw [rx, ry] at eq
        omega
    exact (card_le_card sub).trans (card_image_le.trans (fib (f i)))
  · have right : ∀ v, r v = j → ∃ b, v = y b := by
      intro v hv
      rcases cover v with ⟨i, rfl⟩ | hb
      · exact False.elim (hx ⟨i, hv⟩)
      · exact hb
    apply le_trans _ hq
    refine card_le_one.mpr fun u hu v hv => ?_
    have eu := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2
    obtain ⟨b, rfl⟩ := right u eu
    obtain ⟨c, rfl⟩ := right v ev
    rw [ry] at eu ev
    exact congrArg y (g.injective (Fin.ext (by omega)))

private theorem clone_high [Fintype V] [Fintype X] [Fintype Y]
    {F : Profile X Y → Arcs V} {x : X ↪ V} {y : Y ↪ V}
    (disj : ∀ i b, x i ≠ y b) (frame : Frame F x y)
    {s : ℕ} (P : Profile X Y) (f : X → Fin (s+1)) (rep : Fin (s+1) → X)
    (sectionEq : ∀ i, f (rep i) = i) (same : ∀ i j, f i = f j → P i = P j) :
    ∃ Q, ReflTransGen Change P Q ∧ Fintype.card X - s ≤ score (F Q) := by
  classical
  let S := univ.image rep
  let z := rep 0
  have hz : z ∈ S := mem_image_of_mem _ (mem_univ _)
  have cover : ∀ i, ∃ j ∈ S, P i = P j :=
    fun i => ⟨rep (f i), mem_image_of_mem _ (mem_univ _), same _ _ (sectionEq _).symm⟩
  obtain ⟨Q, path, keep, rest⟩ := concentrate P S cover z hz
  let W := insert z (univ \ S)
  have hz' : ∀ i ∈ W, Q i = P z := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact keep _ hz
    · exact rest i (mem_sdiff.mp hi).2
  have gen := twins_general _ x y disj Q (frame.1 Q) W
    (fun i hi j hj => (hz' i hi).trans (hz' j hj).symm)
  have lower := score_bound _ _ gen
  rw [card_image_of_injective W x.injective] at lower
  refine ⟨Q, path, le_trans ?_ lower⟩
  have hs : S.card ≤ s+1 := card_image_le.trans (by simp)
  unfold W
  rw [card_insert_of_notMem (by simp [hz]), card_univ_sdiff]
  omega

/-- The middle interval from balanced repetition to one large twin class. -/
theorem clone_band [Fintype V] [Fintype X] [Fintype Y]
    (U D : Arcs V) (sym : ∀ v w, U v w ↔ U w v) (orient : Orients U D)
    (x : X ↪ V) (y : Y ↪ V) (disj : ∀ i b, x i ≠ y b)
    (neigh : ∀ i v, U (x i) v ↔ ∃ b, v = y b)
    (cover : ∀ v, (∃ i, v = x i) ∨ (∃ b, v = y b))
    {s q k : ℕ} (sy : Fintype.card Y = s) (hq : 0 < q)
    (big : s+1 ≤ Fintype.card X) (room : Fintype.card X ≤ (s+1)*q)
    (lo : 2*q ≤ k) (hi : k ≤ Fintype.card X - s) :
    ∃ H, Orients U H ∧ score H = k := by
  obtain ⟨f, rep, sectionEq, fib⟩ := allocate (by omega) big room
  let g := Fintype.equivFinOfCardEq sy
  obtain ⟨E, r, P, oe, inc, same, rank, rx, ry⟩ :=
    clone_order U D sym orient x y disj neigh cover f (fun i => ⟨rep i, sectionEq i⟩) g
  have low := (clone_low E x y cover hq f g fib r rank rx ry).trans lo
  obtain ⟨F, P', frame, valid, rfl⟩ := build_frame U E sym oe x y disj neigh
  have eq := profile_unique inc (frame.1 P')
  subst P'
  obtain ⟨Q, path, high⟩ := clone_high disj frame P f rep sectionEq same
  obtain ⟨R, _, hr⟩ := intermediate (fun T => score (F T)) (change_step disj frame)
    path low (hi.trans high)
  exact ⟨F R, valid R, hr⟩

end GPInterval
