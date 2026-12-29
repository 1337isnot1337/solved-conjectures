import GPAlmostDefs

/-! # The canonical orientation of a path and its chords

The two boundary directions determine the same orientation on the path.
A uniform shift of its indices preserves every internal walk. Reversing
the indices reverses every internal walk, including those of length zero.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {P Q : Finset V} {r s : V → ℕ}
    {a b : V} {n k : ℕ}

theorem step_rank (ord : PathOrder U P r) : Ranked (Step U P r) P r P.card := by
  refine ⟨ord.lt, ord.onto, ?_, fun _ _ _ h => ⟨h.1,h.2.2.2.1⟩⟩
  intro a ha b hb eq
  exact ⟨ha,hb,ord.next a ha b hb eq,by omega,by omega⟩

theorem step_walk_up (ord : PathOrder U P r) (ha : a ∈ P) (hb : b ∈ P)
    (le : r a ≤ r b) : Walk (Step U P r) (r b - r a) a b := by
  rcases le.eq_or_lt with eq | lt
  · rw [eq, Nat.sub_self]
    exact ord.inj a ha b hb eq
  exact walk_up (step_rank ord) ha hb lt

theorem step_sub (sub : P ⊆ Q) (shift : ∀ v ∈ P, s v = r v + k)
    (step : Step U P r a b) : Step U Q s a b := by
  obtain ⟨ha,hb,ab,le,ne⟩ := step
  rw [Step, shift a ha, shift b hb]
  exact ⟨sub ha,sub hb,ab,by omega,by omega⟩

theorem step_walk_sub (sub : P ⊆ Q) (shift : ∀ v ∈ P, s v = r v + k)
    (w : Walk (Step U P r) n a b) : Walk (Step U Q s) n a b :=
  lift_walk (fun _ _ => step_sub sub shift) w

theorem step_walk_shift (shift : ∀ v ∈ P, s v = r v + k) :
    Walk (Step U P s) n a b ↔ Walk (Step U P r) n a b := by
  refine ⟨lift_walk ?_, step_walk_sub (Subset.refl _) shift⟩
  rintro x y ⟨hx,hy,xy,le,ne⟩
  rw [shift x hx,shift y hy] at le ne
  exact ⟨hx,hy,xy,by omega,by omega⟩

private theorem rev_walk {E : Arcs V} (rev : ∀ u v, D u v ↔ E v u) :
    Walk D n a b ↔ Walk E n b a := by
  induction n generalizing a with
  | zero => exact eq_comm
  | succ n ih =>
    constructor
    · rintro ⟨y,ay,yb⟩
      exact Two.append ((ih (a := y)).mp yb) (show Walk E 1 y a from
        ⟨a,(rev a y).mp ay,rfl⟩)
    intro w
    obtain ⟨y,by',ya⟩ := Two.last_arc w
    exact ⟨y,(rev a y).mpr ya,(ih (a := y)).mpr by'⟩

theorem step_walk_rev (sym : ∀ u v, U u v ↔ U v u) (_ord : PathOrder U P r)
    (bound : ∀ v ∈ P, r v ≤ k) (flip : ∀ v ∈ P, s v = k - r v) :
    Walk (Step U P s) n a b ↔ Walk (Step U P r) n b a := by
  apply rev_walk
  intro u v
  constructor
  · rintro ⟨hu,hv,uv,le,ne⟩
    rw [flip u hu,flip v hv] at le ne
    have := bound u hu
    have := bound v hv
    exact ⟨hv,hu,(sym u v).mp uv,by omega,by omega⟩
  rintro ⟨hv,hu,vu,le,ne⟩
  have := bound u hu
  have := bound v hv
  rw [Step,flip u hu,flip v hv]
  exact ⟨hu,hv,(sym u v).mpr vu,by omega,by omega⟩

theorem step_eq_out (ord : PathOrder U P r) (o : Orients U D)
    (rank : Ranked D P r P.card) (ha : a ∈ P) (hb : b ∈ P) :
    Step U P r a b ↔ D a b := by
  constructor
  · rintro ⟨_,_,ab,le,ne⟩
    refine ((o a b).2.2 ab).resolve_right fun ba => ?_
    have h := (rank.step b a ha ba).2
    have diff : r a ≠ r b := fun eq => by
      have e := ord.inj a ha b hb eq
      subst b
      exact (o a a).2.1 ba ba
    exact (o b a).2.1 ba (rank.next a ha b hb (by omega))
  exact fun ab => ⟨ha,hb,(o a b).1 ab,(rank.step _ _ hb ab).2,fun eq =>
    (o a b).2.1 ab (rank.next b hb a ha eq)⟩

theorem step_walk_out (ord : PathOrder U P r) (o : Orients U D)
    (rank : Ranked D P r P.card) (ha : a ∈ P) (hb : b ∈ P) :
    Walk (Step U P r) n a b ↔ Walk D n a b := by
  refine ⟨lift_walk (fun _ _ h => (step_eq_out ord o rank h.1 h.2.1).mp h), ?_⟩
  intro w
  induction n generalizing a with
  | zero => exact w
  | succ n ih =>
    obtain ⟨y,ay,yb⟩ := w
    have hy := (walk_bound rank hb yb).1
    exact ⟨y,(step_eq_out ord o rank ha hy).mpr ay,ih hy yb⟩

theorem step_eq_in (ord : PathOrder U P r) (o : Orients U D)
    (rank : Ranked (Bip.rev D) P (fun v => P.card - 1 - r v) P.card)
    (ha : a ∈ P) (hb : b ∈ P) : Step U P r a b ↔ D a b := by
  have := ord.lt a ha
  have := ord.lt b hb
  constructor
  · rintro ⟨_,_,ab,le,ne⟩
    refine ((o a b).2.2 ab).resolve_right fun ba => ?_
    have h := (rank.step a b hb ba).2
    have diff : r a ≠ r b := fun eq => by
      have e := ord.inj a ha b hb eq
      subst b
      exact (o a a).2.1 ba ba
    exact (o b a).2.1 ba (rank.next b hb a ha (by omega))
  intro ab
  have h := (rank.step b a ha ab).2
  exact ⟨ha,hb,(o a b).1 ab,by omega,fun eq =>
    (o a b).2.1 ab (rank.next a ha b hb (by omega))⟩

theorem step_walk_in (ord : PathOrder U P r) (o : Orients U D)
    (rank : Ranked (Bip.rev D) P (fun v => P.card - 1 - r v) P.card)
    (ha : a ∈ P) (_hb : b ∈ P) : Walk (Step U P r) n a b ↔ Walk D n a b := by
  refine ⟨lift_walk (fun _ _ h => (step_eq_in ord o rank h.1 h.2.1).mp h), ?_⟩
  intro w
  induction n generalizing a with
  | zero => exact w
  | succ n ih =>
    obtain ⟨y,ay,yb⟩ := w
    have hy := (rank.step y a ha ay).1
    exact ⟨y,(step_eq_in ord o rank ha hy).mpr ay,ih hy yb⟩

end GPInterval.Rank.Pair.Top
