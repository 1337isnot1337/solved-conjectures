import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Relation
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Triangulations of closed oriented surfaces, homotopy of closed walks and width

Definitions for the results page of Hutchinson, Richter and Seymour's uniform width question,
and the edge-path group. A closed walk is contractible when backtracks and moves across faces
reduce it to a point. This holds as soon as its product is trivial for every flat labeling of
the directed edges by elements of a group.
-/

namespace WidthSurface

/-- A simple triangulation of a connected closed oriented surface. `face a b c` says that `a b c`
are the corners of a face in the positive direction. Every directed edge has exactly one face on
its left, and the faces at a vertex form a single cycle. -/
structure Triangulation (V : Type*) where
  graph : SimpleGraph V
  face : V → V → V → Prop
  rotate : ∀ {a b c}, face a b c → face b c a
  adj_iff : ∀ {a b}, graph.Adj a b ↔ ∃ c, face a b c
  unique : ∀ {a b c d}, face a b c → face a b d → c = d
  link : ∀ {v a b}, graph.Adj v a → graph.Adj v b → Relation.ReflTransGen (face v) a b
  connected : graph.Connected

namespace Triangulation

variable {V : Type*} (T : Triangulation V)

/-- The genus is `g`, by Euler's formula `V - E + F = 2 - 2g`. Each face has three positively
directed corner sequences. -/
def HasGenus (g : ℕ) : Prop :=
  ∃ F : ℕ, Nat.card {t : V × V × V // T.face t.1 t.2.1 t.2.2} = 3 * F ∧
    Nat.card V + F + 2 * g = Nat.card T.graph.edgeSet + 2

/-- An elementary homotopy of vertex sequences: removing a backtrack, or crossing a face. -/
inductive Step : List V → List V → Prop
  | back (p q : List V) (a b : V) : T.graph.Adj a b → Step (p ++ a :: b :: a :: q) (p ++ a :: q)
  | cross (p q : List V) (a b c : V) : (T.face a b c ∨ T.face c b a) →
      Step (p ++ a :: b :: c :: q) (p ++ a :: c :: q)

/-- A closed walk is contractible if elementary homotopies and their inverses reduce it to its
starting vertex. -/
def Contractible {v : V} (w : T.graph.Walk v v) : Prop :=
  Relation.EqvGen T.Step w.support [v]

/-- The width of a triangulation: the least length of a noncontractible closed walk, attained by
a cycle. For a triangulation this is its representativity. -/
def HasWidth (r : ℕ) : Prop :=
  (∀ (v : V) (w : T.graph.Walk v v), w.length < r → T.Contractible w) ∧
    ∃ (v : V) (w : T.graph.Walk v v), w.IsCycle ∧ w.length = r ∧ ¬ T.Contractible w

/-- A labeling of the directed edges by group elements that is trivial around every edge and
every face. -/
structure Flat {Γ : Type*} [Group Γ] (φ : V → V → Γ) : Prop where
  back : ∀ {a b}, T.graph.Adj a b → φ a b * φ b a = 1
  cross : ∀ {a b c}, T.face a b c → φ a b * φ b c = φ a c

/-- The product of a labeling along a vertex sequence. -/
def lab {Γ : Type*} [Group Γ] (φ : V → V → Γ) : List V → Γ
  | [] => 1
  | [_] => 1
  | a :: b :: t => φ a b * lab φ (b :: t)

theorem lab_append {Γ : Type*} [Group Γ] (φ : V → V → Γ) (p : List V) (a : V) (q : List V) :
    lab φ (p ++ a :: q) = lab φ (p ++ [a]) * lab φ (a :: q) := by
  induction p with
  | nil => simp [lab]
  | cons b p ih => cases p with
    | nil => simp [lab]
    | cons c p => simpa [lab, mul_assoc] using ih

variable {T}

theorem Flat.adj_of_face (_ : T.graph.Connected) {a b c : V} (h : T.face a b c) :
    T.graph.Adj a b ∧ T.graph.Adj b c ∧ T.graph.Adj c a :=
  ⟨T.adj_iff.2 ⟨_, h⟩, T.adj_iff.2 ⟨_, T.rotate h⟩, T.adj_iff.2 ⟨_, T.rotate (T.rotate h)⟩⟩

theorem Flat.step {Γ : Type*} [Group Γ] {φ : V → V → Γ} (h : T.Flat φ) {l m : List V}
    (s : T.Step l m) : lab φ l = lab φ m := by
  cases s with
  | back p q a b hab =>
    rw [lab_append, lab_append φ p a q]
    simp only [lab]
    rw [← mul_assoc (φ a b), h.back hab, one_mul]
  | cross p q a b c hf =>
    rw [lab_append, lab_append φ p a (c :: q)]
    simp only [lab]
    rw [← mul_assoc (φ a b)]
    rcases hf with hf | hf
    · rw [h.cross hf]
    · have ⟨h1, h2, h3⟩ := Flat.adj_of_face T.connected hf
      have e1 := h.back h1
      have e2 := h.back h2
      have e3 := h.back h3
      have e4 := h.cross hf
      have : φ a b * φ b c = φ a c := by
        rw [eq_inv_of_mul_eq_one_right e2, eq_inv_of_mul_eq_one_right e1, ← mul_inv_rev, e4,
          eq_inv_of_mul_eq_one_left e3]
      rw [this]

/-- A contractible closed walk has trivial product for every flat labeling. -/
theorem Contractible.lab_eq {Γ : Type*} [Group Γ] {φ : V → V → Γ} (h : T.Flat φ) {v : V}
    {w : T.graph.Walk v v} (hw : T.Contractible w) : lab φ w.support = 1 := by
  have : ∀ l m, Relation.EqvGen T.Step l m → lab φ l = lab φ m := by
    intro l m e
    induction e with
    | rel _ _ s => exact h.step s
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  simpa [lab] using this _ _ hw

/-! ### The edge-path group -/

theorem ctx (p q : List V) {l m : List V} (h : Relation.EqvGen T.Step l m) :
    Relation.EqvGen T.Step (p ++ l ++ q) (p ++ m ++ q) := by
  induction h with
  | rel l m s =>
    refine .rel _ _ ?_
    cases s with
    | back p' q' a b hab => simpa using Step.back (p ++ p') (q' ++ q) a b hab
    | cross p' q' a b c hf => simpa using Step.cross (p ++ p') (q' ++ q) a b c hf
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem rev {l m : List V} (h : Relation.EqvGen T.Step l m) :
    Relation.EqvGen T.Step l.reverse m.reverse := by
  induction h with
  | rel l m s =>
    refine .rel _ _ ?_
    cases s with
    | back p q a b hab => simpa using Step.back q.reverse p.reverse a b hab
    | cross p q a b c hf => simpa using Step.cross q.reverse p.reverse c b a hf.symm
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Homotopy of walks with the same ends. -/
def Hom {a b : V} (p q : T.graph.Walk a b) : Prop := Relation.EqvGen T.Step p.support q.support

theorem Hom.append {a b c : V} {p p' : T.graph.Walk a b} {q q' : T.graph.Walk b c}
    (hp : Hom p p') (hq : Hom q q') : Hom (p.append q) (p'.append q') := by
  have h1 : Hom (p.append q) (p'.append q) := by
    unfold Hom
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append]
    simpa using ctx [] q.support.tail hp
  have h2 : Hom (p'.append q) (p'.append q') := by
    unfold Hom
    rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    simpa using ctx p'.support.dropLast [] hq
  exact .trans _ _ _ h1 h2

theorem Hom.reverse {a b : V} {p q : T.graph.Walk a b} (h : Hom p q) :
    Hom p.reverse q.reverse := by
  unfold Hom
  rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_reverse]
  exact rev h

theorem hom_reverse {a b : V} (p : T.graph.Walk a b) :
    Hom (p.append p.reverse) SimpleGraph.Walk.nil := by
  induction p with
  | nil => exact .refl _
  | @cons a b c h p ih =>
    have e : (SimpleGraph.Walk.cons h p).append (SimpleGraph.Walk.cons h p).reverse =
        ((SimpleGraph.Walk.cons h .nil).append (p.append p.reverse)).append
          (SimpleGraph.Walk.cons h.symm .nil) := by
      simp [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.append_assoc]
    rw [e]
    refine .trans _ _ _ (((show Hom _ _ from .refl _).append ih).append (.refl _)) ?_
    exact .rel _ _ (by simpa using Step.back [] [] a b h)

/-- Closed walks at `v` up to homotopy. -/
def loops (T : Triangulation V) (v : V) : Setoid (T.graph.Walk v v) where
  r := Hom
  iseqv := ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩

/-- The edge-path group at `v`. -/
def Loop (T : Triangulation V) (v : V) : Type _ := Quotient (loops T v)

instance (v : V) : Group (Loop T v) :=
  letI : Mul (Loop T v) := ⟨Quotient.map₂ (·.append ·) fun _ _ h _ _ h' => Hom.append h h'⟩
  letI : Inv (Loop T v) := ⟨Quotient.map (·.reverse) fun _ _ h => Hom.reverse h⟩
  letI : One (Loop T v) := ⟨Quotient.mk _ .nil⟩
  Group.ofLeftAxioms
    (by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      exact congrArg (Quotient.mk _) (SimpleGraph.Walk.append_assoc a b c).symm)
    (by rintro ⟨a⟩; rfl)
    (by
      rintro ⟨a⟩
      refine Quotient.sound (?_ : Hom _ _)
      simpa using hom_reverse a.reverse)

/-- The class of a closed walk. -/
def Loop.mk {v : V} (p : T.graph.Walk v v) : Loop T v := Quotient.mk (loops T v) p

theorem Loop.mk_mul {v : V} (p q : T.graph.Walk v v) :
    Loop.mk p * Loop.mk q = Loop.mk (p.append q) := rfl

theorem Loop.sound {v : V} {p q : T.graph.Walk v v} (h : Hom p q) : Loop.mk p = Loop.mk q :=
  Quotient.sound h

open Classical in
/-- A closed walk is contractible once its product is trivial for every flat labeling. -/
theorem contractible_of_lab {V : Type} {T : Triangulation V} {v : V} (w : T.graph.Walk v v)
    (h : ∀ (Γ : Type) [Group Γ] (φ : V → V → Γ), T.Flat φ → lab φ w.support = 1) :
    T.Contractible w := by
  let P : ∀ a, T.graph.Walk v a := fun a =>
    if e : v = a then SimpleGraph.Walk.nil.copy rfl e else (T.connected.preconnected v a).some
  have Pv : P v = .nil := by simp [P]
  let φ : V → V → Loop T v := fun a b =>
    if e : T.graph.Adj a b then
      Loop.mk ((P a).append ((SimpleGraph.Walk.cons e .nil).append (P b).reverse))
    else 1
  have join : ∀ {a b : V} (p : T.graph.Walk a b) {c : V} (q : T.graph.Walk b c),
      Loop.mk ((P a).append (p.append (P b).reverse)) *
        Loop.mk ((P b).append (q.append (P c).reverse)) =
      Loop.mk ((P a).append ((p.append q).append (P c).reverse)) := by
    intro a b p c q
    rw [Loop.mk_mul]
    refine Loop.sound ?_
    have h1 : Hom ((P b).reverse.append (P b)) .nil := by simpa using hom_reverse (P b).reverse
    have h2 := ((show Hom ((P a).append p) _ from .refl _).append h1).append
      (show Hom (q.append (P c).reverse) _ from .refl _)
    simpa [SimpleGraph.Walk.append_assoc] using h2
  have one : ∀ {a : V} (p : T.graph.Walk a a), Hom p .nil →
      Loop.mk ((P a).append (p.append (P a).reverse)) = 1 := by
    intro a p hp
    refine Loop.sound (q := .nil) ?_
    refine .trans _ _ _ ((show Hom (P a) _ from .refl _).append (hp.append (.refl _))) ?_
    exact hom_reverse (P a)
  have flat : T.Flat φ := by
    constructor
    · intro a b hab
      simp only [φ, dite_eq_left hab, dite_eq_left hab.symm]
      rw [join]
      exact one _ (.rel _ _ (by simpa using Step.back [] [] a b hab))
    · intro a b c hf
      obtain ⟨h1, h2, h3⟩ := Flat.adj_of_face T.connected hf
      simp only [φ, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3.symm]
      rw [join]
      refine Loop.sound ?_
      refine (show Hom (P a) _ from .refl _).append (Hom.append ?_ (.refl _))
      exact .rel _ _ (by simpa using Step.cross [] [] a b c (.inl hf))
  have tele : ∀ {a b : V} (p : T.graph.Walk a b), lab φ p.support =
      Loop.mk ((P a).append (p.append (P b).reverse)) := by
    intro a b p
    induction p with
    | nil => simpa [lab] using (one .nil (.refl _)).symm
    | @cons a b c hab p ih =>
      have e : lab φ (SimpleGraph.Walk.cons hab p).support = φ a b * lab φ p.support := by
        cases p <;> simp [lab]
      rw [e, ih]
      simp only [φ, dite_eq_left hab]
      rw [join]
      rfl
  have := h (Loop T v) φ flat
  rw [tele, Pv] at this
  have e : Hom _ _ := Quotient.exact (this : Loop.mk _ = Loop.mk .nil)
  simpa [Contractible, Hom] using e

end Triangulation
end WidthSurface
