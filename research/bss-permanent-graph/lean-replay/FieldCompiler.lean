import Lemma2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Nous.BSS
attribute [local instance] Classical.propDecidable

inductive Op where
  | add | sub | mul | div
deriving DecidableEq

abbrev Reg (A : Type) := Nat → A

def push {A : Type} (v : A) (r : Reg A) : Reg A
  | 0 => v
  | n+1 => r n

def Op.lower {P : Type} [Ring P] (o : Op) (l r : P × P) : P × P :=
  match o with
  | .add => (l.1*r.2 + r.1*l.2, l.2*r.2)
  | .sub => (l.1*r.2 - r.1*l.2, l.2*r.2)
  | .mul => (l.1*r.1, l.2*r.2)
  | .div => (l.1*r.2, l.2*r.1)

def Op.act {K : Type} [Field K] (o : Op) (a b : K) : K :=
  match o with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b

def cross {P : Type} [Ring P] (l r : P × P) := l.1*r.2 - r.1*l.2

def defined {P K : Type} [CommRing P] [Field K]
    (ev : P →+* K) (v : P × P) : Prop := ev v.2 ≠ 0

def value {P K : Type} [CommRing P] [Field K]
    (ev : P →+* K) (v : P × P) := ev v.1 / ev v.2

theorem lower_defined {P K : Type} [CommRing P] [Field K]
    (ev : P →+* K) (o : Op) (l r : P × P)
    (hl : defined ev l) (hr : defined ev r)
    (ho : o = .div → ev r.1 ≠ 0) :
    defined ev (o.lower l r) := by
  change ev l.2 ≠ 0 at hl
  change ev r.2 ≠ 0 at hr
  cases o with
  | add => simpa [defined, Op.lower] using mul_ne_zero hl hr
  | sub => simpa [defined, Op.lower] using mul_ne_zero hl hr
  | mul => simpa [defined, Op.lower] using mul_ne_zero hl hr
  | div => simpa [defined, Op.lower] using mul_ne_zero hl (ho rfl)

theorem lower_value {P K : Type} [CommRing P] [Field K]
    (ev : P →+* K) (o : Op) (l r : P × P)
    (hl : defined ev l) (hr : defined ev r)
    (ho : o = .div → ev r.1 ≠ 0) :
    value ev (o.lower l r) = o.act (value ev l) (value ev r) := by
  change ev l.2 ≠ 0 at hl
  change ev r.2 ≠ 0 at hr
  cases o with
  | add => simp only [value, Op.lower, Op.act, map_add, map_mul]; field_simp [hl, hr]
  | sub => simp only [value, Op.lower, Op.act, map_sub, map_mul]; field_simp [hl, hr]
  | mul => simp only [value, Op.lower, Op.act, map_mul]; field_simp [hl, hr]
  | div =>
    have h := ho rfl
    simp only [value, Op.lower, Op.act, map_mul]
    field_simp [hl, hr, h]

theorem cross_zero {P K : Type} [CommRing P] [Field K]
    (ev : P →+* K) (l r : P × P)
    (hl : defined ev l) (hr : defined ev r) :
    ev (cross l r) = 0 ↔ value ev l = value ev r := by
  change ev l.2 ≠ 0 at hl
  change ev r.2 ≠ 0 at hr
  simp [cross, value, sub_eq_zero, div_eq_div_iff hl hr]

inductive Src where
  | leaf (b : Bool)
  | step (o : Op) (i j : Nat) (next : Src)
  | test (i j : Nat) (yes no : Src)

def bump : Option (Bool × Nat) → Option (Bool × Nat) :=
  Option.map (fun p => (p.1, p.2+1))

noncomputable def Src.run {K : Type} [Field K] (r : Reg K) : Src → Option (Bool × Nat)
  | .leaf b => some (b,0)
  | .step o i j t =>
    if o = .div ∧ r j = 0 then none else bump (t.run (push (o.act (r i) (r j)) r))
  | .test i j t u =>
    bump (if r i = r j then t.run r else u.run r)

def Src.compile {P : Type} [Ring P] (r : Reg (P × P)) : Src → Tree P
  | .leaf b => .leaf b
  | .step o i j t =>
    let u := t.compile (push (o.lower (r i) (r j)) r)
    if o = .div then .guard (r j).1 u else u
  | .test i j t u => .test (cross (r i) (r j)) (t.compile r) (u.compile r)

@[simp] theorem map_bump (z : Option (Bool × Nat)) :
    (bump z).map Prod.fst = z.map Prod.fst := by cases z <;> rfl

theorem Src.compile_sound {P K : Type} [CommRing P] [Field K]
    {X : Type} (ev : X → P →+* K)
    (t : Src) (x : X) (r : Reg (P × P)) (h : ∀ i, defined (ev x) (r i)) :
    (t.compile r).run (fun p y => ev y p) x =
      (t.run (fun i => value (ev x) (r i))).map Prod.fst := by
  induction t generalizing r with
  | leaf b => rfl
  | step o i j t ih =>
    by_cases bad : o = .div ∧ ev x (r j).1 = 0
    · obtain ⟨rfl, hn⟩ := bad
      simp [Src.compile, Tree.run, Src.run, value, hn]
    · have hn : o = .div → ev x (r j).1 ≠ 0 := fun ho hz => bad ⟨ho,hz⟩
      let r' := push (o.lower (r i) (r j)) r
      have h' : ∀ k, defined (ev x) (r' k) := by
        intro k
        cases k with
        | zero => exact lower_defined _ _ _ _ (h i) (h j) hn
        | succ k => exact h k
      have eqr : (fun k => value (ev x) (r' k)) =
          push (o.act (value (ev x) (r i)) (value (ev x) (r j)))
            (fun k => value (ev x) (r k)) := by
        funext k; cases k with
        | zero => exact lower_value _ _ _ _ (h i) (h j) hn
        | succ k => rfl
      have hbad : ¬ (o = .div ∧ value (ev x) (r j) = 0) := by
        intro hh
        exact hn hh.1 ((div_eq_zero_iff.mp hh.2).resolve_right (h j))
      have hh := ih r' h'
      rw [eqr] at hh
      by_cases ho : o = .div
      · have hval : value (ev x) (r j) ≠ 0 := fun hv => hbad ⟨ho,hv⟩
        simpa [Src.compile, Src.run, Tree.run, ho, hn ho, hval, r'] using hh
      · simpa [Src.compile, Src.run, ho, r'] using hh
  | test i j t u iht ihu =>
    simp only [Src.compile, Src.run, Tree.run, map_bump]
    by_cases he : value (ev x) (r i) = value (ev x) (r j)
    · simp [he, (cross_zero _ _ _ (h i) (h j)).mpr he, iht r h]
    · simp [he, mt (cross_zero _ _ _ (h i) (h j)).mp he, ihu r h]

#print axioms Src.compile_sound
end Nous.BSS
