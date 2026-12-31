import WildRepairBounds

/-! # Two isolated triples and both orders of repair -/

namespace WildExchange.Double
attribute [local irreducible] independent
open Finset WildFour

variable {V C : Type*} [Fintype C] (F : Factorization V C) (P : Layout V)

def frozen (Q : Layout V) (p : Port) (c : C) : Prop :=
    step F Q c none = some p ∧ step F Q c (some (left p)) = some (right p)

omit [Fintype C] in
/-- Pull the root mate into p, leaving the other two positions untouched. -/
private theorem pull (Q : Layout V) (p : Port)
    (r : Q none = P none)
    (a : Q (some p) = P (some (target F P p)))
    (b : Q (some (left p)) = P (some (left p)))
    (d : Q (some (right p)) = P (some (right p))) :
    frozen F Q p (label F P p) := by
  constructor
  · apply Q.symm_apply_eq.mpr
    rw [r,a]
    exact P.symm_apply_eq.mp (target_eq F P p)
  apply Q.symm_apply_eq.mpr
  rw [b,d]
  exact P.symm_apply_eq.mp (edge F P p)

private theorem fix_other (won : bad F P = ∅) {s} (_h : s ∈ moves (target F P))
    (p : Port) (a : p.1 = (origin (target F P) s).1)
    (z : p ≠ origin (target F P) s) :
    change P (act (target F P) s) (some p) = P (some p) := by
  have b : p ≠ target F P (origin (target F P) s) :=
    fun e => away F P won _ ((congrArg Prod.fst e.symm).trans a)
  simp [change,act,Equiv.swap_apply_def,z,b]

theorem single (won : bad F P = ∅) {s} (h : s ∈ moves (target F P)) :
    let p := origin (target F P) s
    frozen F (change P (act (target F P) s)) p (label F P p) := by
  intro p
  refine pull F P _ _ (change_root _ _) ?_ ?_ ?_
  · simp [change,act,p]
  · exact fix_other F P won h _ rfl
      ((by decide +kernel : ∀ j : Port, left j ≠ j) p)
  exact fix_other F P won h _ rfl
    ((by decide +kernel : ∀ j : Port, right j ≠ j) p)
omit [Fintype C] in
theorem preserves (Q : Layout V) {s : Move} {p : Port} {c}
    (h : frozen F Q p c) (a : p.1 ≠ s.1.1) (b : p.1 ≠ s.2.1) :
    frozen F (change Q s) p c := by
  have keep (q : Port) (same : q.1 = p.1) : change Q s (some q) = Q (some q) := by
    have z : q ≠ s.1 := fun e => a (same.symm.trans (congrArg Prod.fst e))
    have w : q ≠ s.2 := fun e => b (same.symm.trans (congrArg Prod.fst e))
    simp [change,Equiv.swap_apply_def,z,w]
  constructor
  · apply (change Q s).symm_apply_eq.mpr
    rw [change_root,keep p rfl]
    exact Q.symm_apply_eq.mp h.1
  apply (change Q s).symm_apply_eq.mpr
  rw [keep (left p) rfl,keep (right p) rfl]
  exact Q.symm_apply_eq.mp h.2

/-- Both exchanges are required to return to this particular win.
There may be other winning partitions nearby. -/
def square (Q : Layout V) : Prop :=
  Q none = P none ∧
  ∃ s t : Move, ∃ c d : C, separated s t ∧ c ≠ d ∧
    frozen F Q s.1 c ∧ frozen F Q t.1 d ∧
    c ∈ bad F Q ∧ d ∈ bad F Q ∧
    d ∈ bad F (change Q s) ∧ c ∈ bad F (change Q t) ∧
    change (change Q s) t = P ∧ change (change Q t) s = P

theorem repairs (won : bad F P = ∅) {e} (h : e ∈ independent (target F P)) :
    square F P (start P (target F P) e) := by
  obtain ⟨u,v⟩ := e
  obtain ⟨hu,hv,_⟩ := membership h
  let s := act (target F P) u
  let t := act (target F P) v
  let c := label F P s.1
  let d := label F P t.1
  let Q := start P (target F P) (u,v)
  have sep : separated s t := separated_of (away F P won) h
  have diff : c ≠ d := by
    intro eq
    have same : s.2 = t.2 := Option.some.inj
      (((target_eq F P s.1).symm.trans (congrArg (fun j => step F P j none) eq)).trans
        (target_eq F P t.1))
    exact sep.2.2.2.2.2 (congrArg Prod.fst same)
  have l : frozen F (change P s) s.1 c := single F P won hu
  have r : frozen F (change P t) t.1 d := single F P won hv
  have rev : Q = change (change P t) s := commutes P (away F P won) h
  have fh : frozen F Q s.1 c :=
    preserves F _ (s := t) l sep.2.2.1 sep.2.2.2.1
  have gh : frozen F Q t.1 d := by
    rw [rev]
    exact preserves F _ r sep.2.2.1.symm sep.2.2.2.2.1.symm
  have x : change Q s = change P t := by rw [rev,undo]
  have y : change Q t = change P s := undo _ _
  refine ⟨by simp [start,change_root],s,t,c,d,sep,diff,fh,gh,
    isolates F Q _ _ fh.1 fh.2,isolates F Q _ _ gh.1 gh.2,
    ?_,?_,?_,?_⟩
  · exact x.symm ▸ isolates F _ _ _ r.1 r.2
  · exact y.symm ▸ isolates F _ _ _ l.1 l.2
  · exact (congrArg (fun R => change R t) x).trans (undo _ _)
  exact (congrArg (fun R => change R s) y).trans (undo _ _)

end WildExchange.Double

/-!
# Recognizing a single exchange on two blocks

A witness is expressed using only the equivalence relation of the
new partition. At most one such exchange meets a given old block.
-/

namespace WildExchange.Double
open Finset

variable {V : Type*} (P Q : Layout V)

def block (s : Move) (i : Block) := i = s.1.1 ∨ i = s.2.1
def key (s : Move) : Token := {s.1,s.2}
def go (s : Move) := Equiv.swap s.1 s.2

def relative (a b : Port) := together Q (P (some a)) (P (some b))

def Witness (s : Move) : Prop :=
  s.1.1 ≠ s.2.1 ∧ ∀ a b, block s a.1 →
    (relative P Q a b ↔ (go s a).1 = (go s b).1)

def Placed (s : Move) :=
  s.1.1 ≠ s.2.1 ∧ ∀ a : Port, block s a.1 → Q (some a) = P (some (go s a))

theorem holds {s : Move} (h : Placed P Q s) : Witness P Q s := by
  have first (a : Port) (ha : block s a.1) : block s (go s a).1 := by
    by_cases l : a = s.1
    · subst a
      simp [go,block]
    by_cases r : a = s.2
    · subst a
      simp [go,block]
    simpa [go,Equiv.swap_apply_def,l,r] using ha
  have read (a : Port) (ha : block s a.1) :
      Q.symm (P (some a)) = some (go s a) := by
    apply Q.symm_apply_eq.mpr
    rw [h.2 _ (first a ha)]
    simp [go]
  refine ⟨h.1,fun a b ha => ?_⟩
  unfold relative together
  rw [read a ha]
  constructor
  · intro eq
    obtain ⟨c,hc⟩ : ∃ c, Q.symm (P (some b)) = some c := by
      apply Option.ne_none_iff_exists'.mp
      intro n
      rw [n] at eq
      cases eq
    rw [hc] at eq
    have same := Option.some.inj eq
    have hb : block s c.1 := same ▸ first a ha
    have d := Q.symm_apply_eq.mp hc
    rw [h.2 _ hb] at d
    have e : b = go s c := Option.some.inj (P.injective d)
    rw [e]
    simpa [go] using same
  intro eq
  have hb : block s (go s b).1 := eq ▸ first a ha
  have k := first (go s b) hb
  have side : block s b.1 := by simpa [go] using k
  rw [read b side]
  exact congrArg some eq

theorem turn {s : Move} (h : Witness P Q s) : Witness P Q s.swap := by
  obtain ⟨a,b⟩ := s
  simp only [Witness,Prod.swap_prod_mk,block,go] at h ⊢
  exact ⟨Ne.symm h.1,fun x y hx => by
    rw [Equiv.swap_comm b a]
    exact h.2 x y hx.symm⟩

theorem unused (i : Block) (x y : Port) : ∃ r : Port, r.1 = i ∧ r ≠ x ∧ r ≠ y := by
  have n : ¬ depart i ⊆ {x,y} := by
    intro sub
    have t := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_depart,card_singleton] at t
    omega
  obtain ⟨r,h,q⟩ := not_subset.mp n
  simp only [mem_insert,mem_singleton,not_or] at q
  exact ⟨r,(mem_depart _ _).mp h,q⟩

private theorem tie {a b c d : Port} (h : Witness P Q (a,b)) (g : Witness P Q (c,d))
    (eq : a.1 = c.1) : a = c ∧ b = d := by
  have ab : a.1 ≠ b.1 := h.1
  have cd : c.1 ≠ d.1 := g.1
  obtain ⟨r,ra,x,y⟩ := unused a.1 a c
  have rc := ra.trans eq
  have rb : r ≠ b := fun e => ab (ra.symm.trans (congrArg Prod.fst e))
  have rd : r ≠ d := fun e => cd (rc.symm.trans (congrArg Prod.fst e))
  have side (q : Port) : a.1 = (Equiv.swap a b q).1 ↔ a.1 = (Equiv.swap c d q).1 := by
    have k := (h.2 r q (Or.inl ra)).symm.trans (g.2 r q (Or.inl rc))
    simpa [go,Equiv.swap_apply_def,x,y,rb,rd,ra] using k
  have w : a = c := by
    by_contra ne
    have no : a ≠ d := fun e => cd (eq.symm.trans (congrArg Prod.fst e))
    apply ab
    simpa [Equiv.swap_apply_def,ne,no] using (side a).mpr
      (by simp [Equiv.swap_apply_def,ne,no])
  subst c
  refine ⟨rfl,?_⟩
  by_contra no
  have ba : b ≠ a := fun e => ab (congrArg Prod.fst e.symm)
  exact ab (by simpa [Equiv.swap_apply_def,ba,no] using (side b).mp (by simp))
theorem unique_key {s t : Move} (h : Witness P Q s) (g : Witness P Q t)
    (i : Block) (u : block s i) (v : block t i) : key s = key t := by
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  rcases u with ra | rb <;> rcases v with rc | rd
  · obtain ⟨rfl,rfl⟩ := tie P Q h g (ra.symm.trans rc)
    rfl
  · obtain ⟨rfl,rfl⟩ := tie P Q h (turn P Q g) (ra.symm.trans rd)
    exact pair_comm _ _
  · obtain ⟨rfl,rfl⟩ := tie P Q (turn P Q h) g (rb.symm.trans rc)
    exact pair_comm _ _
  obtain ⟨rfl,rfl⟩ := tie P Q (turn P Q h) (turn P Q g) (rb.symm.trans rd)
  rfl

def rests (i : Block) := ∀ p : Port, p.1 = i → Q (some p) = P (some p)

theorem altered {s} (h : Witness P Q s) : ¬ rests P Q s.1.1 := by
  intro ok
  obtain ⟨p,hp,ne,nt⟩ := unused s.1.1 s.1 s.2
  have rel : relative P Q p s.1 := by
    unfold relative together
    rw [← ok p hp,← ok s.1 rfl,Q.symm_apply_apply,Q.symm_apply_apply]
    exact congrArg some hp
  have k := (h.2 p s.1 (Or.inl hp)).mp rel
  rw [show go s p = p by simp [go,Equiv.swap_apply_def,ne,nt],
    show go s s.1 = s.2 by simp [go]] at k
  exact h.1 (hp.symm.trans k)

def mix (i j : Block) := ∃ p q : Port, p.1 = i ∧ q.1 = j ∧ relative P Q p q

theorem closed {s} (h : Witness P Q s) {i j} (m : mix P Q i j) (a : block s i) :
    block s j := by
  obtain ⟨p,q,rfl,rfl,u⟩ := m
  have r := (h.2 p q a).mp u
  have either (v : Port) : block s (go s v).1 ↔ block s v.1 := by
    by_cases l : v = s.1
    · subst v
      simp [go,block]
    by_cases d : v = s.2
    · subst v
      simp [go,block]
    simp [go,Equiv.swap_apply_def,l,d]
  exact (either q).mp (r ▸ (either p).mpr a)

end WildExchange.Double
