import Mathlib
import Definitions.Def_Prove2MeFranklCyclicSpanFour

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.all false

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

namespace U551

def frc {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

/-- masks of the four generator shapes -/
def ty (k : Nat) : Nat :=
  bif Nat.beq k 0 then 11 else bif Nat.beq k 1 then 13 else bif Nat.beq k 2 then 7 else 15

def gmB (j : Nat) : Nat := Nat.shiftLeft (ty (Nat.mod j 4)) (Nat.div j 4)

def gmF (n j : Nat) : Nat :=
  frc (Nat.shiftLeft (ty (Nat.mod j 4)) (Nat.div j 4)) fun x =>
    Nat.lor (Nat.mod x (Nat.pow 2 n)) (Nat.shiftRight x n)

/-- evaluates a list of numbers completely, then goes on -/
noncomputable def fn {α : Type} (l : List Nat) : (List Nat → α) → α :=
  List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun a _ ih k => frc a fun a => ih fun l => k (a :: l)) l

/-- one point: its bit `2^x`, "available" vector, "not demanded" vector -/
structure Pt where
  b : Nat
  v : Nat
  n : Nat

noncomputable def cp3 {α : Type} (L : Nat) (l : List Pt) : (List Pt → α) → α :=
  List.rec (motive := fun _ => (List Pt → α) → α) (fun k => k [])
    (fun a _ ih k => frc (Nat.lor a.v (Nat.shiftLeft (Nat.lor a.v (Nat.shiftLeft a.v L)) L)) fun v =>
      frc (Nat.lor a.n (Nat.shiftLeft (Nat.lor a.n (Nat.shiftLeft a.n L)) L)) fun n =>
      ih fun l => k (⟨a.b, v, n⟩ :: l)) l

noncomputable def cp2 {α : Type} (L : Nat) (l : List Pt) : (List Pt → α) → α :=
  List.rec (motive := fun _ => (List Pt → α) → α) (fun k => k [])
    (fun a _ ih k => frc (Nat.lor a.v (Nat.shiftLeft a.v L)) fun v =>
      frc (Nat.lor a.n (Nat.shiftLeft a.n L)) fun n =>
      ih fun l => k (⟨a.b, v, n⟩ :: l)) l

/-- vectors for the boundary points -/
noncomputable def eB {α : Type} (bp : List Nat) : (Nat → Nat → List Pt → α) → α :=
  List.rec (motive := fun _ => (Nat → Nat → List Pt → α) → α) (fun k => k 16 1 [])
    (fun i _ ih k => ih fun L o l => cp3 L l fun l =>
      frc (Nat.mul 3 L) fun L' => frc (Nat.shiftLeft o L) fun o1 => frc (Nat.shiftLeft o1 L) fun o2 =>
      frc (Nat.pow 2 i) fun b => frc (Nat.lor o1 o2) fun v => frc (Nat.lor o o1) fun n =>
      frc (Nat.lor o v) fun o' => k L' o' (⟨b, v, n⟩ :: l)) bp

/-- vectors for the inside points on top -/
noncomputable def eW {α : Type} (L0 o0 : Nat) (l0 : List Pt) (wp : List (Nat × Nat)) :
    (Nat → Nat → List Pt → α) → α :=
  List.rec (motive := fun _ => (Nat → Nat → List Pt → α) → α) (fun k => k L0 o0 l0)
    (fun x _ ih k => ih fun L o l => cp2 L l fun l =>
      frc (Nat.mul 2 L) fun L' => frc (Nat.shiftLeft o L) fun v =>
      frc (Nat.pow 2 x.1) fun b =>
      frc (Nat.lor o v) fun o' => k L' o' (⟨b, v, o⟩ :: l)) wp

/-- all points of `g` available -/
noncomputable def av (g : Nat) (l : List Pt) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun p _ ih a => bif Nat.beq (Nat.land g p.b) 0 then ih a else frc (Nat.land a p.v) ih) l

noncomputable def avs {α : Type} (o : Nat) (l : List Pt) (gs : List Nat) :
    (List (Nat × Nat) → α) → α :=
  List.rec (motive := fun _ => (List (Nat × Nat) → α) → α) (fun k => k [])
    (fun g _ ih k => frc (av g l o) fun a => ih fun r => k ((g, a) :: r)) gs

/-- union of the available sets at the point with bit `b` -/
noncomputable def cv (b : Nat) (r : List (Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun x _ ih a => bif Nat.beq (Nat.land x.1 b) 0 then ih a else frc (Nat.lor a x.2) ih) r

noncomputable def fv (r : List (Nat × Nat)) (l : List Pt) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun p _ ih a => frc (Nat.land a (cv p.b r p.n)) ih) l

/-- number of inside patterns, and twice their weight, digit by digit: folds the vector once per inside point -/
noncomputable def rd {α : Type} (wp : List (Nat × Nat)) : Nat → Nat → Nat → (Nat → Nat → α) → α :=
  List.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Nat → α) → α) (fun _ c a k => k c a)
    (fun x _ ih L c a k => frc (Nat.div L 2) fun L => frc (Nat.pow 2 L) fun M =>
      frc (Nat.div c M) fun c1 =>
      frc (Nat.add (Nat.add (Nat.mod a M) (Nat.div a M)) (Nat.mul (Nat.mul 2 x.2) c1)) fun a =>
      frc (Nat.add (Nat.mod c M) c1) fun c => ih L c a k) wp

noncomputable def orl (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor a ih) l

noncomputable def suw (l : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a.2 ih) l

/-- strictly increasing, all above `k` -/
noncomputable def asc (l : List (Nat × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun a _ ih k => bif Nat.ble k a.1 then ih (Nat.succ a.1) else false) l

noncomputable def subs (K : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun g _ ih => bif Nat.beq (Nat.land g K) g then ih else false) l

noncomputable def certOK (K : Nat) (gm : Nat → Nat) (wp : List (Nat × Nat)) (bp js : List Nat) : Bool :=
  frc (suw wp) fun tw =>
  bif Nat.beq tw 0 then false else
  bif Nat.ble 32768 (Nat.mul tw (Nat.pow 2 wp.length)) then false else
  bif asc wp 0 then
    fn (js.map gm) fun gs =>
    frc (orl (wp.map fun x => Nat.pow 2 x.1)) fun Wm => frc (orl (bp.map fun i => Nat.pow 2 i)) fun Bm =>
    frc (Nat.lor Wm Bm) fun R =>
    bif Nat.beq (Nat.land R K) R then
      bif Nat.beq (Nat.land Wm Bm) 0 then
      bif subs R gs then
        eB bp fun L0 o0 l0 => eW L0 o0 l0 wp fun L o l =>
        avs o l gs fun r => rd wp L (fv r l o) 0 fun c a =>
        frc (Nat.mul tw c) fun c => frc (Nat.sub a c) fun d =>
        bif Nat.ble c a then Nat.beq (Nat.land d (Nat.mul 32768 o0)) 0 else false
      else false else false
    else false
  else false

/-- hexadecimal digits -/
noncomputable def digs {α : Type} (f : Nat) : Nat → (List Nat → α) → α :=
  Nat.rec (motive := fun _ => Nat → (List Nat → α) → α) (fun _ k => k [])
    (fun _ ih x k => bif Nat.beq x 0 then k [] else
      frc (Nat.mod x 16) fun d => frc (Nat.div x 16) fun y => ih y fun l => k (d :: l)) f

/-- a certificate: 52 bits of generators, then the numbers of points, the points, the weights, the boundary -/
noncomputable def prs {α : Type} (x : Nat) (d : α) (k : List (Nat × Nat) → List Nat → Nat → α) : α :=
  frc (Nat.mod x (Nat.pow 2 52)) fun js => digs 32 (Nat.div x (Nat.pow 2 52)) fun l => match l with
  | nW :: nB :: l => k ((l.take nW).zip ((l.drop nW).take nW)) ((l.drop (Nat.add nW nW)).take nB) js
  | _ => d

theorem frc_eq {α : Type} (n : Nat) (k : Nat → α) : frc n k = k n := by cases n <;> rfl

theorem bq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem la (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem lo (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem sl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem sr (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

theorem fn_eq {α : Type} (l : List Nat) (k : List Nat → α) : fn l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change frc a (fun a => fn l fun l => k (a :: l)) = _
    rw [frc_eq, ih]

theorem land_pow (m i : Nat) : m &&& 2 ^ i = 0 ↔ m.testBit i = false := by
  constructor
  · intro h
    have := congrArg (fun x => x.testBit i) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : i = j
    · subst hj; simp [h]
    · simp [hj]

theorem land_sub (a b : Nat) : a &&& b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i hi
    have := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : a.testBit j = true
    · simp [hj, h j hj]
    · simp [hj]

/-! ### vectors -/

def c2 (L v : Nat) : Nat := v ||| (v <<< L)
def c3 (L v : Nat) : Nat := v ||| ((v ||| (v <<< L)) <<< L)

def Bd (L v : Nat) : Prop := ∀ t, v.testBit t = true → t < L

theorem Bd.no {L v t : Nat} (h : Bd L v) (ht : L ≤ t) : v.testBit t = false := by
  by_contra h1
  rw [Bool.not_eq_false] at h1
  exact absurd (h t h1) (by omega)

theorem tb_c2 (L v t : Nat) (c : Bool) (h : Bd L v) (ht : t < L) :
    (c2 L v).testBit (t + (if c then L else 0)) = v.testBit t := by
  unfold c2
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases c
  · have : ¬ (L ≤ t) := by omega
    simp [this]
  · simp [h.no (Nat.le_add_left L t)]

theorem tb_c3 (L v t : Nat) (c : Nat) (hc : c < 3) (h : Bd L v) (ht : t < L) :
    (c3 L v).testBit (t + c * L) = v.testBit t := by
  unfold c3
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft]
  interval_cases c
  · have : ¬ (L ≤ t) := by omega
    simp [this]
  · have h1 : ¬ (L ≤ t + 1 * L - L) := by omega
    have h2 : t + 1 * L - L = t := by omega
    rw [h.no (t := t + 1 * L) (by omega), h2]
    have : ¬ (L ≤ t) := by omega
    simp [this]
  · have h2 : t + 2 * L - L = t + L := by omega
    have h3 : t + L - L = t := by omega
    rw [h.no (t := t + 2 * L) (by omega), h2, h3, h.no (t := t + L) (by omega)]
    simp
    intro _; omega

theorem Bd.c2 {L v : Nat} (h : Bd L v) : Bd (2 * L) (c2 L v) := by
  intro t ht
  unfold U551.c2 at ht
  rw [Nat.testBit_or, Nat.testBit_shiftLeft] at ht
  by_contra h1
  rw [h.no (by omega), h.no (by omega)] at ht
  simp at ht

theorem Bd.c3 {L v : Nat} (h : Bd L v) : Bd (3 * L) (c3 L v) := by
  intro t ht
  unfold U551.c3 at ht
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft] at ht
  by_contra h1
  rw [h.no (by omega), h.no (by omega), h.no (by omega)] at ht
  simp at ht

theorem cp3_eq {α : Type} (L : Nat) (l : List Pt) (k : List Pt → α) :
    cp3 L l k = k (l.map fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change frc _ (fun v => frc _ fun n => cp3 L l fun l => k (⟨a.b, v, n⟩ :: l)) = _
    rw [frc_eq, frc_eq, ih]; rfl

theorem cp2_eq {α : Type} (L : Nat) (l : List Pt) (k : List Pt → α) :
    cp2 L l k = k (l.map fun a => ⟨a.b, c2 L a.v, c2 L a.n⟩) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change frc _ (fun v => frc _ fun n => cp2 L l fun l => k (⟨a.b, v, n⟩ :: l)) = _
    rw [frc_eq, frc_eq, ih]; rfl

/-- the vectors take the prescribed values at digit position `t` -/
def Ev (t : Nat) (a n : Nat → Prop) (pts : List Nat) (l : List Pt) : Prop :=
  List.Forall₂ (fun i p => p.b = 2 ^ i ∧ (p.v.testBit t = true ↔ a i) ∧ (p.n.testBit t = true ↔ n i)) pts l

def BdL (L : Nat) (l : List Pt) : Prop := ∀ p ∈ l, Bd L p.v ∧ Bd L p.n

theorem Ev.map {t t' : Nat} {a n : Nat → Prop} {pts : List Nat} {l : List Pt} (f : Nat → Nat)
    (h : Ev t a n pts l) (hf : ∀ p ∈ l, (f p.v).testBit t' = p.v.testBit t ∧
      (f p.n).testBit t' = p.n.testBit t) : Ev t' a n pts (l.map fun p => ⟨p.b, f p.v, f p.n⟩) := by
  unfold Ev at *
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h1 h2 ih =>
    rw [List.map_cons]
    refine List.Forall₂.cons ?_ (ih fun p hp => hf p (List.mem_cons_of_mem _ hp))
    have := hf _ List.mem_cons_self
    simp only [this]; exact h1

theorem o2 (o L : Nat) : c2 L o = o ||| (o <<< L) := rfl

theorem eB_eq (bp : List Nat) : ∃ m o l, (∀ (α : Type) (k : Nat → Nat → List Pt → α),
    eB bp k = k (16 * m) o l) ∧ BdL (16 * m) l ∧
    (∀ t, o.testBit t = true ↔ t < 16 * m ∧ 16 ∣ t) ∧
    ∀ a n : Nat → Prop, (∀ i ∈ bp, a i ∨ n i) → ∃ t, o.testBit t = true ∧ Ev t a n bp l := by
  classical
  induction bp with
  | nil =>
    refine ⟨1, 1, [], fun _ _ => rfl, by simp [BdL], ?_, ?_⟩
    · intro t
      have : (1 : Nat) = 2 ^ 0 := rfl
      rw [this, Nat.testBit_two_pow]
      simp only [decide_eq_true_eq]
      omega
    · intro a n _
      exact ⟨0, by decide, List.Forall₂.nil⟩
  | cons i bp ih =>
    obtain ⟨m, o, l, h1, h2, h3, h4⟩ := ih
    have ho : Bd (16 * m) o := fun t ht => ((h3 t).1 ht).1
    set L := 16 * m with hL
    have e1 : ∀ t, ((o <<< L) ||| ((o <<< L) <<< L)).testBit t = true ↔
        t < 3 * L ∧ 16 ∣ t ∧ L ≤ t := by
      intro t
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, h3]
      omega
    have e2 : ∀ t, (o ||| (o <<< L)).testBit t = true ↔ t < 2 * L ∧ 16 ∣ t := by
      intro t
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, h3]
      omega
    refine ⟨3 * m, o ||| ((o <<< L) ||| ((o <<< L) <<< L)),
      ⟨2 ^ i, (o <<< L) ||| ((o <<< L) <<< L), o ||| (o <<< L)⟩ ::
        l.map fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩, ?_, ?_, ?_, ?_⟩
    · intro α k
      change eB bp (fun L o l => cp3 L l fun l => frc (Nat.mul 3 L) fun L' => _) = _
      rw [h1, cp3_eq]
      simp only [frc_eq]
      have : Nat.mul 3 L = 16 * (3 * m) := by change 3 * L = _; omega
      rw [this]; rfl
    · intro p hp
      have hL' : 16 * (3 * m) = 3 * L := by omega
      rw [hL']
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨fun t ht => ((e1 t).1 ht).1, fun t ht => by have := (e2 t).1 ht; omega⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact ⟨(h2 q hq).1.c3, (h2 q hq).2.c3⟩
    · intro t
      rw [Nat.testBit_or, Bool.or_eq_true, e1, h3]
      omega
    · intro a n han
      obtain ⟨t, ht, hE⟩ := h4 a n fun j hj => han j (List.mem_cons_of_mem _ hj)
      have htL := (h3 t).1 ht
      have key : ∀ c < 3, Ev (t + c * L) a n bp (l.map fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩) :=
        fun c hc => hE.map (c3 L) fun p hp =>
          ⟨tb_c3 L _ t c hc (h2 p hp).1 htL.1, tb_c3 L _ t c hc (h2 p hp).2 htL.1⟩
      have hd : 16 ∣ L := ⟨m, hL⟩
      have fin : ∀ c < 3, (a i ↔ 1 ≤ c) → (n i ↔ c ≤ 1) → ∃ t,
          (o ||| ((o <<< L) ||| ((o <<< L) <<< L))).testBit t = true ∧ Ev t a n (i :: bp)
          (⟨2 ^ i, (o <<< L) ||| ((o <<< L) <<< L), o ||| (o <<< L)⟩ ::
            l.map fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩) := by
        intro c hc ha hn
        refine ⟨t + c * L, ?_, List.Forall₂.cons ⟨rfl, ?_, ?_⟩ (key c hc)⟩
        · rw [Nat.testBit_or, Bool.or_eq_true, e1, h3]
          interval_cases c <;> omega
        · rw [e1, ha]
          interval_cases c <;> omega
        · rw [e2, hn]
          interval_cases c <;> omega
      by_cases ha : a i
      · by_cases hn : n i
        · exact fin 1 (by norm_num) (by simp [ha]) (by simp [hn])
        · exact fin 2 (by norm_num) (by simp [ha]) (by simp [hn])
      · have hn : n i := (han i List.mem_cons_self).resolve_left ha
        exact fin 0 (by norm_num) (by simp [ha]) (by simp [hn])

open Classical in
/-- offset and doubled weight of an inside pattern -/
noncomputable def selo (L0 : Nat) (R : Nat → Prop) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | x :: l => if R x.1 then ((selo L0 R l).1 + L0 * 2 ^ l.length, (selo L0 R l).2 + 2 * x.2)
      else selo L0 R l

theorem selo_lt (L0 : Nat) (R : Nat → Prop) (wp : List (Nat × Nat)) :
    (selo L0 R wp).1 + L0 ≤ L0 * 2 ^ wp.length := by
  induction wp with
  | nil => simp [selo]
  | cons x l ih =>
    rw [List.length_cons, pow_succ]
    by_cases h : R x.1
    · simp only [selo, h, if_true]; linarith
    · simp only [selo, h, if_false]; nlinarith [Nat.zero_le (L0 * 2 ^ l.length)]

theorem eW_eq (L0 o0 : Nat) (l0 : List Pt) (wp : List (Nat × Nat)) (hd : 16 ∣ L0) (hb : BdL L0 l0)
    (ho : ∀ t, o0.testBit t = true → t < L0 ∧ 16 ∣ t) : ∃ o l,
    (∀ (α : Type) (k : Nat → Nat → List Pt → α), eW L0 o0 l0 wp k = k (L0 * 2 ^ wp.length) o l) ∧
    BdL (L0 * 2 ^ wp.length) l ∧ (∀ t, o.testBit t = true → t < L0 * 2 ^ wp.length ∧ 16 ∣ t) ∧
    ∀ a n : Nat → Prop, ∀ bp t, o0.testBit t = true → Ev t a n bp l0 →
      (∀ i ∈ wp.map Prod.fst, (n i ↔ ¬ a i)) →
      o.testBit (t + (selo L0 a wp).1) = true ∧ Ev (t + (selo L0 a wp).1) a n (wp.map Prod.fst ++ bp) l := by
  classical
  induction wp with
  | nil =>
    refine ⟨o0, l0, fun _ _ => by simp [eW], by simpa using hb, by simpa using ho, ?_⟩
    intro a n bp t ht hE _
    simpa [selo] using ⟨ht, hE⟩
  | cons x wp ih =>
    obtain ⟨o, l, h1, h2, h3, h4⟩ := ih
    set L := L0 * 2 ^ wp.length with hL
    have hLd : 16 ∣ L := Dvd.dvd.mul_right hd _
    have hL2 : L0 * 2 ^ (x :: wp).length = 2 * L := by rw [List.length_cons, pow_succ]; ring
    have hoB : Bd L o := fun t ht => (h3 t ht).1
    have hs : ∀ t, (o <<< L).testBit t = true ↔ L ≤ t ∧ o.testBit (t - L) = true := by
      intro t; simp [Nat.testBit_shiftLeft]
    refine ⟨c2 L o, ⟨2 ^ x.1, o <<< L, o⟩ :: l.map fun a => ⟨a.b, c2 L a.v, c2 L a.n⟩, ?_, ?_, ?_, ?_⟩
    · intro α k
      change eW L0 o0 l0 wp (fun L o l => cp2 L l fun l => frc (Nat.mul 2 L) fun L' => _) = _
      rw [h1, cp2_eq]
      simp only [frc_eq]
      have : Nat.mul 2 L = L0 * 2 ^ (x :: wp).length := hL2.symm
      rw [this]; rfl
    · rw [hL2]
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · have := (hs t).1 ht
          have := hoB _ this.2
          omega
        · have := hoB _ ht; omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact ⟨(h2 q hq).1.c2, (h2 q hq).2.c2⟩
    · rw [hL2]
      intro t ht
      refine ⟨hoB.c2 t ht, ?_⟩
      unfold c2 at ht
      rw [Nat.testBit_or, Bool.or_eq_true, hs] at ht
      rcases ht with ht | ht
      · exact (h3 t ht).2
      · have := (h3 _ ht.2).2; omega
    · intro a n bp t ht hE hW
      obtain ⟨h5, h6⟩ := h4 a n bp t ht hE fun i hi => hW i (by
        rw [List.map_cons]; exact List.mem_cons_of_mem _ hi)
      set t1 := t + (selo L0 a wp).1 with ht1
      have ht1L := hoB _ h5
      have hx := hW x.1 (by simp)
      have hsel : t + (selo L0 a (x :: wp)).1 = t1 + (if decide (a x.1) then L else 0) := by
        by_cases h : a x.1
        · simp only [selo, h, if_true, decide_true, ← hL]; omega
        · simp only [selo, h, if_false, decide_false]; simp [ht1]
      rw [hsel]
      refine ⟨by rw [tb_c2 L o t1 _ hoB ht1L]; exact h5, ?_⟩
      rw [List.map_cons, List.cons_append]
      refine List.Forall₂.cons ⟨rfl, ?_, ?_⟩ (h6.map (c2 L) fun p hp =>
        ⟨tb_c2 L _ t1 _ (h2 p hp).1 ht1L, tb_c2 L _ t1 _ (h2 p hp).2 ht1L⟩)
      · simp only
        rw [hs]
        by_cases h : a x.1
        · simp [h, h5]
        · simp only [h, decide_false, iff_false]
          simp; intro; omega
      · simp only
        rw [hx]
        by_cases h : a x.1
        · simp only [h, decide_true, if_true, not_true_eq_false, iff_false]
          rw [hoB.no (Nat.le_add_left L t1)]; simp
        · simp [h, h5]

theorem av_tb {t : Nat} {a n : Nat → Prop} {pts : List Nat} {l : List Pt} (h : Ev t a n pts l)
    (g acc : Nat) : (av g l acc).testBit t = true ↔
      acc.testBit t = true ∧ ∀ i ∈ pts, g.testBit i = true → a i := by
  unfold Ev at h
  induction h generalizing acc with
  | nil => simp [av]
  | @cons i p pts l h1 h2 ih =>
    have e : av g (p :: l) acc = bif Nat.beq (Nat.land g p.b) 0 then av g l acc else
      frc (Nat.land acc p.v) (av g l) := rfl
    rw [e, frc_eq, bq, la, la, h1.1]
    by_cases hg : g &&& 2 ^ i = 0
    · have hg' := (land_pow _ _).1 hg
      simp only [hg, decide_true, cond_true, ih, List.forall_mem_cons, hg']
      simp
    · have hg' : g.testBit i = true := by
        by_contra h3; exact hg ((land_pow _ _).2 (by simpa using h3))
      simp only [hg, decide_false, cond_false, ih, List.forall_mem_cons, hg', Nat.testBit_and,
        Bool.and_eq_true, h1.2.1]
      simp [and_assoc]

theorem avs_eq {α : Type} (o : Nat) (l : List Pt) (gs : List Nat) (k : List (Nat × Nat) → α) :
    avs o l gs k = k (gs.map fun g => (g, av g l o)) := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    change frc (av g l o) (fun a => avs o l gs fun r => k ((g, a) :: r)) = _
    rw [frc_eq, ih]; rfl

theorem cv_tb (t i : Nat) (r : List (Nat × Nat)) (acc : Nat) :
    (cv (2 ^ i) r acc).testBit t = true ↔
      acc.testBit t = true ∨ ∃ x ∈ r, x.1.testBit i = true ∧ x.2.testBit t = true := by
  induction r generalizing acc with
  | nil => simp [cv]
  | cons x r ih =>
    have e : cv (2 ^ i) (x :: r) acc = bif Nat.beq (Nat.land x.1 (2 ^ i)) 0 then cv (2 ^ i) r acc else
      frc (Nat.lor acc x.2) (cv (2 ^ i) r) := rfl
    rw [e, frc_eq, bq, la, lo]
    by_cases hg : x.1 &&& 2 ^ i = 0
    · have hg' := (land_pow _ _).1 hg
      simp only [hg, decide_true, cond_true, ih, List.exists_mem_cons_iff, hg']
      simp
    · have hg' : x.1.testBit i = true := by
        by_contra h3; exact hg ((land_pow _ _).2 (by simpa using h3))
      simp only [hg, decide_false, cond_false, ih, List.exists_mem_cons_iff, hg', Nat.testBit_or,
        Bool.or_eq_true]
      simp [or_assoc]

theorem fv_tb {t : Nat} {a n : Nat → Prop} {pts : List Nat} {l : List Pt} (h : Ev t a n pts l)
    (r : List (Nat × Nat)) (acc : Nat) : (fv r l acc).testBit t = true ↔
      acc.testBit t = true ∧ ∀ i ∈ pts, n i ∨ ∃ x ∈ r, x.1.testBit i = true ∧ x.2.testBit t = true := by
  unfold Ev at h
  induction h generalizing acc with
  | nil => simp [fv]
  | @cons i p pts l h1 h2 ih =>
    have e : fv r (p :: l) acc = frc (Nat.land acc (cv p.b r p.n)) (fv r l) := rfl
    rw [e, frc_eq, la, ih, Nat.testBit_and, Bool.and_eq_true, h1.1, cv_tb, h1.2.2,
      List.forall_mem_cons, and_assoc]

theorem fv_sub (r : List (Nat × Nat)) (l : List Pt) (acc t : Nat) (h : (fv r l acc).testBit t = true) :
    acc.testBit t = true := by
  induction l generalizing acc with
  | nil => exact h
  | cons p l ih =>
    have e : fv r (p :: l) acc = frc (Nat.land acc (cv p.b r p.n)) (fv r l) := rfl
    rw [e, frc_eq] at h
    have := ih _ h
    rw [la, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1

/-! ### digits -/

theorem dig_inj (m : Nat) (x y : Nat → Nat) (hx : ∀ q < m, x q < 65536) (hy : ∀ q < m, y q < 65536)
    (h : ∑ q ∈ Finset.range m, x q * 65536 ^ q = ∑ q ∈ Finset.range m, y q * 65536 ^ q) :
    ∀ q < m, x q = y q := by
  induction m generalizing x y with
  | zero => intro q hq; omega
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e : ∀ z : Nat → Nat, ∑ q ∈ Finset.range m, z (q + 1) * 65536 ^ (q + 1) =
        65536 * ∑ q ∈ Finset.range m, z (q + 1) * 65536 ^ q := by
      intro z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [e, e] at h
    simp only [pow_zero, mul_one] at h
    have h0x := hx 0 (by omega)
    have h0y := hy 0 (by omega)
    have h1 := ih (fun q => x (q + 1)) (fun q => y (q + 1)) (fun q hq => hx _ (by omega))
      (fun q hq => hy _ (by omega)) (by omega)
    intro q hq
    cases q with
    | zero => omega
    | succ q => exact h1 q (by omega)

theorem dig_sum (m d : Nat) : d = ∑ q ∈ Finset.range m, (d / 65536 ^ q % 65536) * 65536 ^ q +
    65536 ^ m * (d / 65536 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : d / 65536 ^ (m + 1) = d / 65536 ^ m / 65536 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 := Nat.div_add_mod (d / 65536 ^ m) 65536
    rw [h1, pow_succ]
    calc d = _ := ih
      _ = ∑ q ∈ Finset.range m, (d / 65536 ^ q % 65536) * 65536 ^ q +
          65536 ^ m * (65536 * (d / 65536 ^ m / 65536) + d / 65536 ^ m % 65536) := by rw [h2]
      _ = _ := by ring

open Classical in
theorem bit_sum (m F : Nat) (h : ∀ t, F.testBit t = true → t < 16 * m ∧ 16 ∣ t) :
    F = ∑ q ∈ Finset.range m, (if F.testBit (16 * q) = true then 1 else 0) * 65536 ^ q := by
  induction m generalizing F with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro t
    have : F.testBit t = false := by
      by_contra h1
      rw [Bool.not_eq_false] at h1
      have := (h t h1).1; omega
    simp [this]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have e10 : (65536 : Nat) = 2 ^ 16 := by norm_num
    have h1 := ih (F / 65536) fun t ht => by
      rw [e10, Nat.testBit_div_two_pow] at ht
      have := h _ ht; omega
    have h2 : F % 65536 = if F.testBit (16 * 0) = true then 1 else 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [e10, Nat.testBit_mod_two_pow]
      by_cases ht : t = 0
      · subst ht
        by_cases h3 : F.testBit 0 = true <;> simp [h3]
      · have h3 : ¬ (t < 16 ∧ F.testBit t = true) := fun h4 => by
          have := h t h4.2; omega
        have h4 : (if F.testBit (16 * 0) = true then 1 else 0 : Nat).testBit t = false := by
          split_ifs
          · have : (1 : Nat) = 2 ^ 0 := rfl
            rw [this, Nat.testBit_two_pow]; simp; omega
          · simp
        rw [h4]
        by_contra h5
        apply h3
        simpa using h5
    conv_lhs => rw [← Nat.div_add_mod F 65536, h1, h2]
    rw [Finset.mul_sum]
    simp only [pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have : (F / 65536).testBit (16 * q) = F.testBit (16 * (q + 1)) := by
      rw [e10, Nat.testBit_div_two_pow]; congr 1
    rw [this]; ring

/-- all inside patterns: offset, doubled weight -/
def offs (L0 : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | x :: l => offs L0 l ++ (offs L0 l).map fun y => (y.1 + L0 * 2 ^ l.length, y.2 + 2 * x.2)

theorem selo_congr (L0 : Nat) (R R' : Nat → Prop) (l : List (Nat × Nat))
    (h : ∀ i ∈ l.map Prod.fst, (R i ↔ R' i)) : selo L0 R l = selo L0 R' l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have h1 := h z.1 (by simp)
    have h2 := ih fun j hj => h j (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hj)
    by_cases h3 : R z.1
    · simp only [selo, h3, h1.1 h3, h2, if_true]
    · have h4 : ¬ R' z.1 := fun h => h3 (h1.2 h)
      simp only [selo, h3, h4, h2, if_false]

theorem mem_offs (L0 : Nat) (wp : List (Nat × Nat)) (hn : (wp.map Prod.fst).Nodup) (x : Nat × Nat) :
    x ∈ offs L0 wp ↔ ∃ R, x = selo L0 R wp := by
  classical
  induction wp generalizing x with
  | nil => simp [offs, selo]
  | cons y l ih =>
    have hc := selo_congr L0 (l := l)
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [offs, List.mem_append, List.mem_map]
    constructor
    · rintro (h | ⟨z, hz, rfl⟩)
      · obtain ⟨R, rfl⟩ := (ih hn.2 x).1 h
        refine ⟨fun j => R j ∧ j ≠ y.1, ?_⟩
        simp only [selo, ne_eq, not_true_eq_false, and_false, if_false]
        exact hc _ _ fun j hj => by
          have : j ≠ y.1 := fun h => hn.1 (h ▸ hj)
          simp [this]
      · obtain ⟨R, rfl⟩ := (ih hn.2 z).1 hz
        refine ⟨fun j => R j ∨ j = y.1, ?_⟩
        have : selo L0 (fun j => R j ∨ j = y.1) l = selo L0 R l := hc _ _ fun j hj => by
          have : j ≠ y.1 := fun h => hn.1 (h ▸ hj)
          simp [this]
        simp only [selo, or_true, if_true, this]
    · rintro ⟨R, rfl⟩
      by_cases h : R y.1
      · right
        exact ⟨selo L0 R l, (ih hn.2 _).2 ⟨R, rfl⟩, by simp only [selo, h, if_true]⟩
      · left
        exact (ih hn.2 _).2 ⟨R, by simp only [selo, h, if_false]⟩

theorem offs_lt (L0 : Nat) (wp : List (Nat × Nat)) :
    ∀ x ∈ offs L0 wp, x.1 + L0 ≤ L0 * 2 ^ wp.length := by
  induction wp with
  | nil => simp [offs]
  | cons y l ih =>
    intro x hx
    rw [List.length_cons, pow_succ]
    simp only [offs, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · have := ih x hx
      nlinarith [Nat.zero_le (L0 * 2 ^ l.length)]
    · have := ih z hz
      simp only
      linarith

theorem nodup_offs (L0 : Nat) (h0 : 0 < L0) (wp : List (Nat × Nat)) : (offs L0 wp).Nodup := by
  induction wp with
  | nil => simp [offs]
  | cons y l ih =>
    simp only [offs]
    refine List.Nodup.append ih (List.Nodup.map_on ?_ ih) ?_
    · intro x _ z _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      exact Prod.ext (by omega) (by omega)
    · intro x hx hx'
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx'
      have := offs_lt L0 l _ hx
      simp only at this
      omega

theorem selo_inj (L0 : Nat) (h0 : 0 < L0) (wp : List (Nat × Nat)) (hn : (wp.map Prod.fst).Nodup)
    (R R' : Nat → Prop) (h : selo L0 R wp = selo L0 R' wp) : ∀ i ∈ wp.map Prod.fst, (R i ↔ R' i) := by
  induction wp with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have l1 := selo_lt L0 R l
    have l2 := selo_lt L0 R' l
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    intro i hi
    rw [List.map_cons, List.mem_cons] at hi
    by_cases a : R y.1 <;> by_cases b : R' y.1
    · simp only [selo, a, b, if_true] at h1 h2
      rcases hi with rfl | hi
      · simp [a, b]
      · exact ih hn.2 (Prod.ext (by omega) (by omega)) i hi
    · simp only [selo, a, b, if_true, if_false] at h1; omega
    · simp only [selo, a, b, if_true, if_false] at h1; omega
    · simp only [selo, a, b, if_false] at h1 h2
      rcases hi with rfl | hi
      · simp [a, b]
      · exact ih hn.2 (Prod.ext h1 h2) i hi

theorem suw_cons (x : Nat × Nat) (l : List (Nat × Nat)) : suw (x :: l) = x.2 + suw l := rfl

theorem offs_len (L0 : Nat) (wp : List (Nat × Nat)) : (offs L0 wp).length = 2 ^ wp.length := by
  induction wp with
  | nil => rfl
  | cons y l ih => simp only [offs, List.length_append, List.length_map, ih, List.length_cons]; ring

theorem map_snd_shift (l : List (Nat × Nat)) (u v : Nat) :
    ((l.map fun y => (y.1 + u, y.2 + v)).map Prod.snd).sum = (l.map Prod.snd).sum + v * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem offs_sum (L0 : Nat) (wp : List (Nat × Nat)) :
    ((offs L0 wp).map Prod.snd).sum = suw wp * 2 ^ wp.length := by
  induction wp with
  | nil => rfl
  | cons y l ih =>
    simp only [offs, List.map_append, List.sum_append]
    rw [map_snd_shift, ih, offs_len, suw_cons, List.length_cons]; ring

/-- the patterns present at digit `q` -/
def prs' (L0 : Nat) (wp : List (Nat × Nat)) (F q : Nat) : List (Nat × Nat) :=
  (offs L0 wp).filter fun x => F.testBit (16 * q + x.1)

theorem half (M : Nat) (d : Nat → Nat) (hd : ∀ q, d q < 65536) :
    (∑ q ∈ Finset.range (M + M), d q * 65536 ^ q) % 2 ^ (16 * M) = ∑ q ∈ Finset.range M, d q * 65536 ^ q ∧
    (∑ q ∈ Finset.range (M + M), d q * 65536 ^ q) / 2 ^ (16 * M) = ∑ q ∈ Finset.range M, d (q + M) * 65536 ^ q := by
  have h1 : (2 : Nat) ^ (16 * M) = 65536 ^ M := by rw [pow_mul]; norm_num
  have h2 : ∑ q ∈ Finset.range (M + M), d q * 65536 ^ q = ∑ q ∈ Finset.range M, d q * 65536 ^ q +
      65536 ^ M * ∑ q ∈ Finset.range M, d (q + M) * 65536 ^ q := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.add_comm M q, pow_add]; ring
  have h3 : ∀ M, ∑ q ∈ Finset.range M, d q * 65536 ^ q < 65536 ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h9 : d M * 65536 ^ M ≤ 65535 * 65536 ^ M := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (hd M))
      linarith
  rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h3 M), Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (h3 M), zero_add]
  exact ⟨rfl, rfl⟩

theorem rd_eq (m : Nat) (wp : List (Nat × Nat)) (cd ad : Nat → Nat) (C A : Nat) (hc : ∀ q, cd q ≤ C)
    (ha : ∀ q, ad q ≤ A) (h1 : C * 2 ^ wp.length < 65536) (h2 : (A + 2 * suw wp * C) * 2 ^ wp.length < 65536)
    (α : Type) (k : Nat → Nat → α) :
    rd wp (16 * m * 2 ^ wp.length) (∑ q ∈ Finset.range (m * 2 ^ wp.length), cd q * 65536 ^ q)
      (∑ q ∈ Finset.range (m * 2 ^ wp.length), ad q * 65536 ^ q) k =
    k (∑ q ∈ Finset.range m, ((offs m wp).map fun y => cd (q + y.1)).sum * 65536 ^ q)
      (∑ q ∈ Finset.range m, ((offs m wp).map fun y => ad (q + y.1) + y.2 * cd (q + y.1)).sum * 65536 ^ q) := by
  induction wp generalizing cd ad C A with
  | nil => simp [offs, rd]
  | cons x wp ih =>
    set M := m * 2 ^ wp.length with hM
    have e1 : m * 2 ^ (x :: wp).length = M + M := by rw [List.length_cons, pow_succ, hM]; ring
    have e2 : 16 * m * 2 ^ (x :: wp).length = 16 * M * 2 := by rw [List.length_cons, pow_succ, hM]; ring
    have hp : 0 < 2 ^ wp.length := by positivity
    rw [List.length_cons, pow_succ] at h1 h2
    rw [suw_cons] at h2
    have hcd : ∀ q, cd q < 65536 := fun q => by have := hc q; nlinarith
    have had : ∀ q, ad q < 65536 := fun q => by
      have := ha q
      have h5 : A ≤ (A + 2 * (x.2 + suw wp) * C) := Nat.le_add_right _ _
      nlinarith
    rw [e1, e2]
    obtain ⟨c0, c1⟩ := half M cd hcd
    obtain ⟨a0, a1⟩ := half M ad had
    set c := ∑ q ∈ Finset.range (M + M), cd q * 65536 ^ q
    set a := ∑ q ∈ Finset.range (M + M), ad q * 65536 ^ q
    have e : rd (x :: wp) (16 * M * 2) c a k = frc (Nat.div (16 * M * 2) 2) fun L => frc (Nat.pow 2 L) fun M =>
      frc (Nat.div c M) fun c1 =>
      frc (Nat.add (Nat.add (Nat.mod a M) (Nat.div a M)) (Nat.mul (Nat.mul 2 x.2) c1)) fun a =>
      frc (Nat.add (Nat.mod c M) c1) fun c => rd wp L c a k := rfl
    have e3 : Nat.div (16 * M * 2) 2 = 16 * M := Nat.mul_div_cancel _ (by norm_num)
    rw [e]
    simp only [frc_eq, e3]
    change rd wp (16 * M) (c % 2 ^ (16 * M) + c / 2 ^ (16 * M))
      (a % 2 ^ (16 * M) + a / 2 ^ (16 * M) + 2 * x.2 * (c / 2 ^ (16 * M))) k = _
    rw [c0, c1, a0, a1]
    have e4 : ∑ q ∈ Finset.range M, cd q * 65536 ^ q + ∑ q ∈ Finset.range M, cd (q + M) * 65536 ^ q =
        ∑ q ∈ Finset.range M, (cd q + cd (q + M)) * 65536 ^ q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    have e5 : ∑ q ∈ Finset.range M, ad q * 65536 ^ q + ∑ q ∈ Finset.range M, ad (q + M) * 65536 ^ q +
        2 * x.2 * ∑ q ∈ Finset.range M, cd (q + M) * 65536 ^ q =
        ∑ q ∈ Finset.range M, (ad q + ad (q + M) + 2 * x.2 * cd (q + M)) * 65536 ^ q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have e6 : 16 * M = 16 * m * 2 ^ wp.length := by rw [hM]; ring
    rw [e4, e5, e6]
    refine (ih (fun q => cd q + cd (q + M)) (fun q => ad q + ad (q + M) + 2 * x.2 * cd (q + M)) (2 * C)
      (2 * A + 2 * x.2 * C) ?_ ?_ ?_ ?_).trans ?_
    · intro q; have := hc q; have := hc (q + M); show cd q + cd (q + M) ≤ _; omega
    · intro q
      have h3 := ha q; have h4 := ha (q + M)
      have h5 : 2 * x.2 * cd (q + M) ≤ 2 * x.2 * C := Nat.mul_le_mul_left _ (hc _)
      show ad q + ad (q + M) + 2 * x.2 * cd (q + M) ≤ _
      omega
    · calc _ = C * (2 ^ wp.length * 2) := by ring
        _ < _ := h1
    · refine lt_of_le_of_lt ?_ h2
      have h6 : 2 * A + 2 * x.2 * C + 2 * suw wp * (2 * C) ≤ (A + 2 * (x.2 + suw wp) * C) * 2 := by
        have : 0 ≤ 2 * x.2 * C := Nat.zero_le _
        nlinarith
      calc _ ≤ (A + 2 * (x.2 + suw wp) * C) * 2 * 2 ^ wp.length := Nat.mul_le_mul_right _ h6
        _ = _ := by ring
    · have sa : ∀ (l : List (Nat × Nat)) (f g : Nat × Nat → Nat),
          (l.map fun y => f y + g y).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g
        induction l with
        | nil => rfl
        | cons b l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      congr 1
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [offs, List.map_append, List.sum_append, List.map_map, sa]
        congr 3
        refine List.map_congr_left fun y _ => ?_
        simp only [Function.comp]; rw [← hM, Nat.add_assoc]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [offs, List.map_append, List.sum_append, List.map_map, ← sa]
        congr 2
        refine List.map_congr_left fun y _ => ?_
        simp only [Function.comp]; rw [← hM, Nat.add_assoc]; ring

theorem offs_scale (m : Nat) (wp : List (Nat × Nat)) :
    offs (16 * m) wp = (offs m wp).map fun y => (16 * y.1, y.2) := by
  induction wp with
  | nil => rfl
  | cons x wp ih =>
    rw [offs, offs, ih, List.map_append, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp, Prod.mk.injEq, and_true]; ring

theorem red_eq (m : Nat) (wp : List (Nat × Nat)) (F : Nat) (hw : suw wp * 2 ^ wp.length < 32768) (hw0 : suw wp ≠ 0)
    (h : ∀ t, F.testBit t = true → t < 16 * m * 2 ^ wp.length ∧ 16 ∣ t) : ∃ c a,
    (∀ (α : Type) (k : Nat → Nat → α), rd wp (16 * m * 2 ^ wp.length) F 0 k = k c a) ∧
    c = ∑ q ∈ Finset.range m, (prs' (16 * m) wp F q).length * 65536 ^ q ∧
    a = ∑ q ∈ Finset.range m, ((prs' (16 * m) wp F q).map Prod.snd).sum * 65536 ^ q := by
  classical
  refine ⟨_, _, fun α k => ?_, rfl, rfl⟩
  have hw1 : 2 ^ wp.length ≤ suw wp * 2 ^ wp.length := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw0)
  have h1 := rd_eq m wp (fun q => if F.testBit (16 * q) = true then 1 else 0) (fun _ => 0) 1 0
    (fun q => by show (if _ then 1 else 0) ≤ 1; split_ifs <;> omega) (fun _ => le_rfl) (by omega) (by
      rw [zero_add, mul_one, Nat.mul_assoc]; omega) α k
  have h2 := bit_sum (m * 2 ^ wp.length) F fun t ht => by
    have := h t ht; rw [Nat.mul_assoc] at this; exact this
  rw [← h2] at h1
  simp only [Nat.zero_mul, Finset.sum_const_zero] at h1
  rw [h1]
  have key : ∀ (l : List (Nat × Nat)) (q : Nat),
      (l.map fun y => if F.testBit (16 * (q + y.1)) = true then 1 else 0).sum =
        ((l.map fun y => (16 * y.1, y.2)).filter fun x => F.testBit (16 * q + x.1)).length ∧
      (l.map fun y => 0 + y.2 * if F.testBit (16 * (q + y.1)) = true then 1 else 0).sum =
        (((l.map fun y => (16 * y.1, y.2)).filter fun x => F.testBit (16 * q + x.1)).map Prod.snd).sum := by
    intro l q
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons y l ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, Nat.mul_add] at ih ⊢
      by_cases h3 : F.testBit (16 * q + 16 * y.1) = true
      · simp only [h3, if_true, List.length_cons, List.map_cons, List.sum_cons]
        exact ⟨by rw [ih.1]; ring, by rw [ih.2]; ring⟩
      · simp only [h3, if_false]
        exact ⟨by rw [ih.1]; simp, by rw [ih.2]; simp⟩
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold prs'; rw [offs_scale, (key _ q).1]
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold prs'; rw [offs_scale, (key _ q).2]

/-! ### one certificate -/

/-- the inside pattern together with the boundary data is a real one -/
def Good (gs : List Nat) (pts : List Nat) (a n : Nat → Prop) : Prop :=
  ∀ i ∈ pts, n i ∨ ∃ g ∈ gs, g.testBit i = true ∧ ∀ j ∈ pts, g.testBit j = true → a j

theorem asc_sound (l : List (Nat × Nat)) (k : Nat) (h : asc l k = true) :
    (l.map Prod.fst).Nodup ∧ ∀ i ∈ l.map Prod.fst, k ≤ i := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    have e : asc (x :: l) k = bif Nat.ble k x.1 then asc l (Nat.succ x.1) else false := rfl
    rw [e] at h
    by_cases h1 : Nat.ble k x.1 = true
    · rw [h1, cond_true] at h
      have h2 := Nat.le_of_ble_eq_true h1
      obtain ⟨h3, h4⟩ := ih _ h
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun h5 => by have := h4 _ h5; omega, h3⟩
      · intro i hi
        rw [List.map_cons, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact h2
        · have := h4 i hi; omega
    · simp [h1] at h

theorem subs_sound (K : Nat) (l : List Nat) (h : subs K l = true) : ∀ g ∈ l, g &&& K = g := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have e : subs K (g :: l) = bif Nat.beq (Nat.land g K) g then subs K l else false := rfl
    rw [e, bq, la] at h
    by_cases h1 : g &&& K = g
    · simp only [h1, decide_true, cond_true] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact ih h x hx
    · simp [h1] at h

theorem orl_tb (l : List Nat) (i : Nat) : (orl (l.map fun x => Nat.pow 2 x)).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [orl]
  | cons a l ih =>
    have e : orl ((a :: l).map fun x => Nat.pow 2 x) = 2 ^ a ||| orl (l.map fun x => Nat.pow 2 x) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons]
    simp [eq_comm]

theorem sum_lt (m : Nat) (x : Nat → Nat) (hx : ∀ q, x q ≤ 32767) :
    ∑ q ∈ Finset.range m, x q * 65536 ^ q < 65536 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h9 : x m * 65536 ^ m ≤ 32767 * 65536 ^ m := Nat.mul_le_mul_right _ (hx m)
    have h8 : 0 < 65536 ^ m := by positivity
    linarith

theorem cf {b x : Bool} (h : (bif b then x else false) = true) : b = true ∧ x = true := by
  cases b <;> simp_all

theorem cnf {b x : Bool} (h : (bif b then false else x) = true) : b = false ∧ x = true := by
  cases b <;> simp_all

theorem Ev.congr {t : Nat} {a n a' n' : Nat → Prop} {pts : List Nat} {l : List Pt}
    (h : Ev t a n pts l) (h' : ∀ i ∈ pts, (a' i ↔ a i) ∧ (n' i ↔ n i)) : Ev t a' n' pts l := by
  unfold Ev at *
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h1 h2 ih =>
    refine List.Forall₂.cons ?_ (ih fun i hi => h' i (List.mem_cons_of_mem _ hi))
    have := h' _ List.mem_cons_self
    rw [this.1, this.2]; exact h1

open Classical in
theorem cert_core (K : Nat) (gm : Nat → Nat) (wp : List (Nat × Nat)) (bp js : List Nat)
    (h : certOK K gm wp bp js = true) :
    0 < suw wp ∧ (wp.map Prod.fst).Nodup ∧ (∀ i ∈ wp.map Prod.fst ++ bp, K.testBit i = true) ∧
    (∀ j ∈ js, ∀ i, (gm j).testBit i = true → i ∈ wp.map Prod.fst ++ bp) ∧
    ∀ a0 n0 : Nat → Prop, (∀ i ∈ bp, a0 i ∨ n0 i) → ∃ (L0 : Nat) (C : Nat × Nat → Prop), 0 < L0 ∧
      (∀ R : Nat → Prop, C (selo L0 R wp) ↔ Good (js.map gm) (wp.map Prod.fst ++ bp)
        (fun i => if i ∈ wp.map Prod.fst then R i else a0 i)
        (fun i => if i ∈ wp.map Prod.fst then ¬ R i else n0 i)) ∧
      suw wp * ((offs L0 wp).filter fun x => decide (C x)).length ≤
        (((offs L0 wp).filter fun x => decide (C x)).map Prod.snd).sum := by
  unfold certOK at h
  rw [frc_eq] at h
  obtain ⟨h1, h⟩ := cnf h
  obtain ⟨h2, h⟩ := cnf h
  obtain ⟨h3, h⟩ := cf h
  rw [bq, decide_eq_false_iff_not] at h1
  have h2' : suw wp * 2 ^ wp.length < 32768 := by
    by_contra h3
    have : Nat.ble 32768 (Nat.mul (suw wp) (Nat.pow 2 wp.length)) = true :=
      Nat.ble_eq_true_of_le (Nat.le_of_not_lt h3)
    rw [this] at h2; exact absurd h2 (by simp)
  have hnd := (asc_sound _ _ h3).1
  rw [fn_eq, frc_eq, frc_eq, frc_eq, lo] at h
  set Rr := orl (wp.map fun x => Nat.pow 2 x.1) ||| orl (bp.map fun i => Nat.pow 2 i) with hRr
  have hWm : ∀ i, (orl (wp.map fun x => Nat.pow 2 x.1)).testBit i = true ↔ i ∈ wp.map Prod.fst := by
    intro i
    have : (wp.map fun x => Nat.pow 2 x.1) = (wp.map Prod.fst).map fun x => Nat.pow 2 x := by
      rw [List.map_map]; rfl
    rw [this, orl_tb]
  have hR : ∀ i, Rr.testBit i = true ↔ i ∈ wp.map Prod.fst ++ bp := by
    intro i
    rw [hRr, Nat.testBit_or, Bool.or_eq_true, hWm, orl_tb, List.mem_append]
  obtain ⟨h4, h⟩ := cf h
  obtain ⟨h6, h⟩ := cf h
  obtain ⟨h5, h⟩ := cf h
  rw [bq, la, decide_eq_true_eq] at h4 h6
  have hdis : ∀ i ∈ bp, i ∉ wp.map Prod.fst := by
    intro i hi hi'
    have := congrArg (fun x => x.testBit i) h6
    simp only [Nat.testBit_and, (hWm i).2 hi', (orl_tb bp i).2 hi] at this
    simp at this
  refine ⟨Nat.pos_of_ne_zero h1, hnd, fun i hi => (land_sub _ _).1 h4 i ((hR i).2 hi),
    fun j hj i hi => (hR i).1 ((land_sub _ _).1 (subs_sound _ _ h5 _ (List.mem_map_of_mem hj)) i hi), ?_⟩
  intro a0 n0 han
  obtain ⟨m, o0, l0, e1, e2, e3, e4⟩ := eB_eq bp
  obtain ⟨o, l, e5, e6, e7, e8⟩ := eW_eq (16 * m) o0 l0 wp ⟨m, rfl⟩ e2 fun t ht => (e3 t).1 ht
  rw [e1, e5, avs_eq] at h
  set F := fv ((js.map gm).map fun g => (g, av g l o)) l o with hF
  obtain ⟨c, a, e9, e10, e11⟩ := red_eq m wp F h2' h1 fun t ht => e7 t (fv_sub _ _ _ _ ht)
  rw [e9, frc_eq, frc_eq] at h
  obtain ⟨t, ht, hE⟩ := e4 a0 n0 han
  obtain ⟨htL, q, rfl⟩ := (e3 t).1 ht
  have hq : q < m := by omega
  have hm : 0 < m := by omega
  refine ⟨16 * m, fun x => F.testBit (16 * q + x.1) = true, by omega, ?_, ?_⟩
  · intro R
    set a' : Nat → Prop := fun i => if i ∈ wp.map Prod.fst then R i else a0 i with ha'
    set n' : Nat → Prop := fun i => if i ∈ wp.map Prod.fst then ¬ R i else n0 i with hn'
    have hE' : Ev (16 * q) a' n' bp l0 := hE.congr fun i hi => by
      simp only [ha', hn', if_neg (hdis i hi), and_self]
    obtain ⟨h7, h8⟩ := e8 a' n' bp _ ht hE' fun i hi => by simp only [ha', hn', hi, if_true]
    have h9 : selo (16 * m) a' wp = selo (16 * m) R wp := selo_congr _ _ _ _ fun i hi => by
      simp only [ha', hi, if_true]
    rw [h9] at h7 h8
    change F.testBit (16 * q + (selo (16 * m) R wp).1) = true ↔ _
    rw [hF, fv_tb h8]
    unfold Good
    simp only [h7, true_and]
    refine forall₂_congr fun i _ => or_congr Iff.rfl ?_
    constructor
    · rintro ⟨x, hx, hx1, hx2⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact ⟨g, hg, hx1, ((av_tb h8 g o).1 hx2).2⟩
    · rintro ⟨g, hg, hg1, hg2⟩
      exact ⟨(g, av g l o), List.mem_map.2 ⟨g, hg, rfl⟩, hg1, (av_tb h8 g o).2 ⟨h7, hg2⟩⟩
  · obtain ⟨h7, h⟩ := cf h
    rw [bq, la, decide_eq_true_eq] at h
    have h7' : suw wp * c ≤ a := Nat.le_of_ble_eq_true h7
    set tw := suw wp with htw
    set dc : Nat → Nat := fun q => (prs' (16 * m) wp F q).length with hdc
    set da : Nat → Nat := fun q => ((prs' (16 * m) wp F q).map Prod.snd).sum with hda
    have bc : ∀ q, dc q ≤ 2 ^ wp.length := fun q => by
      rw [← offs_len (16 * m) wp]; exact List.length_filter_le _ _
    have ba : ∀ q, da q ≤ tw * 2 ^ wp.length := fun q => by
      rw [htw, ← offs_sum (16 * m) wp]
      exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _
    set d := a - tw * c with hd
    have hdb : ∀ q < m, d / 65536 ^ q % 65536 < 32768 := by
      intro q hq
      have h8 := congrArg (fun x => x.testBit (16 * q + 15)) h
      have h9 : (Nat.mul 32768 o0).testBit (16 * q + 15) = true := by
        change (32768 * o0).testBit (16 * q + 15) = true
        have : 32768 * o0 = o0 <<< 15 := by rw [Nat.shiftLeft_eq]; ring
        rw [this, Nat.testBit_shiftLeft]
        have : o0.testBit (16 * q) = true := (e3 _).2 ⟨by omega, ⟨q, rfl⟩⟩
        simp [this]
      simp only [Nat.testBit_and, h9, Bool.and_true, Nat.zero_testBit] at h8
      by_contra h10
      have h11 : (d / 65536 ^ q % 65536).testBit 15 = true := by
        have h12 : d / 65536 ^ q % 65536 < 2 ^ 16 := Nat.mod_lt _ (by norm_num)
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        norm_num at h12 ⊢
        omega
      have h14 : (65536 : Nat) ^ q = 2 ^ (16 * q) := by rw [pow_mul]; norm_num
      have h15 : (65536 : Nat) = 2 ^ 16 := by norm_num
      rw [h14] at h11
      have h16 : (d / 2 ^ (16 * q) % 2 ^ 16).testBit 15 = true := h11
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h16
      have h17 : d.testBit (16 * q + 15) = true := by
        have : 15 + 16 * q = 16 * q + 15 := by ring
        rw [← this]; simpa using h16
      have h18 : d.testBit (16 * q + 15) = false := h8
      rw [h17] at h18; exact absurd h18 (by simp)
    have hle : a < 65536 ^ m := by
      rw [e11]
      exact sum_lt m da fun q => by have := ba q; omega
    have hds := dig_sum m d
    have h0 : d / 65536 ^ m = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0, mul_zero, add_zero] at hds
    have hsum : ∑ q ∈ Finset.range m, da q * 65536 ^ q =
        ∑ q ∈ Finset.range m, (tw * dc q + d / 65536 ^ q % 65536) * 65536 ^ q := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← hds, ← e11]
      have : ∑ q ∈ Finset.range m, tw * dc q * 65536 ^ q = tw * c := by
        rw [e10, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      rw [this]; omega
    have h9 := dig_inj m _ _ (fun q _ => by have := ba q; omega) (fun q hq => by
      have h10 := hdb q hq
      have h11 : tw * dc q ≤ tw * 2 ^ wp.length := Nat.mul_le_mul_left _ (bc q)
      omega) hsum q hq
    have h10 : tw * dc q ≤ da q := by omega
    have h11 : prs' (16 * m) wp F q = (offs (16 * m) wp).filter
        fun x => @decide (F.testBit (16 * q + x.1) = true) (Classical.propDecidable _) := by
      unfold prs'; congr 1; funext x; rw [Bool.eq_iff_iff]; simp
    simp only [hdc, hda, h11] at h10
    exact h10

/-! ### from one certificate to an abundant point -/

open Prove2MeFranklCyclicSpanFour

def img {V : Type} [DecidableEq V] (e : Nat → V) (m : Nat) : Finset V :=
  ((Finset.range m).filter fun i => m.testBit i = true).image e

theorem mem_img {V : Type} [DecidableEq V] (e : Nat → V) (m : Nat) (x : V) :
    x ∈ img e m ↔ ∃ i, m.testBit i = true ∧ e i = x := by
  simp only [img, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨i, h.2, rfl⟩
  · rintro ⟨i, h, rfl⟩
    refine ⟨i, ⟨?_, h⟩, rfl⟩
    by_contra h1
    have h2 : m < 2 ^ i := lt_of_le_of_lt (Nat.le_of_not_lt h1) Nat.lt_two_pow_self
    rw [Nat.testBit_lt_two_pow h2] at h
    exact absurd h (by simp)

theorem mem_gen {V : Type} [DecidableEq V] (F : Finset (Finset V)) (X : Finset V) :
    X ∈ Generated F ↔ ∀ x ∈ X, ∃ B ∈ F, B ⊆ X ∧ x ∈ B := by
  classical
  simp only [Generated, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨T, hT, rfl⟩ x hx
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx
    exact ⟨B, hT hB, fun y hy => Finset.mem_biUnion.2 ⟨B, hB, hy⟩, hxB⟩
  · intro h
    refine ⟨F.filter (· ⊆ X), Finset.filter_subset _ _, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro ⟨B, ⟨_, h1⟩, h2⟩; exact h1 h2
    · intro hx
      obtain ⟨B, h1, h2, h3⟩ := h x hx
      exact ⟨B, ⟨h1, h2⟩, h3⟩

open Classical in
theorem selo_sum {V : Type} [DecidableEq V] (F : Finset (Finset V)) (L0 : Nat) (e : Nat → V)
    (wp : List (Nat × Nat)) : ∑ X ∈ Generated F, (selo L0 (fun i => e i ∈ X) wp).2 =
      (wp.map fun x => 2 * x.2 * frequency F (e x.1)).sum := by
  induction wp with
  | nil => simp [selo]
  | cons y l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    have : ∀ X : Finset V, (selo L0 (fun i => e i ∈ X) (y :: l)).2 = (if e y.1 ∈ X then 2 * y.2 else 0) +
        (selo L0 (fun i => e i ∈ X) l).2 := by
      intro X
      by_cases h : e y.1 ∈ X
      · simp only [selo, h, if_true]; ring
      · simp only [selo, h, if_false]; ring
    rw [Finset.sum_congr rfl fun X _ => this X, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul]
    unfold frequency; ring

theorem final_pt {V : Type} [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V) (wp : List (Nat × Nat))
    (h0 : 0 < suw wp) (h : suw wp * (Generated F).card ≤
      (wp.map fun x => 2 * x.2 * frequency F (e x.1)).sum) :
    ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  by_contra h1
  push Not at h1
  have : ∀ l : List (Nat × Nat), (l.map fun x => 2 * x.2 * frequency F (e x.1)).sum ≤
      suw l * (Generated F).card ∧ (0 < suw l →
      (l.map fun x => 2 * x.2 * frequency F (e x.1)).sum < suw l * (Generated F).card) := by
    intro l
    induction l with
    | nil => simp [suw]
    | cons y l ih =>
      rw [List.map_cons, List.sum_cons, suw_cons, add_mul]
      have h2 := h1 (e y.1)
      have h3 : 2 * y.2 * frequency F (e y.1) ≤ y.2 * (Generated F).card := by
        have := Nat.mul_le_mul_left y.2 h2.le
        linarith
      refine ⟨by linarith [ih.1], fun h4 => ?_⟩
      by_cases h5 : y.2 = 0
      · rw [h5, zero_add] at h4
        linarith [ih.2 h4]
      · have := Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero h5)
        linarith [ih.1]
  exact absurd h (not_le.2 ((this wp).2 h0))

theorem cert_sound {V : Type} [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V) (K : Nat)
    (hinj : ∀ i j, K.testBit i = true → K.testBit j = true → e i = e j → i = j)
    (gm : Nat → Nat) (wp : List (Nat × Nat)) (bp js : List Nat)
    (h : certOK K gm wp bp js = true)
    (hF : ∀ j ∈ js, img e (gm j) ∈ F)
    (hloc : ∀ i ∈ wp.map Prod.fst, ∀ B ∈ F, e i ∈ B → ∃ j ∈ js, B = img e (gm j)) :
    ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  classical
  obtain ⟨h0, hnd, hK, hg, hcore⟩ := cert_core K gm wp bp js h
  refine final_pt F e wp h0 ?_
  set I := wp.map Prod.fst with hI
  set Ws : Finset V := (I.map e).toFinset with hWs
  have mWs : ∀ x, x ∈ Ws ↔ ∃ i ∈ I, e i = x := fun x => by simp [hWs]
  have inj : ∀ i ∈ I ++ bp, ∀ j ∈ I ++ bp, e i = e j → i = j :=
    fun i hi j hj hij => hinj i j (hK i hi) (hK j hj) hij
  rw [← selo_sum F 1 e wp]
  -- the first component does not matter for the weight
  have hw2 : ∀ (L L' : Nat) (R : Nat → Prop), (selo L R wp).2 = (selo L' R wp).2 := by
    intro L L' R
    clear * -
    induction wp with
    | nil => rfl
    | cons y l ih => by_cases h : R y.1 <;> simp only [selo, h, if_true, if_false, ih]
  have hfib : ∀ Y ∈ (Generated F).image (· \ Ws),
      suw wp * ((Generated F).filter fun X => X \ Ws = Y).card ≤
        ∑ X ∈ (Generated F).filter (fun X => X \ Ws = Y), (selo 1 (fun i => e i ∈ X) wp).2 := by
    intro Y hY
    obtain ⟨X0, hX0, hX0Y⟩ := Finset.mem_image.1 hY
    have hYW : ∀ x ∈ Y, x ∉ Ws := fun x hx => by
      rw [← hX0Y] at hx; exact (Finset.mem_sdiff.1 hx).2
    set Z : Finset V := (F.filter fun B => Disjoint B Ws ∧ B ⊆ Y).biUnion id with hZ
    have mZ : ∀ x, x ∈ Z ↔ ∃ B ∈ F, Disjoint B Ws ∧ B ⊆ Y ∧ x ∈ B := fun x => by
      simp only [hZ, Finset.mem_biUnion, Finset.mem_filter, id]
      constructor
      · rintro ⟨B, ⟨h1, h2, h3⟩, h4⟩; exact ⟨B, h1, h2, h3, h4⟩
      · rintro ⟨B, h1, h2, h3, h4⟩; exact ⟨B, ⟨h1, h2, h3⟩, h4⟩
    obtain ⟨L0, C, hL0, hC, hle⟩ := hcore (fun b => e b ∈ Y) (fun b => ¬ (e b ∈ Y ∧ e b ∉ Z))
      (fun b _ => by tauto)
    -- a member that meets the inside is one of the listed generators
    have hlocal : ∀ B ∈ F, ¬ Disjoint B Ws → ∃ j ∈ js, B = img e (gm j) := by
      intro B hB hd
      obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 hd
      obtain ⟨i, hi, rfl⟩ := (mWs x).1 hx2
      exact hloc i hi B hB hx1
    have hsel : ∀ X, X ∈ Generated F → X \ Ws = Y → C (selo L0 (fun i => e i ∈ X) wp) := by
      intro X hX hXY
      have mX : ∀ x, x ∈ X → x ∉ Ws → x ∈ Y := fun x h1 h2 => by
        rw [← hXY]; exact Finset.mem_sdiff.2 ⟨h1, h2⟩
      have hYX : ∀ x ∈ Y, x ∈ X := fun x hx => by
        rw [← hXY] at hx; exact (Finset.mem_sdiff.1 hx).1
      rw [hC]
      intro i hi
      have use : ∀ B ∈ F, B ⊆ X → e i ∈ B → ¬ Disjoint B Ws → ∃ g ∈ js.map gm, g.testBit i = true ∧
          ∀ j ∈ I ++ bp, g.testBit j = true → if j ∈ I then e j ∈ X else e j ∈ Y := by
        intro B hB hBX hiB hd
        obtain ⟨j, hj, rfl⟩ := hlocal B hB hd
        refine ⟨gm j, List.mem_map_of_mem hj, ?_, ?_⟩
        · obtain ⟨i', hi', hee⟩ := (mem_img _ _ _).1 hiB
          rwa [inj i' (hg j hj i' hi') i hi hee] at hi'
        · intro j' hj' hb
          have h1 : e j' ∈ X := hBX ((mem_img _ _ _).2 ⟨j', hb, rfl⟩)
          split_ifs with h2
          · exact h1
          · refine mX _ h1 fun h3 => h2 ?_
            obtain ⟨i', hi', hee⟩ := (mWs _).1 h3
            rwa [← inj i' (List.mem_append_left _ hi') j' hj' hee]
      by_cases hiI : i ∈ I
      · simp only [hiI, if_true]
        by_cases hiX : e i ∈ X
        · right
          obtain ⟨B, hB, hBX, hiB⟩ := (mem_gen F X).1 hX _ hiX
          exact use B hB hBX hiB fun hd => Finset.disjoint_left.1 hd hiB ((mWs _).2 ⟨i, hiI, rfl⟩)
        · left; exact hiX
      · simp only [hiI, if_false]
        by_cases hiY : e i ∈ Y ∧ e i ∉ Z
        · right
          obtain ⟨B, hB, hBX, hiB⟩ := (mem_gen F X).1 hX _ (hYX _ hiY.1)
          refine use B hB hBX hiB fun hd => hiY.2 ((mZ _).2 ⟨B, hB, hd, ?_, hiB⟩)
          intro x hx
          exact mX x (hBX hx) (Finset.disjoint_left.1 hd hx)
        · left; exact hiY
    have hback : ∀ R : Nat → Prop, C (selo L0 R wp) → ∃ X, X ∈ Generated F ∧ X \ Ws = Y ∧
        ∀ i ∈ I, (e i ∈ X ↔ R i) := by
      intro R hR
      rw [hC] at hR
      set S : Finset V := ((I.filter fun i => decide (R i)).map e).toFinset with hS
      have mS : ∀ x, x ∈ S ↔ ∃ i ∈ I, R i ∧ e i = x := fun x => by
        simp [hS, and_assoc]
      have hSI : ∀ i ∈ I, (e i ∈ S ∪ Y ↔ R i) := by
        intro i hi
        rw [Finset.mem_union, mS]
        constructor
        · rintro (⟨i', hi', hR', hee⟩ | h1)
          · rwa [← inj i' (List.mem_append_left _ hi') i (List.mem_append_left _ hi) hee]
          · exact absurd ((mWs _).2 ⟨i, hi, rfl⟩) (hYW _ h1)
        · intro h1; exact Or.inl ⟨i, hi, h1, rfl⟩
      refine ⟨S ∪ Y, ?_, ?_, hSI⟩
      · rw [mem_gen]
        have gsub : ∀ g ∈ js.map gm, (∀ j ∈ I ++ bp, g.testBit j = true →
            if j ∈ I then R j else e j ∈ Y) → img e g ∈ F ∧ img e g ⊆ S ∪ Y := by
          intro g hg1 hg2
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg1
          refine ⟨hF j hj, ?_⟩
          intro x hx
          obtain ⟨i, hi, rfl⟩ := (mem_img _ _ _).1 hx
          have h1 := hg2 i (hg j hj i hi) hi
          split_ifs at h1 with h2
          · exact (hSI i h2).2 h1
          · exact Finset.mem_union_right _ h1
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · obtain ⟨i, hi, hRi, rfl⟩ := (mS x).1 hx
          rcases hR i (List.mem_append_left _ hi) with h1 | ⟨g, hg1, hg2, hg3⟩
          · simp only [hi, if_true] at h1; exact absurd hRi h1
          · obtain ⟨h2, h3⟩ := gsub g hg1 hg3
            exact ⟨_, h2, h3, (mem_img _ _ _).2 ⟨i, hg2, rfl⟩⟩
        · by_cases hxZ : x ∈ Z
          · obtain ⟨B, hB, _, h2, h3⟩ := (mZ x).1 hxZ
            exact ⟨B, hB, h2.trans Finset.subset_union_right, h3⟩
          · -- `x` was covered by a local generator in `X0`
            have hxX0 : x ∈ X0 := by rw [← hX0Y] at hx; exact (Finset.mem_sdiff.1 hx).1
            obtain ⟨B, hB, hBX, hxB⟩ := (mem_gen F X0).1 hX0 _ hxX0
            have hd : ¬ Disjoint B Ws := fun hd => hxZ ((mZ x).2 ⟨B, hB, hd, fun y hy => by
              rw [← hX0Y]; exact Finset.mem_sdiff.2 ⟨hBX hy, Finset.disjoint_left.1 hd hy⟩, hxB⟩)
            obtain ⟨j, hj, rfl⟩ := hlocal B hB hd
            obtain ⟨i, hi, rfl⟩ := (mem_img _ _ _).1 hxB
            have hiI : i ∉ I := fun h1 => hYW _ hx ((mWs _).2 ⟨i, h1, rfl⟩)
            have hib := hg j hj i hi
            rcases hR i hib with h1 | ⟨g, hg1, hg2, hg3⟩
            · simp only [hiI, if_false] at h1; exact absurd ⟨hx, hxZ⟩ h1
            · obtain ⟨h2, h3⟩ := gsub g hg1 hg3
              exact ⟨_, h2, h3, (mem_img _ _ _).2 ⟨i, hg2, rfl⟩⟩
      · ext x
        rw [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · obtain ⟨i, hi, _, rfl⟩ := (mS x).1 h1
            exact absurd ((mWs _).2 ⟨i, hi, rfl⟩) h2
          · exact h1
        · intro h1; exact ⟨Or.inr h1, hYW x h1⟩
    -- count
    set g : Finset V → Nat × Nat := fun X => selo L0 (fun i => e i ∈ X) wp with hgdef
    set G := (Generated F).filter fun X => X \ Ws = Y with hG
    set L := (offs L0 wp).filter fun x => decide (C x) with hL
    have hLnd : L.Nodup := (nodup_offs L0 hL0 wp).filter _
    have himg : G.image g = L.toFinset := by
      ext x
      simp only [Finset.mem_image, List.mem_toFinset, hL, List.mem_filter, decide_eq_true_eq,
        hG, Finset.mem_filter]
      constructor
      · rintro ⟨X, ⟨h1, h2⟩, rfl⟩
        exact ⟨(mem_offs L0 wp hnd _).2 ⟨_, rfl⟩, hsel X h1 h2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨R, rfl⟩ := (mem_offs L0 wp hnd _).1 h1
        obtain ⟨X, h3, h4, h5⟩ := hback R h2
        exact ⟨X, ⟨h3, h4⟩, selo_congr _ _ _ _ h5⟩
    have hginj : Set.InjOn g (G : Set (Finset V)) := by
      intro X hX X' hX' hXX
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hX)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hX')).2
      have h3 := selo_inj L0 hL0 wp hnd _ _ hXX
      ext x
      by_cases hx : x ∈ Ws
      · obtain ⟨i, hi, rfl⟩ := (mWs x).1 hx
        exact h3 i hi
      · have h4 := congrArg (x ∈ ·) (h1.trans h2.symm)
        simpa [hx] using h4
    have hcard : G.card = L.length := by
      rw [← Finset.card_image_of_injOn hginj, himg, List.toFinset_card_of_nodup hLnd]
    have hsum : ∑ X ∈ G, (selo 1 (fun i => e i ∈ X) wp).2 = (L.map Prod.snd).sum := by
      rw [← List.sum_toFinset _ hLnd, ← himg, Finset.sum_image hginj]
      exact Finset.sum_congr rfl fun X _ => hw2 _ _ _
    rw [hcard, hsum]
    exact hle
  have hmap : ∀ X ∈ Generated F, X \ Ws ∈ (Generated F).image (· \ Ws) :=
    fun X hX => Finset.mem_image_of_mem _ hX
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to hmap]
  exact Finset.sum_le_sum hfib

/-! ### three triples through one point: weighted flows on the fibres -/

inductive FT where
  | B (s : Nat) (l r : FT)
  | L (t : List Nat)

/-- union of the known sets inside `T` -/
noncomputable def cvj (T : Nat) (J : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a)
    (fun g _ ih a => bif Nat.beq (Nat.land g T) g then frc (Nat.lor a g) ih else ih a) J

/-- some known member lies inside `T` -/
noncomputable def anyj (T : Nat) (J : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun g _ ih => bif Nat.beq (Nat.land g T) g then true else ih) J

/-- the transfers: total in, total out, total amount -/
noncomputable def ftr (A J : List Nat) (l : List Nat) : Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool)
    (fun i o t k => k i o t)
    (fun x _ ih i o t k =>
      frc (Nat.mod x 128) fun S => frc (Nat.mod (Nat.div x 128) 128) fun T => frc (Nat.div x 16384) fun f =>
      frc (cvj T A (cvj T J 0)) fun c =>
      bif (bif Nat.beq (Nat.lor S c) T then true else bif Nat.beq c T then anyj T J else false) then
        frc (Nat.add i (Nat.mul f (Nat.pow 65536 T))) fun i =>
        frc (Nat.add o (Nat.mul f (Nat.pow 65536 S))) fun o => ih i o (Nat.add t f) k
      else false) l

noncomputable def wtS (S : Nat) (wp : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun x _ ih => bif Nat.beq (Nat.land S (Nat.pow 2 x.1)) 0 then ih else Nat.add (Nat.mul 2 x.2) ih) wp

/-- `S` cannot be a member: it would force an excluded set -/
noncomputable def exj (S : Nat) (A J : List Nat) (O : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun o _ ih => bif Nat.beq (Nat.lor S (cvj o A (cvj o J 0))) o then true else ih) O

noncomputable def ffin (tw i o : Nat) (wp : List (Nat × Nat)) (A J O : List Nat) (P : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun S ih => bif (bif Nat.ble (Nat.add tw (Nat.mod (Nat.div i (Nat.pow 65536 S)) 65536))
        (Nat.add (wtS S wp) (Nat.mod (Nat.div o (Nat.pow 65536 S)) 65536)) then true
        else exj S A J O) then ih else false) P

noncomputable def fck (tw P : Nat) (wp : List (Nat × Nat)) (A : List Nat) (t : FT) : List Nat → List Nat → Bool :=
  FT.rec (motive := fun _ => List Nat → List Nat → Bool)
    (fun s _ _ h1 h2 J O => bif h1 (s :: J) O then h2 J (s :: O) else false)
    (fun l J O => ftr A J l 0 0 0 fun i o t => bif Nat.ble 65536 t then false else ffin tw i o wp A J O P) t

section flow
variable {G : Nat → Prop} {A : List Nat}

theorem cvj_sub (T : Nat) (J : List Nat) (a : Nat) (ha : a &&& T = a) : cvj T J a &&& T = cvj T J a := by
  induction J generalizing a with
  | nil => exact ha
  | cons g J ih =>
    have e : cvj T (g :: J) a = bif Nat.beq (Nat.land g T) g then frc (Nat.lor a g) (cvj T J) else cvj T J a := rfl
    rw [e, frc_eq, bq, la, lo]
    by_cases h : g &&& T = g
    · simp only [h, decide_true, cond_true]
      refine ih _ ?_
      rw [land_sub] at *
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact hi.elim (ha i) (h i)
    · simp only [h, decide_false, cond_false]; exact ih a ha

theorem cvj_A (hA : ∀ g ∈ A, ∀ a, G a → G (a ||| g)) (T : Nat) (J : List Nat) (hJ : ∀ g ∈ J, g ∈ A)
    (S a : Nat) (h : G (S ||| a)) : G (S ||| cvj T J a) := by
  induction J generalizing a with
  | nil => exact h
  | cons g J ih =>
    have e : cvj T (g :: J) a = bif Nat.beq (Nat.land g T) g then frc (Nat.lor a g) (cvj T J) else cvj T J a := rfl
    rw [e, frc_eq, bq, la, lo]
    have ih' := fun a => ih (fun g hg => hJ g (List.mem_cons_of_mem _ hg)) a
    by_cases h1 : g &&& T = g
    · simp only [h1, decide_true, cond_true]
      apply ih'
      rw [← Nat.or_assoc]
      exact hA g (hJ g List.mem_cons_self) _ h
    · simp only [h1, decide_false, cond_false]; exact ih' a h

theorem cvj_J (hU : ∀ a b, G a → G b → G (a ||| b)) (T : Nat) (J : List Nat) (hJ : ∀ g ∈ J, G g)
    (S a : Nat) (h : G (S ||| a)) : G (S ||| cvj T J a) := by
  induction J generalizing a with
  | nil => exact h
  | cons g J ih =>
    have e : cvj T (g :: J) a = bif Nat.beq (Nat.land g T) g then frc (Nat.lor a g) (cvj T J) else cvj T J a := rfl
    rw [e, frc_eq, bq, la, lo]
    have ih' := fun a => ih (fun g hg => hJ g (List.mem_cons_of_mem _ hg)) a
    by_cases h1 : g &&& T = g
    · simp only [h1, decide_true, cond_true]
      apply ih'
      rw [← Nat.or_assoc]
      exact hU _ _ h (hJ g List.mem_cons_self)
    · simp only [h1, decide_false, cond_false]; exact ih' a h

theorem cvj_sup (T : Nat) (J : List Nat) (a i : Nat) (h : a.testBit i = true) :
    (cvj T J a).testBit i = true := by
  induction J generalizing a with
  | nil => exact h
  | cons g J ih =>
    have e : cvj T (g :: J) a = bif Nat.beq (Nat.land g T) g then frc (Nat.lor a g) (cvj T J) else cvj T J a := rfl
    rw [e, frc_eq, bq, la, lo]
    by_cases h1 : g &&& T = g
    · simp only [h1, decide_true, cond_true]
      exact ih _ (by rw [Nat.testBit_or, h, Bool.true_or])
    · simp only [h1, decide_false, cond_false]; exact ih a h

theorem anyj_sound (T : Nat) (J : List Nat) (h : anyj T J = true) : ∃ g ∈ J, g &&& T = g := by
  induction J with
  | nil => exact absurd h (by simp [anyj])
  | cons g J ih =>
    have e : anyj T (g :: J) = bif Nat.beq (Nat.land g T) g then true else anyj T J := rfl
    rw [e, bq, la] at h
    by_cases h1 : g &&& T = g
    · exact ⟨g, List.mem_cons_self, h1⟩
    · simp only [h1, decide_false, cond_false] at h
      obtain ⟨g', h2, h3⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ h2, h3⟩

theorem force (hU : ∀ a b, G a → G b → G (a ||| b)) (hA : ∀ g ∈ A, ∀ a, G a → G (a ||| g))
    (J : List Nat) (hJ : ∀ g ∈ J, G g) (S T : Nat) (hS : G S) : G (S ||| cvj T A (cvj T J 0)) :=
  cvj_A hA T A (fun _ h => h) S _ (cvj_J hU T J hJ S 0 (by simpa using hS))

theorem force' (hU : ∀ a b, G a → G b → G (a ||| b)) (hA : ∀ g ∈ A, ∀ a, G a → G (a ||| g))
    (J : List Nat) (hJ : ∀ g ∈ J, G g) (T : Nat) (hT : anyj T J = true)
    (hc : cvj T A (cvj T J 0) = T) : G T := by
  obtain ⟨g, hg, hgT⟩ := anyj_sound T J hT
  have h1 := force hU hA J hJ g T (hJ g hg)
  rw [hc] at h1
  have : g ||| T = T := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases h : g.testBit i = true
    · rw [(land_sub _ _).1 hgT i h, Bool.or_true]
    · simp [h]
  rwa [this] at h1

open Classical in
/-- soundness of a list of transfers -/
theorem ftr_sound (hU : ∀ a b, G a → G b → G (a ||| b)) (hA : ∀ g ∈ A, ∀ a, G a → G (a ||| g))
    (J : List Nat) (hJ : ∀ g ∈ J, G g) (l : List Nat) (k : Nat → Nat → Nat → Bool) (i o : Nat → Nat)
    (I O t : Nat) (hI : I = ∑ q ∈ Finset.range 128, i q * 65536 ^ q)
    (hO : O = ∑ q ∈ Finset.range 128, o q * 65536 ^ q)
    (hit : ∀ q, i q ≤ t) (hot : ∀ q, o q ≤ t)
    (hle : ∑ q ∈ (Finset.range 128).filter G, o q ≤ ∑ q ∈ (Finset.range 128).filter G, i q)
    (h : ftr A J l I O t k = true) : ∃ (i o : Nat → Nat) (I O t : Nat),
      I = ∑ q ∈ Finset.range 128, i q * 65536 ^ q ∧ O = ∑ q ∈ Finset.range 128, o q * 65536 ^ q ∧
      (∀ q, i q ≤ t) ∧ (∀ q, o q ≤ t) ∧
      ∑ q ∈ (Finset.range 128).filter G, o q ≤ ∑ q ∈ (Finset.range 128).filter G, i q ∧
      k I O t = true := by
  induction l generalizing i o I O t with
  | nil => exact ⟨i, o, I, O, t, hI, hO, hit, hot, hle, h⟩
  | cons x l ih =>
    have e : ftr A J (x :: l) I O t k = frc (Nat.mod x 128) fun S =>
      frc (Nat.mod (Nat.div x 128) 128) fun T => frc (Nat.div x 16384) fun f =>
      frc (cvj T A (cvj T J 0)) fun c =>
      bif (bif Nat.beq (Nat.lor S c) T then true else bif Nat.beq c T then anyj T J else false) then
        frc (Nat.add I (Nat.mul f (Nat.pow 65536 T))) fun i =>
        frc (Nat.add O (Nat.mul f (Nat.pow 65536 S))) fun o => ftr A J l i o (Nat.add t f) k
      else false := rfl
    rw [e] at h
    simp only [frc_eq] at h
    have hS : Nat.mod x 128 < 128 := Nat.mod_lt _ (by norm_num)
    have hT : Nat.mod (Nat.div x 128) 128 < 128 := Nat.mod_lt _ (by norm_num)
    generalize Nat.mod x 128 = S at h hS
    generalize Nat.mod (Nat.div x 128) 128 = T at h hT
    generalize Nat.div x 16384 = f at h
    obtain ⟨h1, h⟩ := cf h
    have hGT : G S → G T := by
      intro hGS
      rw [bq, bq, lo] at h1
      by_cases h2 : S ||| cvj T A (cvj T J 0) = T
      · have := force hU hA J hJ S T hGS
        rwa [h2] at this
      · simp only [h2, decide_false, cond_false] at h1
        obtain ⟨h3, h4⟩ := cf h1
        exact force' hU hA J hJ T h4 (by simpa using h3)
    have upd : ∀ (y : Nat → Nat) (Y U : Nat), U < 128 → Y = ∑ q ∈ Finset.range 128, y q * 65536 ^ q →
        Nat.add Y (Nat.mul f (Nat.pow 65536 U)) =
        ∑ q ∈ Finset.range 128, (y q + if q = U then f else 0) * 65536 ^ q := by
      intro y Y U hU' hY
      simp only [add_mul, Finset.sum_add_distrib, ← hY, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' (Finset.range 128) U, if_pos (Finset.mem_range.2 hU')]; rfl
    refine ih _ _ _ _ _ (upd i I T hT hI) (upd o O S hS hO) ?_ ?_ ?_ h
    · intro q; have := hit q; change _ ≤ t + f; split_ifs <;> omega
    · intro q; have := hot q; change _ ≤ t + f; split_ifs <;> omega
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_range,
        hS, hT, true_and]
      by_cases hGS : G S
      · simp only [hGS, hGT hGS, if_true]; omega
      · simp only [hGS, if_false]; omega

theorem dig_get (B : Nat) (hB : 0 < B) (m : Nat) (x : Nat → Nat) (hx : ∀ q, x q < B) (q : Nat) (hq : q < m) :
    (∑ q ∈ Finset.range m, x q * B ^ q) / B ^ q % B = x q := by
  induction q generalizing m x with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have : ∑ q ∈ Finset.range m, x (q + 1) * B ^ (q + 1) = B * ∑ q ∈ Finset.range m, x (q + 1) * B ^ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (hx 0)]
  | succ q ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have : ∑ q ∈ Finset.range m, x (q + 1) * B ^ (q + 1) = B * ∑ q ∈ Finset.range m, x (q + 1) * B ^ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB, Nat.div_eq_of_lt (hx 0), add_zero]
    exact ih m (fun q => x (q + 1)) (fun q => hx _) (by omega)

theorem exj_sound (hU : ∀ a b, G a → G b → G (a ||| b)) (hA : ∀ g ∈ A, ∀ a, G a → G (a ||| g))
    (J : List Nat) (hJ : ∀ g ∈ J, G g) (S : Nat) (O : List Nat) (hO : ∀ o ∈ O, ¬ G o)
    (h : exj S A J O = true) : ¬ G S := by
  induction O with
  | nil => exact absurd h (by simp [exj])
  | cons o O ih =>
    have e : exj S A J (o :: O) = bif Nat.beq (Nat.lor S (cvj o A (cvj o J 0))) o then true
      else exj S A J O := rfl
    rw [e, bq, lo] at h
    by_cases h1 : S ||| cvj o A (cvj o J 0) = o
    · intro hS
      have := force hU hA J hJ S o hS
      rw [h1] at this
      exact hO o List.mem_cons_self this
    · simp only [h1, decide_false, cond_false] at h
      exact ih (fun o ho => hO o (List.mem_cons_of_mem _ ho)) h

open Classical in
theorem fck_sound (hU : ∀ a b, G a → G b → G (a ||| b)) (hA : ∀ g ∈ A, ∀ a, G a → G (a ||| g))
    (tw P : Nat) (hP : P ≤ 128) (hGP : ∀ S, G S → S < P) (wp : List (Nat × Nat)) (t : FT)
    (J O : List Nat) (hJ : ∀ g ∈ J, G g) (hO : ∀ o ∈ O, ¬ G o) (h : fck tw P wp A t J O = true) :
    tw * ((Finset.range 128).filter G).card ≤ ∑ S ∈ (Finset.range 128).filter G, wtS S wp := by
  induction t generalizing J O with
  | B s l r ih1 ih2 =>
    have e : fck tw P wp A (FT.B s l r) J O = bif fck tw P wp A l (s :: J) O then
      fck tw P wp A r J (s :: O) else false := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := cf h
    by_cases hs : G s
    · exact ih1 (s :: J) O (by simpa [hs] using hJ) hO h1
    · exact ih2 J (s :: O) hJ (by simpa [hs] using hO) h2
  | L l =>
    have e : fck tw P wp A (FT.L l) J O = ftr A J l 0 0 0 fun i o t => bif Nat.ble 65536 t then false
      else ffin tw i o wp A J O P := rfl
    rw [e] at h
    obtain ⟨i, o, I, Ot, t, h1, h2, h3, h4, h5, h6⟩ := ftr_sound hU hA J hJ l _ (fun _ => 0) (fun _ => 0)
      0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp) h
    obtain ⟨h7, h8⟩ := cnf h6
    have ht : t < 65536 := by
      by_contra h9
      rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt h9)] at h7; exact absurd h7 (by simp)
    have key : ∀ P' ≤ P, ffin tw I Ot wp A J O P' = true → ∀ S < P', G S → tw + i S ≤ wtS S wp + o S := by
      intro P'
      induction P' with
      | zero => intro _ _ S hS; omega
      | succ q ih =>
        intro hq hf S hS hGS
        have e : ffin tw I Ot wp A J O (q + 1) = bif (bif Nat.ble
            (Nat.add tw (Nat.mod (Nat.div I (Nat.pow 65536 q)) 65536))
            (Nat.add (wtS q wp) (Nat.mod (Nat.div Ot (Nat.pow 65536 q)) 65536)) then true
            else exj q A J O) then ffin tw I Ot wp A J O q else false := rfl
        rw [e] at hf
        obtain ⟨h9, h10⟩ := cf hf
        by_cases hSq : S = q
        · subst hSq
          have hi : Nat.mod (Nat.div I (Nat.pow 65536 S)) 65536 = i S := by
            rw [h1]
            exact dig_get 65536 (by norm_num) 128 i (fun q => lt_of_le_of_lt (h3 q) ht) S (by omega)
          have ho : Nat.mod (Nat.div Ot (Nat.pow 65536 S)) 65536 = o S := by
            rw [h2]
            exact dig_get 65536 (by norm_num) 128 o (fun q => lt_of_le_of_lt (h4 q) ht) S (by omega)
          rw [hi, ho] at h9
          by_cases h11 : Nat.ble (Nat.add tw (i S)) (Nat.add (wtS S wp) (o S)) = true
          · exact Nat.le_of_ble_eq_true h11
          · rw [Bool.not_eq_true] at h11
            rw [h11, cond_false] at h9
            exact absurd hGS (exj_sound hU hA J hJ S O hO h9)
        · exact ih (by omega) h10 S (by omega) hGS
    have h9 : ∑ S ∈ (Finset.range 128).filter G, (tw + i S) ≤
        ∑ S ∈ (Finset.range 128).filter G, (wtS S wp + o S) :=
      Finset.sum_le_sum fun S hS => key P le_rfl h8 S (hGP S (Finset.mem_filter.1 hS).2)
        (Finset.mem_filter.1 hS).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h9
    rw [mul_comm]; omega

end flow

open Classical in
theorem wtS_eq (S : Nat) (wp : List (Nat × Nat)) (R : Nat → Prop)
    (h : ∀ i ∈ wp.map Prod.fst, (S.testBit i = true ↔ R i)) : wtS S wp = (selo 1 R wp).2 := by
  induction wp with
  | nil => rfl
  | cons x l ih =>
    have e : wtS S (x :: l) = bif Nat.beq (Nat.land S (Nat.pow 2 x.1)) 0 then wtS S l else
      Nat.add (Nat.mul 2 x.2) (wtS S l) := rfl
    have e2 : Nat.land S (Nat.pow 2 x.1) = S &&& 2 ^ x.1 := rfl
    have h1 := h x.1 (by simp)
    have h2 := ih fun j hj => h j (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hj)
    rw [e, bq, e2]
    by_cases h3 : R x.1
    · have h4 : ¬ S &&& 2 ^ x.1 = 0 := by rw [land_pow, h1.2 h3]; simp
      simp only [h4, decide_false, cond_false, selo, h3, if_true, h2]
      change 2 * x.2 + _ = _; ring
    · have h4 : S &&& 2 ^ x.1 = 0 := by
        rw [land_pow]; by_contra h5; exact h3 (h1.1 (by simpa using h5))
      simp only [h4, decide_true, cond_true, selo, h3, if_false, h2]

/-- a family that contains the images of the masks `A` has an abundant point -/
theorem fc_sound {V : Type} [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V) (k : Nat) (hk : k ≤ 7)
    (hinj : ∀ i < k, ∀ j < k, e i = e j → i = j) (wp : List (Nat × Nat))
    (hwp : ∀ i ∈ wp.map Prod.fst, i < k) (h0 : 0 < suw wp) (A : List Nat) (hAk : ∀ g ∈ A, g < 2 ^ k)
    (hA : ∀ g ∈ A, img e g ∈ F) (t : FT) (h : fck (suw wp) (2 ^ k) wp A t [] [] = true) :
    ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  classical
  refine final_pt F e wp h0 ?_
  rw [← selo_sum F 1 e wp]
  set U : Finset V := (Finset.range k).image e with hUd
  have mU : ∀ x, x ∈ U ↔ ∃ i < k, e i = x := fun x => by simp [hUd]
  have hk128 : 2 ^ k ≤ 128 := by
    calc 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hk
      _ = 128 := by norm_num
  have tb : ∀ S < 2 ^ k, ∀ i, S.testBit i = true → i < k := by
    intro S hS i hi
    by_contra h1
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt h1)))] at hi
    exact absurd hi (by simp)
  have hfib : ∀ Y ∈ (Generated F).image (· \ U),
      suw wp * ((Generated F).filter fun X => X \ U = Y).card ≤
        ∑ X ∈ (Generated F).filter (fun X => X \ U = Y), (selo 1 (fun i => e i ∈ X) wp).2 := by
    intro Y hY
    obtain ⟨X0, _, hX0Y⟩ := Finset.mem_image.1 hY
    have hYU : ∀ x ∈ Y, x ∉ U := fun x hx => by
      rw [← hX0Y] at hx; exact (Finset.mem_sdiff.1 hx).2
    set G : Nat → Prop := fun S => S < 2 ^ k ∧ img e S ∪ Y ∈ Generated F with hG
    have img_or : ∀ a b, img e (a ||| b) = img e a ∪ img e b := by
      intro a b; ext x
      simp only [Finset.mem_union, mem_img, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ⟨i, h1 | h1, h2⟩
        · exact Or.inl ⟨i, h1, h2⟩
        · exact Or.inr ⟨i, h1, h2⟩
      · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
        · exact ⟨i, Or.inl h1, h2⟩
        · exact ⟨i, Or.inr h1, h2⟩
    have gU : ∀ X X', X ∈ Generated F → X' ∈ Generated F → X ∪ X' ∈ Generated F := by
      intro X X' h1 h2
      rw [mem_gen] at *
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨B, h3, h4, h5⟩ := h1 x hx
        exact ⟨B, h3, h4.trans Finset.subset_union_left, h5⟩
      · obtain ⟨B, h3, h4, h5⟩ := h2 x hx
        exact ⟨B, h3, h4.trans Finset.subset_union_right, h5⟩
    have hmain := fck_sound (G := G) (A := A) (fun a b ha hb => ⟨Nat.or_lt_two_pow ha.1 hb.1, by
        have := gU _ _ ha.2 hb.2
        rw [img_or]
        convert this using 1
        ext x; simp only [Finset.mem_union]; tauto⟩)
      (fun g hg a ha => ⟨Nat.or_lt_two_pow ha.1 (hAk g hg), by
        have h1 : img e g ∈ Generated F := (mem_gen _ _).2 fun x hx => ⟨_, hA g hg, subset_rfl, hx⟩
        have := gU _ _ ha.2 h1
        rw [img_or]
        convert this using 1
        ext x; simp only [Finset.mem_union]; tauto⟩)
      (suw wp) (2 ^ k) hk128 (fun S hS => hS.1) wp t [] [] (by simp) (by simp) h
    have himem : ∀ S < 2 ^ k, ∀ i < k, (e i ∈ img e S ∪ Y ↔ S.testBit i = true) := by
      intro S hS i hi
      rw [Finset.mem_union, mem_img]
      constructor
      · rintro (⟨j, h1, h2⟩ | h1)
        · rwa [hinj j (tb S hS j h1) i hi h2] at h1
        · exact absurd ((mU _).2 ⟨i, hi, rfl⟩) (hYU _ h1)
      · intro h1; exact Or.inl ⟨i, h1, rfl⟩
    have hinjS : Set.InjOn (fun S => img e S ∪ Y) (((Finset.range 128).filter G : Finset Nat) : Set Nat) := by
      intro S hS S' hS' hSS
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hS)).2.1
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hS')).2.1
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < k
      · rw [Bool.eq_iff_iff, ← himem S h1 i hi, ← himem S' h2 i hi]
        simp only at hSS
        rw [hSS]
      · have h3 : S.testBit i = false := by
          by_contra h3; exact hi (tb S h1 i (by simpa using h3))
        have h4 : S'.testBit i = false := by
          by_contra h3; exact hi (tb S' h2 i (by simpa using h3))
        rw [h3, h4]
    have himg : ((Finset.range 128).filter G).image (fun S => img e S ∪ Y) =
        (Generated F).filter fun X => X \ U = Y := by
      ext X
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨S, ⟨_, h1, h2⟩, rfl⟩
        refine ⟨h2, ?_⟩
        ext x
        rw [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h3 | h3, h4⟩
          · obtain ⟨i, h5, rfl⟩ := (mem_img _ _ _).1 h3
            exact absurd ((mU _).2 ⟨i, tb S h1 i h5, rfl⟩) h4
          · exact h3
        · intro h3; exact ⟨Or.inr h3, hYU x h3⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨S, hS, hSb⟩ : ∃ S < 2 ^ k, ∀ i < k, (S.testBit i = true ↔ e i ∈ X) := by
          clear * -
          induction k with
          | zero => exact ⟨0, by norm_num, by simp⟩
          | succ k ih =>
            obtain ⟨S, h1, h2⟩ := ih
            by_cases h : e k ∈ X
            · refine ⟨S ||| 2 ^ k, Nat.or_lt_two_pow (h1.trans (by have : 0 < 2 ^ k := Nat.two_pow_pos k; rw [pow_succ]; omega))
                (by have : 0 < 2 ^ k := Nat.two_pow_pos k; rw [pow_succ]; omega), ?_⟩
              intro i hi
              rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
              by_cases hik : i = k
              · subst hik; simp [h]
              · rw [h2 i (by omega)]
                constructor
                · rintro (h3 | h3)
                  · exact h3
                  · omega
                · exact Or.inl
            · refine ⟨S, h1.trans (by have : 0 < 2 ^ k := Nat.two_pow_pos k; rw [pow_succ]; omega), ?_⟩
              intro i hi
              by_cases hik : i = k
              · subst hik
                rw [Nat.testBit_lt_two_pow h1]; simp [h]
              · exact h2 i (by omega)
        have hX : img e S ∪ Y = X := by
          ext x
          rw [Finset.mem_union, mem_img, ← h2, Finset.mem_sdiff]
          constructor
          · rintro (⟨i, h3, rfl⟩ | h3)
            · exact (hSb i (tb S hS i h3)).1 h3
            · exact h3.1
          · intro h3
            by_cases h4 : x ∈ U
            · obtain ⟨i, hi, rfl⟩ := (mU x).1 h4
              exact Or.inl ⟨i, (hSb i hi).2 h3, rfl⟩
            · exact Or.inr ⟨h3, h4⟩
        exact ⟨S, ⟨by omega, hS, by rw [hX]; exact h1⟩, hX⟩
    have e9 : @Finset.filter ℕ G (fun a => Classical.propDecidable (G a)) (Finset.range 128) =
        (Finset.range 128).filter G := by ext S; simp only [Finset.mem_filter]
    rw [e9] at hmain
    rw [← himg, Finset.card_image_of_injOn hinjS, Finset.sum_image hinjS]
    refine hmain.trans (Finset.sum_le_sum fun S hS => le_of_eq ?_)
    have h1 := (Finset.mem_filter.1 hS).2.1
    exact wtS_eq S wp _ fun i hi => (himem S h1 i (hwp i hi)).symm
  have hmap : ∀ X ∈ Generated F, X \ U ∈ (Generated F).image (· \ U) :=
    fun X hX => Finset.mem_image_of_mem _ hX
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to hmap]
  exact Finset.sum_le_sum hfib

/-! ### the instruction machine -/

/-- generators (index `4*pos+type`) that contain point `i` -/
def tcB (i : Nat) : Nat := Nat.shiftRight (Nat.shiftLeft 65003 (Nat.mul 4 i)) 12

/-- mask of a generator with the points `≥ n+3` moved down by `n` (`n = 0`: nothing moved) -/
def gmW (n j : Nat) : Nat :=
  bif Nat.beq n 0 then gmB j else
  frc (gmB j) fun x => Nat.lor (Nat.mod x (Nat.pow 2 (Nat.add n 3)))
    (Nat.shiftLeft (Nat.shiftRight x (Nat.add n 3)) 3)

def fo1 (M x : Nat) : Nat := Nat.lor (Nat.mod x (Nat.pow 2 M)) (Nat.shiftRight x M)

/-- shift of a set of generator indices by `r` positions, folded for a cycle of length `n` -/
def rt (n r x : Nat) : Nat :=
  bif Nat.beq n 0 then Nat.shiftLeft x (Nat.mul 4 r) else
  frc (Nat.mul 4 n) fun M => frc (Nat.shiftLeft x (Nat.mul 4 r)) fun y => frc (fo1 M y) (fo1 M)

theorem ty_cases (P : Nat → Prop) (j : Nat) (h0 : j % 4 = 0 → P 11) (h1 : j % 4 = 1 → P 13)
    (h2 : j % 4 = 2 → P 7) (h3 : j % 4 = 3 → P 15) : P (ty (j % 4)) := by
  have : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases h with h | h | h | h
  · rw [h]; exact h0 h
  · rw [h]; exact h1 h
  · rw [h]; exact h2 h
  · rw [h]; exact h3 h

theorem gmB_tb (j i : Nat) : (gmB j).testBit i = true ↔ j / 4 ≤ i ∧ (ty (j % 4)).testBit (i - j / 4) = true := by
  have : gmB j = ty (j % 4) <<< (j / 4) := rfl
  rw [this, Nat.testBit_shiftLeft]; simp

theorem ty_lt16 (k : Nat) : ty k < 2 ^ 4 := by
  unfold ty
  cases Nat.beq k 0 <;> cases Nat.beq k 1 <;> cases Nat.beq k 2 <;> decide

theorem ty_lt (k d : Nat) (h : (ty k).testBit d = true) : d < 4 := by
  by_contra h1
  have h2 : ty k < 2 ^ d := lt_of_lt_of_le (ty_lt16 k) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt h1))
  rw [Nat.testBit_lt_two_pow h2] at h
  exact absurd h (by simp)

theorem tcB_tb (i j : Nat) : (tcB i).testBit j = true ↔ (gmB j).testBit i = true := by
  have e : tcB i = (65003 <<< (4 * i)) >>> 12 := rfl
  rw [e, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, gmB_tb]
  have hk : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hj := Nat.div_add_mod j 4
  generalize j % 4 = k at *
  generalize j / 4 = p at *
  subst hj
  by_cases h1 : p ≤ i
  · by_cases h2 : i ≤ p + 3
    · obtain ⟨d, rfl⟩ : ∃ d, i = p + d := ⟨i - p, by omega⟩
      have h3 : 4 * (p + d) ≤ 12 + (4 * p + k) := by omega
      have h4 : 12 + (4 * p + k) - 4 * (p + d) = 12 + k - 4 * d := by omega
      rw [h4]
      simp only [ge_iff_le, h3, decide_true, Bool.true_and, Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
      have hd : d < 4 := by omega
      clear h1 h2 h3 h4 e
      interval_cases d <;> interval_cases k <;> decide
    · have h3 : ¬ (4 * i ≤ 12 + (4 * p + k)) := by omega
      simp only [ge_iff_le, h3, decide_false, Bool.false_and, h1, true_and]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; have := ty_lt _ _ h; omega
  · simp only [h1, false_and, iff_false]
    intro h
    rw [Bool.and_eq_true] at h
    have h3 : 16 ≤ 12 + (4 * p + k) - 4 * i := by omega
    have h4 : (65003 : Nat) < 2 ^ (12 + (4 * p + k) - 4 * i) :=
      lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h3)
    rw [Nat.testBit_lt_two_pow h4] at h
    exact absurd h.2 (by simp)

section env
variable {V : Type} [DecidableEq V]

/-- the generator `j` seen from the coordinate system `e` -/
def gi (e : Nat → V) (j : Nat) : Finset V := img e (gmB j)

theorem gi_shift (e : Nat → V) (r j : Nat) : gi (fun i => e (r + i)) j = gi e (j + 4 * r) := by
  ext x
  have h1 : (j + 4 * r) / 4 = j / 4 + r := by omega
  have h2 : (j + 4 * r) % 4 = j % 4 := by omega
  unfold gi
  rw [mem_img, mem_img]
  simp only [gmB_tb]
  rw [h1, h2]
  constructor
  · rintro ⟨i, ⟨h3, h4⟩, rfl⟩
    exact ⟨r + i, ⟨by omega, by rw [show r + i - (j / 4 + r) = i - j / 4 by omega]; exact h4⟩, rfl⟩
  · rintro ⟨i, ⟨h3, h4⟩, rfl⟩
    exact ⟨i - r, ⟨by omega, by rw [show i - r - j / 4 = i - (j / 4 + r) by omega]; exact h4⟩,
      by congr 1; omega⟩

/-- what the machine needs to know about the family and the coordinates -/
structure Env (n L : Nat) (F : Finset (Finset V)) (e : Nat → V) : Prop where
  cov : ∀ i, 3 ≤ i → ∀ B ∈ F, e i ∈ B → ∃ j, (gmB j).testBit i = true ∧ B = gi e j
  inj : ∀ r i j, 3 ≤ i → i < 3 + L → 3 ≤ j → j < 3 + L → e (r + i) = e (r + j) → i = j
  per : n ≠ 0 → ∀ i, e (i + n) = e i
  irr : ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, B ≠ C → B ≠ D → B ≠ C ∪ D

theorem Env.shift {n L : Nat} {F : Finset (Finset V)} {e : Nat → V} (h : Env n L F e) (r : Nat) :
    Env n L F (fun i => e (r + i)) where
  cov i hi B hB hiB := by
    obtain ⟨j, h1, h2⟩ := h.cov (r + i) (by omega) B hB hiB
    rw [gmB_tb] at h1
    have h3 := ty_lt _ _ h1.2
    have h4 : 4 * r ≤ j := by omega
    refine ⟨j - 4 * r, ?_, ?_⟩
    · rw [gmB_tb]
      have h5 : (j - 4 * r) / 4 = j / 4 - r := by omega
      have h6 : (j - 4 * r) % 4 = j % 4 := by omega
      rw [h5, h6]
      exact ⟨by omega, by rw [show i - (j / 4 - r) = r + i - j / 4 by omega]; exact h1.2⟩
    · rw [gi_shift, h2]; congr 1; omega
  inj r' i j hi hi' hj hj' hij := h.inj (r + r') i j hi hi' hj hj' (by
    simpa [Nat.add_assoc] using hij)
  per hn i := by have := h.per hn (r + i); simpa [Nat.add_assoc] using this
  irr := h.irr

theorem gi_per {n L : Nat} {F : Finset (Finset V)} {e : Nat → V} (h : Env n L F e) (hn : n ≠ 0) (j : Nat) :
    gi e (j + 4 * n) = gi e j := by
  rw [← gi_shift]
  congr 1
  funext i
  rw [Nat.add_comm]; exact h.per hn i

theorem img_gmW {n L : Nat} {F : Finset (Finset V)} {e : Nat → V} (h : Env n L F e) (j : Nat) :
    img e (gmW n j) = gi e j := by
  unfold gmW gi
  rw [bq]
  by_cases hn : n = 0
  · simp only [hn, decide_true, cond_true]
  · simp only [hn, decide_false, cond_false, frc_eq]
    have e1 : ∀ i, (Nat.lor (Nat.mod (gmB j) (Nat.pow 2 (Nat.add n 3)))
        (Nat.shiftLeft (Nat.shiftRight (gmB j) (Nat.add n 3)) 3)).testBit i = true ↔
        (i < n + 3 ∧ (gmB j).testBit i = true) ∨ (3 ≤ i ∧ (gmB j).testBit (i + n) = true) := by
      intro i
      change ((gmB j % 2 ^ (n + 3)) ||| (((gmB j) >>> (n + 3)) <<< 3)).testBit i = true ↔ _
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
      refine or_congr Iff.rfl (and_congr_right fun h3 => ?_)
      rw [show n + 3 + (i - 3) = i + n by omega]
    ext x
    rw [mem_img, mem_img]
    simp only [e1]
    constructor
    · rintro ⟨i, h1 | h1, rfl⟩
      · exact ⟨i, h1.2, rfl⟩
      · exact ⟨i + n, h1.2, h.per hn i⟩
    · rintro ⟨i, h1, rfl⟩
      by_cases h2 : i < n + 3
      · exact ⟨i, Or.inl ⟨h2, h1⟩, rfl⟩
      · refine ⟨i - n, Or.inr ⟨by omega, by rw [show i - n + n = i by omega]; exact h1⟩, ?_⟩
        rw [← h.per hn, show i - n + n = i by omega]

theorem fo1_tb (M x j : Nat) : (fo1 M x).testBit j = true ↔
    (j < M ∧ x.testBit j = true) ∨ x.testBit (M + j) = true := by
  change ((x % 2 ^ M) ||| (x >>> M)).testBit j = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp

theorem rt_tb {n L : Nat} {F : Finset (Finset V)} {e : Nat → V} (h : Env n L F e) (r x : Nat) :
    (∀ j, x.testBit j = true → ∃ j', (rt n r x).testBit j' = true ∧
      gi e j' = gi (fun i => e (r + i)) j) ∧
    (∀ j', (rt n r x).testBit j' = true → ∃ j, x.testBit j = true ∧
      gi e j' = gi (fun i => e (r + i)) j) := by
  have s1 : ∀ j', (x <<< (4 * r)).testBit j' = true ↔ 4 * r ≤ j' ∧ x.testBit (j' - 4 * r) = true := by
    intro j'; rw [Nat.testBit_shiftLeft]; simp
  have a1 : ∀ j, x.testBit j = true → ∃ j', (x <<< (4 * r)).testBit j' = true ∧
      gi e j' = gi (fun i => e (r + i)) j := fun j hj =>
    ⟨j + 4 * r, (s1 _).2 ⟨by omega, by rw [Nat.add_sub_cancel]; exact hj⟩, (gi_shift e r j).symm⟩
  have b1 : ∀ j', (x <<< (4 * r)).testBit j' = true → ∃ j, x.testBit j = true ∧
      gi e j' = gi (fun i => e (r + i)) j := fun j' hj' => by
    obtain ⟨h1, h2⟩ := (s1 _).1 hj'
    exact ⟨j' - 4 * r, h2, by rw [gi_shift, show j' - 4 * r + 4 * r = j' by omega]⟩
  by_cases hn : n = 0
  · have : rt n r x = x <<< (4 * r) := by unfold rt; rw [bq]; simp only [hn, decide_true, cond_true]; rfl
    rw [this]; exact ⟨a1, b1⟩
  · have : rt n r x = fo1 (4 * n) (fo1 (4 * n) (x <<< (4 * r))) := by
      unfold rt; rw [bq]; simp only [hn, decide_false, cond_false, frc_eq]; rfl
    rw [this]
    have a2 : ∀ y j, y.testBit j = true → ∃ j', (fo1 (4 * n) y).testBit j' = true ∧ gi e j' = gi e j := by
      intro y j hj
      by_cases h1 : j < 4 * n
      · exact ⟨j, (fo1_tb _ _ _).2 (Or.inl ⟨h1, hj⟩), rfl⟩
      · refine ⟨j - 4 * n, (fo1_tb _ _ _).2 (Or.inr ?_), ?_⟩
        · rw [show 4 * n + (j - 4 * n) = j by omega]; exact hj
        · rw [← gi_per h hn, show j - 4 * n + 4 * n = j by omega]
    have b2 : ∀ y j', (fo1 (4 * n) y).testBit j' = true → ∃ j, y.testBit j = true ∧ gi e j' = gi e j := by
      intro y j' hj'
      rcases (fo1_tb _ _ _).1 hj' with h1 | h1
      · exact ⟨j', h1.2, rfl⟩
      · exact ⟨_, h1, by rw [Nat.add_comm, gi_per h hn]⟩
    constructor
    · intro j hj
      obtain ⟨j1, h1, h2⟩ := a1 j hj
      obtain ⟨j2, h3, h4⟩ := a2 _ j1 h1
      obtain ⟨j3, h5, h6⟩ := a2 _ j2 h3
      exact ⟨j3, h5, by rw [h6, h4, h2]⟩
    · intro j hj
      obtain ⟨j1, h1, h2⟩ := b2 _ j hj
      obtain ⟨j2, h3, h4⟩ := b2 _ j1 h1
      obtain ⟨j3, h5, h6⟩ := b1 _ h3
      exact ⟨j3, h5, by rw [h2, h4, h6]⟩

/-- two points of a generator that hit every generator meeting it -/
theorem two_pt (F : Finset (Finset V)) (g : Finset V) (hg : g ∈ F) (p q : V) (hp : p ∈ g) (hq : q ∈ g)
    (h : ∀ B ∈ F, ∀ x ∈ B, x ∈ g → p ∈ B ∨ q ∈ B) : ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  classical
  have key : (Generated F).card ≤ frequency F p + frequency F q := by
    unfold frequency
    set P := (Generated F).filter fun T => p ∈ T
    set Q := (Generated F).filter fun T => q ∈ T
    have h1 : ((Generated F).filter fun T => ¬ (p ∈ T ∨ q ∈ T)).card ≤ (P ∩ Q).card := by
      refine Finset.card_le_card_of_injOn (fun T => T ∪ g) ?_ ?_
      · intro T hT
        obtain ⟨hT, _⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT)
        have : T ∪ g ∈ Generated F := by
          rw [mem_gen] at hT ⊢
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · obtain ⟨B, h3, h4, h5⟩ := hT x hx
            exact ⟨B, h3, h4.trans Finset.subset_union_left, h5⟩
          · exact ⟨g, hg, Finset.subset_union_right, hx⟩
        exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨this, Finset.mem_union_right _ hp⟩,
          Finset.mem_filter.2 ⟨this, Finset.mem_union_right _ hq⟩⟩)
      · have hd : ∀ T ∈ (Generated F).filter (fun T => ¬ (p ∈ T ∨ q ∈ T)), ∀ x ∈ T, x ∉ g := by
          intro T hT x hx hxg
          obtain ⟨hT, h2⟩ := Finset.mem_filter.1 hT
          obtain ⟨B, h3, h4, h5⟩ := (mem_gen F T).1 hT x hx
          exact h2 ((h B h3 x h5 hxg).imp (fun h => h4 h) fun h => h4 h)
        intro T hT T' hT' hTT
        have a := hd T (Finset.mem_coe.1 hT)
        have b := hd T' (Finset.mem_coe.1 hT')
        ext x
        have := congrArg (x ∈ ·) hTT
        simp only [Finset.mem_union, eq_iff_iff] at this
        constructor
        · intro hx; exact (this.1 (Or.inl hx)).resolve_right (a x hx)
        · intro hx; exact (this.2 (Or.inl hx)).resolve_right (b x hx)
    have h2 : ((Generated F).filter fun T => p ∈ T ∨ q ∈ T).card = (P ∪ Q).card := by
      rw [← Finset.filter_or]
    have h3 := Finset.card_filter_add_card_filter_not (s := Generated F) (fun T => p ∈ T ∨ q ∈ T)
    have h4 := Finset.card_union_add_card_inter P Q
    omega
  by_cases h1 : frequency F p ≤ frequency F q
  · exact ⟨q, by omega⟩
  · exact ⟨p, by omega⟩

end env

/-! ### the fast checker: all points in one number, point `x` at bit `x` of every digit -/

noncomputable def pB {α : Type} (bp : List Nat) : (Nat → Nat → Nat → Nat → α) → α :=
  List.rec (motive := fun _ => (Nat → Nat → Nat → Nat → α) → α) (fun k => k 16 1 0 0)
    (fun i _ ih k => ih fun L o V N => frc (Nat.shiftLeft o L) fun o1 => frc (Nat.shiftLeft o1 L) fun o2 =>
      frc (Nat.mul 3 L) fun L' =>
      frc (Nat.lor (Nat.lor V (Nat.shiftLeft (Nat.lor V (Nat.shiftLeft V L)) L)) (Nat.shiftLeft (Nat.lor o1 o2) i)) fun V' =>
      frc (Nat.lor (Nat.lor N (Nat.shiftLeft (Nat.lor N (Nat.shiftLeft N L)) L)) (Nat.shiftLeft (Nat.lor o o1) i)) fun N' =>
      frc (Nat.lor o (Nat.lor o1 o2)) fun o' => k L' o' V' N') bp

noncomputable def pW {α : Type} (L0 o0 V0 N0 : Nat) (wp : List (Nat × Nat)) : (Nat → Nat → Nat → Nat → α) → α :=
  List.rec (motive := fun _ => (Nat → Nat → Nat → Nat → α) → α) (fun k => k L0 o0 V0 N0)
    (fun x _ ih k => ih fun L o V N => frc (Nat.shiftLeft o L) fun v =>
      frc (Nat.mul 2 L) fun L' =>
      frc (Nat.lor (Nat.lor V (Nat.shiftLeft V L)) (Nat.shiftLeft v x.1)) fun V' =>
      frc (Nat.lor (Nat.lor N (Nat.shiftLeft N L)) (Nat.shiftLeft o x.1)) fun N' =>
      frc (Nat.lor o v) fun o' => k L' o' V' N') wp

/-- where the generator of type `k` at position `p` is available; `f` folds the positions -/
noncomputable def gA (f : Nat → Nat) (o V p k : Nat) : Nat :=
  bif Nat.beq k 0 then Nat.land (Nat.land (Nat.land o (Nat.shiftRight V (f p))) (Nat.shiftRight V (f (Nat.add p 1))))
    (Nat.shiftRight V (f (Nat.add p 3))) else
  bif Nat.beq k 1 then Nat.land (Nat.land (Nat.land o (Nat.shiftRight V (f p))) (Nat.shiftRight V (f (Nat.add p 2))))
    (Nat.shiftRight V (f (Nat.add p 3))) else
  bif Nat.beq k 2 then Nat.land (Nat.land (Nat.land o (Nat.shiftRight V (f p))) (Nat.shiftRight V (f (Nat.add p 1))))
    (Nat.shiftRight V (f (Nat.add p 2))) else
  Nat.land (Nat.land (Nat.land (Nat.land o (Nat.shiftRight V (f p))) (Nat.shiftRight V (f (Nat.add p 1))))
    (Nat.shiftRight V (f (Nat.add p 2)))) (Nat.shiftRight V (f (Nat.add p 3)))

/-- marks the points of that generator -/
noncomputable def gU (f : Nat → Nat) (A p k U : Nat) : Nat :=
  bif Nat.beq k 0 then Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f p))) (Nat.shiftLeft A (f (Nat.add p 1))))
    (Nat.shiftLeft A (f (Nat.add p 3))) else
  bif Nat.beq k 1 then Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f p))) (Nat.shiftLeft A (f (Nat.add p 2))))
    (Nat.shiftLeft A (f (Nat.add p 3))) else
  bif Nat.beq k 2 then Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f p))) (Nat.shiftLeft A (f (Nat.add p 1))))
    (Nat.shiftLeft A (f (Nat.add p 2))) else
  Nat.lor (Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f p))) (Nat.shiftLeft A (f (Nat.add p 1))))
    (Nat.shiftLeft A (f (Nat.add p 2)))) (Nat.shiftLeft A (f (Nat.add p 3)))

/-- loop over the generators, the bits of `x` -/
noncomputable def lg (f : Nat → Nat) (o V : Nat) (m : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ U => U)
    (fun _ ih x U => bif Nat.beq x 0 then U else frc (Nat.log2 x) fun j => frc (Nat.div j 4) fun p =>
      frc (Nat.mod j 4) fun k => frc (gA f o V p k) fun A => frc (gU f A p k U) fun U =>
      frc (Nat.mod x (Nat.pow 2 j)) fun x => ih x U) m

/-- no generator of `G` contains a point of `x` -/
noncomputable def rg (G : Nat) (f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih x => bif Nat.beq x 0 then true else frc (Nat.log2 x) fun i =>
      bif Nat.beq (Nat.land G (tcB i)) 0 then frc (Nat.mod x (Nat.pow 2 i)) ih else false) f

noncomputable def fF (Q : Nat) (l : List Nat) (acc : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) acc (fun x _ ih => Nat.land ih (Nat.shiftRight Q x)) l

/-- copies every point `x` to `x + n` -/
def up (n V : Nat) : Nat := bif Nat.beq n 0 then V else Nat.lor V (Nat.shiftLeft V n)

/-- folds a position -/
def fd (n x : Nat) : Nat := bif Nat.ble (Nat.add n 3) x then Nat.sub x n else x

noncomputable def certN (n Lr : Nat) (wp : List (Nat × Nat)) (bp : List Nat) (G : Nat) : Bool :=
  frc (suw wp) fun tw =>
  bif Nat.beq tw 0 then false else
  bif Nat.ble 32768 (Nat.mul tw (Nat.pow 2 wp.length)) then false else
  bif asc wp 0 then bif asc (bp.map fun i => (i, 0)) 0 then
    bif (bif Nat.beq n 0 then true else Nat.ble Lr n) then bif Nat.ble Lr 13 then
    frc (orl (wp.map fun x => Nat.pow 2 x.1)) fun Wm => frc (orl (bp.map fun i => Nat.pow 2 i)) fun Bm =>
    frc (Nat.lor Wm Bm) fun R =>
    bif Nat.beq (Nat.land R (Nat.sub (Nat.pow 2 (Nat.add Lr 3)) 8)) R then
      bif Nat.beq (Nat.land Wm Bm) 0 then
      bif rg G 16 (Nat.xor 65535 (Nat.mod (up n R) 65536)) then
        pB bp fun L0 o0 V0 N0 => pW L0 o0 V0 N0 wp fun L o V N =>
        frc (lg (bif Nat.beq n 0 then fun x => x else fd n) o V 52 G 0) fun U => frc (Nat.lor N U) fun Q =>
        frc (fF Q (wp.map Prod.fst) (fF Q bp o)) fun F => rd wp L F 0 fun c a =>
        frc (Nat.mul tw c) fun c => frc (Nat.sub a c) fun d =>
        bif Nat.ble c a then Nat.beq (Nat.land d (Nat.mul 32768 o0)) 0 else false
      else false else false else false else false else false else false else false

/-- the bits of a number -/
noncomputable def bl (f : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih x => bif Nat.beq x 0 then [] else Nat.log2 x :: ih (Nat.mod x (Nat.pow 2 (Nat.log2 x)))) f

theorem bl_succ (f x : Nat) : bl (f + 1) x = if x = 0 then [] else Nat.log2 x :: bl f (x % 2 ^ Nat.log2 x) := by
  have e : bl (f + 1) x = bif Nat.beq x 0 then [] else Nat.log2 x :: bl f (x % 2 ^ Nat.log2 x) := rfl
  rw [e, bq]; by_cases h : x = 0 <;> simp [h]

theorem log2_bit (x j : Nat) (hx : x ≠ 0) : x.testBit j = true ↔
    j = Nat.log2 x ∨ (x % 2 ^ Nat.log2 x).testBit j = true := by
  have h1 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have h2 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx
  have h3 : x.testBit (Nat.log2 x) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have h4 : x / 2 ^ Nat.log2 x = 1 := by
      rw [pow_succ] at h1
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h4]
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    by_cases h5 : j = Nat.log2 x
    · exact Or.inl h5
    · refine Or.inr ⟨?_, h⟩
      by_contra h6
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
      exact absurd h (by simp)
  · rintro (h | h)
    · rw [h]; exact h3
    · exact h.2

theorem bl_mem (f x j : Nat) (hx : x < 2 ^ f) : j ∈ bl f x ↔ x.testBit j = true := by
  induction f generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this; simp [bl]
  | succ f ih =>
    rw [bl_succ]
    by_cases h : x = 0
    · simp [h]
    · rw [if_neg h, log2_bit x j h, List.mem_cons, ih]
      have h1 : Nat.log2 x < f + 1 := (Nat.log2_lt h).2 hx
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem rg_sound (G f x : Nat) (h : rg G f x = true) (hx : x < 2 ^ f) (i : Nat) (hi : x.testBit i = true) :
    G &&& tcB i = 0 := by
  induction f generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this; simp at hi
  | succ f ih =>
    have e : rg G (f + 1) x = bif Nat.beq x 0 then true else frc (Nat.log2 x) fun i =>
      bif Nat.beq (Nat.land G (tcB i)) 0 then frc (Nat.mod x (Nat.pow 2 i)) (rg G f) else false := rfl
    have hx0 : x ≠ 0 := by rintro rfl; simp at hi
    rw [e, bq] at h
    simp only [hx0, decide_false, cond_false, frc_eq] at h
    obtain ⟨h1, h2⟩ := cf h
    rw [bq, decide_eq_true_eq, la] at h1
    rcases (log2_bit x i hx0).1 hi with rfl | h3
    · exact h1
    · have h4 : Nat.log2 x < f + 1 := (Nat.log2_lt hx0).2 hx
      exact ih _ h2 (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by norm_num) (by omega))) h3

/-- `f p` of every point at its place -/
def bk (f : Pt → Nat) : List Nat → List Pt → Nat
  | i :: is, p :: l => bk f is l ||| (f p <<< i)
  | _, _ => 0

theorem bk_map (f : Pt → Nat) (g : Nat → Nat) (hg : ∀ a b s, g (a ||| b <<< s) = g a ||| g b <<< s)
    (h0 : g 0 = 0) (h : Pt → Pt) (hh : ∀ p, f (h p) = g (f p)) (is : List Nat) (l : List Pt) :
    bk f is (l.map h) = g (bk f is l) := by
  induction is generalizing l with
  | nil => simp [bk, h0]
  | cons i is ih =>
    cases l with
    | nil => simp [bk, h0]
    | cons p l => rw [List.map_cons, bk, bk, ih, hg, hh]

theorem c2_or (L a b s : Nat) : c2 L (a ||| b <<< s) = c2 L a ||| c2 L b <<< s := by
  unfold c2
  simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]
  rw [Nat.add_comm L s]
  ac_rfl

theorem c3_or (L a b s : Nat) : c3 L (a ||| b <<< s) = c3 L a ||| c3 L b <<< s := by
  unfold c3
  simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]
  rw [Nat.add_comm L s, show s + L + L = s + (L + L) by omega, show L + L + s = s + (L + L) by omega]
  ac_rfl

theorem c2_0 (L : Nat) : c2 L 0 = 0 := by simp [c2]
theorem c3_0 (L : Nat) : c3 L 0 = 0 := by simp [c3]

theorem pB_eq (bp : List Nat) : ∃ L o l, (∀ (α : Type) (k : Nat → Nat → List Pt → α), eB bp k = k L o l) ∧
    ∀ (α : Type) (k : Nat → Nat → Nat → Nat → α), pB bp k = k L o (bk Pt.v bp l) (bk Pt.n bp l) := by
  induction bp with
  | nil => exact ⟨16, 1, [], fun _ _ => rfl, fun _ _ => rfl⟩
  | cons i bp ih =>
    obtain ⟨L, o, l, h1, h2⟩ := ih
    refine ⟨3 * L, o ||| (o <<< L ||| (o <<< L) <<< L), ⟨2 ^ i, o <<< L ||| (o <<< L) <<< L, o ||| o <<< L⟩ ::
      l.map fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩, fun α k => ?_, fun α k => ?_⟩
    · change eB bp (fun L o l => cp3 L l fun l =>
        frc (Nat.mul 3 L) fun L' => frc (Nat.shiftLeft o L) fun o1 => frc (Nat.shiftLeft o1 L) fun o2 =>
        frc (Nat.pow 2 i) fun b => frc (Nat.lor o1 o2) fun v => frc (Nat.lor o o1) fun n =>
        frc (Nat.lor o v) fun o' => k L' o' (⟨b, v, n⟩ :: l)) = _
      rw [h1, cp3_eq]
      simp only [frc_eq]; rfl
    · rw [bk, bk, bk_map Pt.v (c3 L) (c3_or L) (c3_0 L) (fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩) (fun _ => rfl),
        bk_map Pt.n (c3 L) (c3_or L) (c3_0 L) (fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩) (fun _ => rfl)]
      change pB bp (fun L o V N => frc (Nat.shiftLeft o L) fun o1 => frc (Nat.shiftLeft o1 L) fun o2 =>
        frc (Nat.mul 3 L) fun L' =>
        frc (Nat.lor (Nat.lor V (Nat.shiftLeft (Nat.lor V (Nat.shiftLeft V L)) L)) (Nat.shiftLeft (Nat.lor o1 o2) i)) fun V' =>
        frc (Nat.lor (Nat.lor N (Nat.shiftLeft (Nat.lor N (Nat.shiftLeft N L)) L)) (Nat.shiftLeft (Nat.lor o o1) i)) fun N' =>
        frc (Nat.lor o (Nat.lor o1 o2)) fun o' => k L' o' V' N') = _
      rw [h2]
      simp only [frc_eq]; rfl

theorem pW_eq (L0 o0 : Nat) (bp : List Nat) (l0 : List Pt) (wp : List (Nat × Nat)) : ∃ L o l,
    (∀ (α : Type) (k : Nat → Nat → List Pt → α), eW L0 o0 l0 wp k = k L o l) ∧
    ∀ (α : Type) (k : Nat → Nat → Nat → Nat → α), pW L0 o0 (bk Pt.v bp l0) (bk Pt.n bp l0) wp k =
      k L o (bk Pt.v (wp.map Prod.fst ++ bp) l) (bk Pt.n (wp.map Prod.fst ++ bp) l) := by
  induction wp with
  | nil => exact ⟨L0, o0, l0, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons x wp ih =>
    obtain ⟨L, o, l, h1, h2⟩ := ih
    refine ⟨2 * L, o ||| o <<< L, ⟨2 ^ x.1, o <<< L, o⟩ ::
      l.map fun a => ⟨a.b, c2 L a.v, c2 L a.n⟩, fun α k => ?_, fun α k => ?_⟩
    · change eW L0 o0 l0 wp (fun L o l => cp2 L l fun l =>
        frc (Nat.mul 2 L) fun L' => frc (Nat.shiftLeft o L) fun v =>
        frc (Nat.pow 2 x.1) fun b =>
        frc (Nat.lor o v) fun o' => k L' o' (⟨b, v, o⟩ :: l)) = _
      rw [h1, cp2_eq]
      simp only [frc_eq]; rfl
    · rw [List.map_cons, List.cons_append, bk, bk,
        bk_map Pt.v (c2 L) (c2_or L) (c2_0 L) (fun a => ⟨a.b, c2 L a.v, c2 L a.n⟩) (fun _ => rfl),
        bk_map Pt.n (c2 L) (c2_or L) (c2_0 L) (fun a => ⟨a.b, c2 L a.v, c2 L a.n⟩) (fun _ => rfl)]
      change pW L0 o0 _ _ wp (fun L o V N => frc (Nat.shiftLeft o L) fun v =>
        frc (Nat.mul 2 L) fun L' =>
        frc (Nat.lor (Nat.lor V (Nat.shiftLeft V L)) (Nat.shiftLeft v x.1)) fun V' =>
        frc (Nat.lor (Nat.lor N (Nat.shiftLeft N L)) (Nat.shiftLeft o x.1)) fun N' =>
        frc (Nat.lor o v) fun o' => k L' o' V' N') = _
      rw [h2]
      simp only [frc_eq]; rfl

/-- only the places `0, 16, 32, ...` -/
def Dv (v : Nat) : Prop := ∀ t, v.testBit t = true → 16 ∣ t

theorem Dv.or {a b : Nat} (ha : Dv a) (hb : Dv b) : Dv (a ||| b) := by
  intro t ht
  rw [Nat.testBit_or, Bool.or_eq_true] at ht
  exact ht.elim (ha t) (hb t)

theorem Dv.sh {a L : Nat} (ha : Dv a) (hL : 16 ∣ L) : Dv (a <<< L) := by
  intro t ht
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
  have := ha _ ht.2
  omega

theorem blk (v i j t : Nat) (hv : Dv v) (hi : i < 16) (hj : j < 16) (ht : 16 ∣ t) :
    (v <<< j).testBit (i + t) = true ↔ j = i ∧ v.testBit t = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := hv _ h2
    have h4 : j = i := by omega
    subst h4
    rw [Nat.add_sub_cancel_left] at h2
    exact ⟨rfl, h2⟩
  · rintro ⟨rfl, h⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, h⟩

theorem bk_out (f : Pt → Nat) (is : List Nat) (l : List Pt) (hl : ∀ p ∈ l, Dv (f p)) (his : ∀ i ∈ is, i < 16)
    (i t : Nat) (hi16 : i < 16) (ht : 16 ∣ t) (hi : i ∉ is) : (bk f is l).testBit (i + t) = false := by
  induction is generalizing l with
  | nil => simp [bk]
  | cons j is ih =>
    cases l with
    | nil => simp [bk]
    | cons p l =>
      rw [List.mem_cons, not_or] at hi
      rw [bk, Nat.testBit_or, ih l (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        (fun i hi => his i (List.mem_cons_of_mem _ hi)) hi.2, Bool.false_or]
      by_contra h
      rw [Bool.not_eq_false, blk _ _ _ _ (hl p List.mem_cons_self) hi16 (his j List.mem_cons_self) ht] at h
      exact hi.1 h.1.symm

/-- reading the places gives the values at the digit -/
theorem bk_ev (is : List Nat) (l : List Pt) (hb : List.Forall₂ (fun i (p : Pt) => p.b = 2 ^ i) is l)
    (hn : is.Nodup) (hl : ∀ p ∈ l, Dv p.v ∧ Dv p.n) (his : ∀ i ∈ is, i < 16) (t : Nat) (ht : 16 ∣ t) :
    Ev t (fun i => (bk Pt.v is l).testBit (i + t) = true) (fun i => (bk Pt.n is l).testBit (i + t) = true)
      is l := by
  induction hb with
  | nil => exact List.Forall₂.nil
  | @cons i p is l h1 h2 ih =>
    rw [List.nodup_cons] at hn
    have hl' : ∀ p ∈ l, Dv p.v ∧ Dv p.n := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have his' : ∀ i ∈ is, i < 16 := fun i hi => his i (List.mem_cons_of_mem _ hi)
    have hi := his i List.mem_cons_self
    have a1 := bk_out Pt.v is l (fun p hp => (hl' p hp).1) his' i t hi ht hn.1
    have a2 := bk_out Pt.n is l (fun p hp => (hl' p hp).2) his' i t hi ht hn.1
    have b := hl p List.mem_cons_self
    refine List.Forall₂.cons ⟨h1, ?_, ?_⟩ ((ih hn.2 hl' his').congr fun j hj => ?_)
    · beta_reduce
      rw [bk, Nat.testBit_or, a1, Bool.false_or, blk _ _ _ _ b.1 hi hi ht]; simp
    · beta_reduce
      rw [bk, Nat.testBit_or, a2, Bool.false_or, blk _ _ _ _ b.2 hi hi ht]; simp
    · have hij : i ≠ j := fun h => hn.1 (h ▸ hj)
      rw [bk, bk, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, blk _ _ _ _ b.1 (his' j hj) hi ht,
        blk _ _ _ _ b.2 (his' j hj) hi ht]
      simp [hij]

theorem q4 (k : Nat) (P : Nat → Prop) : (∃ d < 4, (ty k).testBit d = true ∧ P d) ↔
    ((ty k).testBit 0 = true ∧ P 0) ∨ ((ty k).testBit 1 = true ∧ P 1) ∨ ((ty k).testBit 2 = true ∧ P 2) ∨
      ((ty k).testBit 3 = true ∧ P 3) := by
  constructor
  · rintro ⟨d, hd, h⟩
    interval_cases d
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩, ⟨3, by norm_num, h⟩]

theorem t1 : (ty 0).testBit 0 = true ∧ (ty 0).testBit 1 = true ∧ (ty 0).testBit 2 = false ∧ (ty 0).testBit 3 = true := by decide
theorem t2 : (ty 1).testBit 0 = true ∧ (ty 1).testBit 1 = false ∧ (ty 1).testBit 2 = true ∧ (ty 1).testBit 3 = true := by decide
theorem t3 : (ty 2).testBit 0 = true ∧ (ty 2).testBit 1 = true ∧ (ty 2).testBit 2 = true ∧ (ty 2).testBit 3 = false := by decide
theorem t4 : (ty 3).testBit 0 = true ∧ (ty 3).testBit 1 = true ∧ (ty 3).testBit 2 = true ∧ (ty 3).testBit 3 = true := by decide

theorem gA_tb (f : Nat → Nat) (o V p k t : Nat) (hk : k < 4) : (gA f o V p k).testBit t = true ↔
    o.testBit t = true ∧ ∀ d < 4, (ty k).testBit d = true → V.testBit (f (p + d) + t) = true := by
  have s : ∀ (a b c : Nat), (Nat.land a (Nat.shiftRight V b)).testBit c = (a.testBit c && V.testBit (b + c)) := by
    intro a b c; rw [la, sr, Nat.testBit_and, Nat.testBit_shiftRight]
  have q : (∀ d < 4, (ty k).testBit d = true → V.testBit (f (p + d) + t) = true) ↔
      ((ty k).testBit 0 = true → V.testBit (f p + t) = true) ∧
      ((ty k).testBit 1 = true → V.testBit (f (p.add 1) + t) = true) ∧
      ((ty k).testBit 2 = true → V.testBit (f (p.add 2) + t) = true) ∧
      ((ty k).testBit 3 = true → V.testBit (f (p.add 3) + t) = true) := by
    constructor
    · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
    · rintro ⟨h0, h1, h2, h3⟩ d hd
      interval_cases d <;> assumption
  rw [q]
  interval_cases k
  · change (Nat.land (Nat.land (Nat.land o _) _) _).testBit t = true ↔ _
    simp only [s, t1, Bool.and_eq_true]; simp [and_assoc]
  · change (Nat.land (Nat.land (Nat.land o _) _) _).testBit t = true ↔ _
    simp only [s, t2, Bool.and_eq_true]; simp [and_assoc]
  · change (Nat.land (Nat.land (Nat.land o _) _) _).testBit t = true ↔ _
    simp only [s, t3, Bool.and_eq_true]; simp [and_assoc]
  · change (Nat.land (Nat.land (Nat.land (Nat.land o _) _) _) _).testBit t = true ↔ _
    simp only [s, t4, Bool.and_eq_true]; simp [and_assoc]

theorem gU_tb (f : Nat → Nat) (A p k U i t : Nat) (hk : k < 4) (hA : Dv A) (hi : i < 16) (hf : ∀ d < 4, f (p + d) < 16)
    (ht : 16 ∣ t) : (gU f A p k U).testBit (i + t) = true ↔
    U.testBit (i + t) = true ∨ ((∃ d < 4, (ty k).testBit d = true ∧ f (p + d) = i) ∧ A.testBit t = true) := by
  have s : ∀ (a d : Nat), d < 4 → ((Nat.lor a (Nat.shiftLeft A (f (Nat.add p d)))).testBit (i + t) = true ↔
      a.testBit (i + t) = true ∨ (f (p + d) = i ∧ A.testBit t = true)) := by
    intro a d hd
    rw [lo, sl, Nat.testBit_or, Bool.or_eq_true]
    exact or_congr Iff.rfl (blk A i _ t hA hi (hf d hd) ht)
  have s0 := fun a => s a 0 (by norm_num)
  have s1 := fun a => s a 1 (by norm_num)
  have s2 := fun a => s a 2 (by norm_num)
  have s3 := fun a => s a 3 (by norm_num)
  rw [q4]
  interval_cases k
  · change (Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f (Nat.add p 0)))) _) _).testBit _ = true ↔ _
    rw [s3, s1, s0]; simp only [t1]; cases A.testBit t <;> simp [or_assoc]
  · change (Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f (Nat.add p 0)))) _) _).testBit _ = true ↔ _
    rw [s3, s2, s0]; simp only [t2]; cases A.testBit t <;> simp [or_assoc]
  · change (Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f (Nat.add p 0)))) _) _).testBit _ = true ↔ _
    rw [s2, s1, s0]; simp only [t3]; cases A.testBit t <;> simp [or_assoc]
  · change (Nat.lor (Nat.lor (Nat.lor (Nat.lor U (Nat.shiftLeft A (f (Nat.add p 0)))) _) _) _).testBit _ = true ↔ _
    rw [s3, s2, s1, s0]; simp only [t4]; cases A.testBit t <;> simp [or_assoc]

/-- where generator `j` is available -/
noncomputable def Av (f : Nat → Nat) (o V j : Nat) : Nat := gA f o V (j / 4) (j % 4)

/-- `i` is a point of generator `j` -/
def Pj (f : Nat → Nat) (j i : Nat) : Prop := ∃ d < 4, (ty (j % 4)).testBit d = true ∧ f (j / 4 + d) = i

theorem Av_tb (f : Nat → Nat) (o V j t : Nat) : (Av f o V j).testBit t = true ↔
    o.testBit t = true ∧ ∀ i, Pj f j i → V.testBit (i + t) = true := by
  refine (gA_tb f o V (j / 4) (j % 4) t (Nat.mod_lt _ (by norm_num))).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro h i ⟨d, hd, h1, rfl⟩; exact h d hd h1
  · intro h d hd h1; exact h _ ⟨d, hd, h1, rfl⟩

theorem lg_tb (f : Nat → Nat) (o V : Nat) (ho : Dv o) (m x U i t : Nat) (hf : ∀ j ∈ bl m x, ∀ d < 4, f (j / 4 + d) < 16)
    (hi : i < 16) (ht : 16 ∣ t) : (lg f o V m x U).testBit (i + t) = true ↔ U.testBit (i + t) = true ∨
      ∃ j ∈ bl m x, Pj f j i ∧ (Av f o V j).testBit t = true := by
  induction m generalizing x U with
  | zero => simp [lg, bl]
  | succ m ih =>
    have e : lg f o V (m + 1) x U = bif Nat.beq x 0 then U else frc (Nat.log2 x) fun j => frc (Nat.div j 4) fun p =>
      frc (Nat.mod j 4) fun k => frc (gA f o V p k) fun A => frc (gU f A p k U) fun U =>
      frc (Nat.mod x (Nat.pow 2 j)) fun x => lg f o V m x U := rfl
    rw [e, bl_succ, bq]
    rw [bl_succ] at hf
    by_cases h : x = 0
    · simp [h]
    · rw [if_neg h] at hf
      simp only [h, decide_false, cond_false, frc_eq, if_false]
      change (lg f o V m (x % 2 ^ Nat.log2 x) (gU f (Av f o V (Nat.log2 x)) (Nat.log2 x / 4) (Nat.log2 x % 4) U)).testBit _ = true ↔ _
      rw [ih _ _ (fun j hj => hf j (List.mem_cons_of_mem _ hj)), gU_tb f _ _ _ _ _ _ (Nat.mod_lt _ (by norm_num))
        (fun t ht => ho t ((Av_tb f o V _ t).1 ht).1) hi (hf _ List.mem_cons_self) ht, List.exists_mem_cons_iff, or_assoc]
      rfl

theorem fF_tb (Q : Nat) (l : List Nat) (acc t : Nat) : (fF Q l acc).testBit t = true ↔
    acc.testBit t = true ∧ ∀ i ∈ l, Q.testBit (i + t) = true := by
  induction l with
  | nil => simp [fF]
  | cons x l ih =>
    have e : fF Q (x :: l) acc = Nat.land (fF Q l acc) (Nat.shiftRight Q x) := rfl
    rw [e, la, sr, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, ih, List.forall_mem_cons]
    tauto

theorem up_tb (n V x : Nat) : (up n V).testBit x = true ↔
    V.testBit x = true ∨ (n ≠ 0 ∧ n ≤ x ∧ V.testBit (x - n) = true) := by
  unfold up
  rw [bq]
  by_cases h : n = 0
  · simp [h]
  · simp only [h, decide_false, cond_false]
    change (V ||| V <<< n).testBit _ = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    simp [h]

theorem gmW_tb (n j i : Nat) : (gmW n j).testBit i = true ↔ (n = 0 ∧ (gmB j).testBit i = true) ∨
    (n ≠ 0 ∧ ((i < n + 3 ∧ (gmB j).testBit i = true) ∨ (3 ≤ i ∧ (gmB j).testBit (i + n) = true))) := by
  unfold gmW
  rw [bq]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, decide_false, cond_false, frc_eq]
    change ((gmB j % 2 ^ (n + 3)) ||| (((gmB j) >>> (n + 3)) <<< 3)).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    by_cases h3 : 3 ≤ i
    · rw [show n + 3 + (i - 3) = i + n by omega]; simp [hn]
    · simp [h3, hn]

theorem fd_eq (n x : Nat) : fd n x = if n + 3 ≤ x then x - n else x := by
  unfold fd
  by_cases h : n + 3 ≤ x
  · have : Nat.ble (Nat.add n 3) x = true := Nat.ble_eq_true_of_le h
    rw [this, cond_true, if_pos h]; rfl
  · have : Nat.ble (Nat.add n 3) x = false := by
      by_contra h1; rw [Bool.not_eq_false] at h1; exact h (Nat.le_of_ble_eq_true h1)
    rw [this, cond_false, if_neg h]

theorem Pj_gmW (n j i : Nat) : Pj (fd n) j i ↔ (gmW n j).testBit i = true := by
  have g : ∀ x, (gmB j).testBit x = true ↔ ∃ d < 4, (ty (j % 4)).testBit d = true ∧ j / 4 + d = x := by
    intro x
    rw [gmB_tb]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ty_lt _ _ h2, h2, by omega⟩
    · rintro ⟨d, _, h2, rfl⟩; exact ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩
  rw [gmW_tb]
  unfold Pj
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    have h3 := (g (j / 4 + d)).2 ⟨d, hd, h1, rfl⟩
    rw [fd_eq] at h2
    by_cases hn : n = 0
    · subst hn
      left
      have : i = j / 4 + d := by split_ifs at h2 <;> omega
      rw [this]; exact ⟨rfl, h3⟩
    · right
      refine ⟨hn, ?_⟩
      by_cases h4 : n + 3 ≤ j / 4 + d
      · rw [if_pos h4] at h2
        right
        rw [show i + n = j / 4 + d by omega]; exact ⟨by omega, h3⟩
      · rw [if_neg h4] at h2
        left
        rw [← h2]; exact ⟨by omega, h3⟩
  · rintro (⟨hn, h1⟩ | ⟨hn, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩)
    · obtain ⟨d, hd, h2, h3⟩ := (g i).1 h1
      refine ⟨d, hd, h2, ?_⟩
      rw [fd_eq]; split_ifs <;> omega
    · obtain ⟨d, hd, h2, h3⟩ := (g i).1 h1
      refine ⟨d, hd, h2, ?_⟩
      rw [fd_eq]; split_ifs <;> omega
    · obtain ⟨d, hd, h2, h3⟩ := (g _).1 h1
      refine ⟨d, hd, h2, ?_⟩
      rw [fd_eq]; split_ifs <;> omega

theorem ff_eq (n : Nat) : (bif Nat.beq n 0 then fun x => x else fd n) = fd n := by
  rw [bq]
  by_cases hn : n = 0
  · subst hn
    funext x
    simp only [decide_true, cond_true]
    rw [fd_eq]; split_ifs <;> omega
  · simp [hn]

theorem Dv1 : Dv 1 := by
  intro t ht
  rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at ht
  omega

theorem eB_len (bp : List Nat) : ∃ L o l, (∀ (α : Type) (k : Nat → Nat → List Pt → α), eB bp k = k L o l) ∧
    16 ∣ L ∧ Dv o ∧ (∀ p ∈ l, Dv p.v ∧ Dv p.n) ∧ List.Forall₂ (fun i (p : Pt) => p.b = 2 ^ i) bp l := by
  induction bp with
  | nil => exact ⟨16, 1, [], fun _ _ => rfl, ⟨1, rfl⟩, Dv1, by simp, List.Forall₂.nil⟩
  | cons i bp ih =>
    obtain ⟨L, o, l, h1, h2, h4, h5, h3⟩ := ih
    refine ⟨3 * L, o ||| (o <<< L ||| (o <<< L) <<< L), ⟨2 ^ i, o <<< L ||| (o <<< L) <<< L, o ||| o <<< L⟩ ::
      l.map fun a => ⟨a.b, c3 L a.v, c3 L a.n⟩, fun α k => ?_, Dvd.dvd.mul_left h2 3,
      h4.or ((h4.sh h2).or ((h4.sh h2).sh h2)), ?_, ?_⟩
    · change eB bp (fun L o l => cp3 L l fun l =>
        frc (Nat.mul 3 L) fun L' => frc (Nat.shiftLeft o L) fun o1 => frc (Nat.shiftLeft o1 L) fun o2 =>
        frc (Nat.pow 2 i) fun b => frc (Nat.lor o1 o2) fun v => frc (Nat.lor o o1) fun n =>
        frc (Nat.lor o v) fun o' => k L' o' (⟨b, v, n⟩ :: l)) = _
      rw [h1, cp3_eq]
      simp only [frc_eq]; rfl
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨(h4.sh h2).or ((h4.sh h2).sh h2), h4.or (h4.sh h2)⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        have := h5 a ha
        exact ⟨this.1.or ((this.1.or (this.1.sh h2)).sh h2), this.2.or ((this.2.or (this.2.sh h2)).sh h2)⟩
    · exact List.Forall₂.cons rfl (List.forall₂_map_right_iff.2 h3)

theorem eW_len (L0 o0 : Nat) (l0 : List Pt) (bp : List Nat) (d1 : 16 ∣ L0) (d2 : Dv o0) (d3 : ∀ p ∈ l0, Dv p.v ∧ Dv p.n) (h0 : List.Forall₂ (fun i (p : Pt) => p.b = 2 ^ i) bp l0)
    (wp : List (Nat × Nat)) : ∃ L o l, (∀ (α : Type) (k : Nat → Nat → List Pt → α), eW L0 o0 l0 wp k = k L o l) ∧
    16 ∣ L ∧ Dv o ∧ (∀ p ∈ l, Dv p.v ∧ Dv p.n) ∧ List.Forall₂ (fun i (p : Pt) => p.b = 2 ^ i) (wp.map Prod.fst ++ bp) l := by
  induction wp with
  | nil => exact ⟨L0, o0, l0, fun _ _ => rfl, d1, d2, d3, h0⟩
  | cons x wp ih =>
    obtain ⟨L, o, l, h1, h3, h4, h5, h2⟩ := ih
    refine ⟨2 * L, o ||| o <<< L, ⟨2 ^ x.1, o <<< L, o⟩ ::
      l.map fun a => ⟨a.b, c2 L a.v, c2 L a.n⟩, fun α k => ?_, Dvd.dvd.mul_left h3 2,
      h4.or (h4.sh h3), ?_, ?_⟩
    · change eW L0 o0 l0 wp (fun L o l => cp2 L l fun l =>
        frc (Nat.mul 2 L) fun L' => frc (Nat.shiftLeft o L) fun v =>
        frc (Nat.pow 2 x.1) fun b =>
        frc (Nat.lor o v) fun o' => k L' o' (⟨b, v, o⟩ :: l)) = _
      rw [h1, cp2_eq]
      simp only [frc_eq]; rfl
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h4.sh h3, h4⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        have := h5 a ha
        exact ⟨this.1.or (this.1.sh h3), this.2.or (this.2.sh h3)⟩
    · exact List.Forall₂.cons rfl (List.forall₂_map_right_iff.2 h2)

theorem uq {A : Type} {L o L' o' : Nat} {l l' : List A} {E : (Nat → Nat → List A → Nat × Nat × List A) → Nat × Nat × List A}
    (h : ∀ k, E k = k L o l) (h' : ∀ k, E k = k L' o' l') : L = L' ∧ o = o' ∧ l = l' := by
  have := (h fun a b c => (a, b, c)).symm.trans (h' fun a b c => (a, b, c))
  simpa [Prod.ext_iff] using this

theorem subs_of (K : Nat) (l : List Nat) (h : ∀ g ∈ l, g &&& K = g) : subs K l = true := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have e : subs K (g :: l) = bif Nat.beq (Nat.land g K) g then subs K l else false := rfl
    rw [e, bq, la, h g List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]; simp

theorem Kw_tb (L i : Nat) : (Nat.sub (Nat.pow 2 (Nat.add L 3)) 8).testBit i = true ↔ 3 ≤ i ∧ i < 3 + L := by
  have e : Nat.sub (Nat.pow 2 (Nat.add L 3)) 8 = (2 ^ L - 1) <<< 3 := by
    change 2 ^ (L + 3) - 8 = _
    rw [Nat.shiftLeft_eq, pow_add, Nat.sub_mul]
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem certN_sound (n Lr : Nat) (wp : List (Nat × Nat)) (bp : List Nat) (G : Nat) (hG : G < 2 ^ 52)
    (h : certN n Lr wp bp G = true) :
    certOK (Nat.sub (Nat.pow 2 (Nat.add Lr 3)) 8) (gmW n) wp bp (bl 52 G) = true := by
  unfold certN at h
  rw [frc_eq] at h
  have hh := cnf h
  clear h
  obtain ⟨h1, h⟩ := hh
  have hh := cnf h
  clear h
  obtain ⟨h2, h⟩ := hh
  have hh := cf h
  clear h
  obtain ⟨h3, h⟩ := hh
  have hh := cf h
  clear h
  obtain ⟨h3', h⟩ := hh
  have hh := cf h
  clear h
  obtain ⟨hnL, h⟩ := hh
  have hh := cf h
  clear h
  obtain ⟨hL13, h⟩ := hh
  rw [frc_eq, frc_eq, frc_eq] at h
  have hh := cf h
  clear h
  obtain ⟨h4, h⟩ := hh
  have hh := cf h
  clear h
  obtain ⟨h6, h⟩ := hh
  have hh := cf h
  clear h
  obtain ⟨h5, h⟩ := hh
  have hnd := (asc_sound _ _ h3).1
  have hnd' : bp.Nodup := by
    have := (asc_sound _ _ h3').1
    rwa [List.map_map, show (Prod.fst ∘ fun i : Nat => (i, 0)) = id from rfl, List.map_id] at this
  have hnL' : n ≠ 0 → Lr ≤ n := by
    intro hn
    rw [bq] at hnL
    simp only [hn, decide_false, cond_false] at hnL
    exact Nat.le_of_ble_eq_true hnL
  set is := wp.map Prod.fst ++ bp with his
  set Rr := Nat.lor (orl (wp.map fun x => Nat.pow 2 x.1)) (orl (bp.map fun i => Nat.pow 2 i)) with hRr
  have hWm : ∀ i, (orl (wp.map fun x => Nat.pow 2 x.1)).testBit i = true ↔ i ∈ wp.map Prod.fst := by
    intro i
    have : (wp.map fun x => Nat.pow 2 x.1) = (wp.map Prod.fst).map fun x => Nat.pow 2 x := by
      rw [List.map_map]; rfl
    rw [this, orl_tb]
  have hR : ∀ i, Rr.testBit i = true ↔ i ∈ is := by
    intro i
    rw [hRr, lo, Nat.testBit_or, Bool.or_eq_true, hWm, orl_tb, his, List.mem_append]
  have h4' := h4
  rw [bq, la, decide_eq_true_eq] at h4'
  have hK : ∀ i ∈ is, 3 ≤ i ∧ i < 3 + Lr := fun i hi => (Kw_tb Lr i).1 ((land_sub _ _).1 h4' i ((hR i).2 hi))
  have hnodup : is.Nodup := by
    rw [his, List.nodup_append]
    refine ⟨hnd, hnd', fun a ha b hb hab => ?_⟩
    subst hab
    rw [bq, la, decide_eq_true_eq] at h6
    have := congrArg (fun x => x.testBit a) h6
    simp only [Nat.testBit_and, (hWm a).2 ha, (orl_tb bp a).2 hb] at this
    simp at this
  -- the region
  have hbl : ∀ j, j ∈ bl 52 G ↔ G.testBit j = true := fun j => bl_mem 52 G j hG
  have hreg : ∀ j ∈ bl 52 G, ∀ x, (gmB j).testBit x = true → x ∈ is ∨ (n ≠ 0 ∧ n ≤ x ∧ x - n ∈ is) := by
    intro j hj x hx
    have hj' := (hbl j).1 hj
    have hj52 : j < 52 := by
      by_contra h8
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt h8)))] at hj'
      exact absurd hj' (by simp)
    have hx16 : x < 16 := by
      have h8 := (gmB_tb j x).1 hx
      have h9 := ty_lt _ _ h8.2
      omega
    by_contra hcon
    have h8 : (up n Rr).testBit x = false := by
      by_contra h9
      rw [Bool.not_eq_false] at h9
      rw [up_tb, hR, hR] at h9
      exact hcon h9
    have h9 : (Nat.xor 65535 (Nat.mod (up n Rr) 65536)).testBit x = true := by
      change (65535 ^^^ (up n Rr % 2 ^ 16)).testBit x = true
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, h8, show (65535 : Nat) = 2 ^ 16 - 1 by norm_num,
        Nat.testBit_two_pow_sub_one]
      simp [hx16]
    have h10 := rg_sound G 16 _ h5 (by
      change (65535 ^^^ (up n Rr % 2 ^ 16)) < 2 ^ 16
      exact Nat.xor_lt_two_pow (by norm_num) (Nat.mod_lt _ (by norm_num))) x h9
    have h11 := congrArg (fun z => z.testBit j) h10
    simp only [Nat.testBit_and, hj', (tcB_tb x j).2 hx, Nat.zero_testBit] at h11
    exact absurd h11 (by simp)
  have hsub : subs Rr ((bl 52 G).map (gmW n)) = true := by
    apply subs_of
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    rw [land_sub]
    intro i hi
    rw [hR]
    rcases (gmW_tb n j i).1 hi with ⟨hn, h8⟩ | ⟨hn, ⟨h7, h8⟩ | ⟨h7, h8⟩⟩
    · exact (hreg j hj i h8).resolve_right fun h9 => h9.1 hn
    · refine (hreg j hj i h8).resolve_right fun h9 => ?_
      have := (hK _ h9.2.2).1
      omega
    · rcases hreg j hj _ h8 with h9 | h9
      · have h10 := (hK _ h9).2
        have := hnL' hn
        omega
      · have := h9.2.2
        rwa [Nat.add_sub_cancel] at this
  -- the vectors
  have his16 : ∀ i ∈ is, i < 16 := fun i hi => by
    have := (hK i hi).2
    have := Nat.le_of_ble_eq_true hL13
    omega
  obtain ⟨m, o0, l0, e1, e2, e3, e4⟩ := eB_eq bp
  obtain ⟨o, l, e5, e6, e7, e8⟩ := eW_eq (16 * m) o0 l0 wp ⟨m, rfl⟩ e2 fun t ht => (e3 t).1 ht
  obtain ⟨_, _, _, f1, f2, f6, f7, f3⟩ := eB_len bp
  obtain ⟨rfl, rfl, rfl⟩ := uq (e1 _) (f1 _)
  obtain ⟨_, _, _, f4, _, f9, f10, f5⟩ := eW_len (16 * m) o0 l0 bp f2 f6 f7 f3 wp
  obtain ⟨rfl, rfl, rfl⟩ := uq (e5 _) (f4 _)
  obtain ⟨_, _, _, g1, g2⟩ := pB_eq bp
  obtain ⟨rfl, rfl, rfl⟩ := uq (e1 _) (g1 _)
  obtain ⟨_, _, _, g3, g4⟩ := pW_eq (16 * m) o0 bp l0 wp
  obtain ⟨rfl, rfl, rfl⟩ := uq (e5 _) (g3 _)
  rw [g2, g4, frc_eq, frc_eq, frc_eq, ff_eq] at h
  rw [← his] at h f5
  set V := bk Pt.v is l with hV
  set N := bk Pt.n is l with hN
  set r := ((bl 52 G).map (gmW n)).map fun g => (g, av g l o) with hr
  have hf16 : ∀ j ∈ bl 52 G, ∀ d < 4, fd n (j / 4 + d) < 16 := by
    intro j hj d hd
    have hj' := (hbl j).1 hj
    have hj52 : j < 52 := by
      by_contra h8
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hG (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt h8)))] at hj'
      exact absurd hj' (by simp)
    rw [fd_eq]; split_ifs <;> omega
  have hF : fF (Nat.lor N (lg (fd n) o V 52 G 0)) (wp.map Prod.fst)
      (fF (Nat.lor N (lg (fd n) o V 52 G 0)) bp o) = fv r l o := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Bool.eq_iff_iff, fF_tb, fF_tb]
    by_cases hot : o.testBit t = true
    swap
    · exact ⟨fun h8 => absurd h8.1.1 hot, fun h8 => absurd (fv_sub _ _ _ _ h8) hot⟩
    have ht := f9 t hot
    have hE := bk_ev is l f5 hnodup f10 his16 t ht
    rw [← hV, ← hN] at hE
    rw [fv_tb hE, and_assoc]
    refine and_congr_right fun _ => ?_
    have hgi : ∀ j ∈ bl 52 G, ∀ i, (gmW n j).testBit i = true → i ∈ is := fun j hj i hi =>
      (hR i).1 ((land_sub _ _).1 (subs_sound _ _ hsub _ (List.mem_map_of_mem hj)) i hi)
    have hAv : ∀ j ∈ bl 52 G, (Av (fd n) o V j).testBit t = true ↔ (av (gmW n j) l o).testBit t = true := by
      intro j hj
      rw [Av_tb, av_tb hE]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h8 i _ hg; exact h8 i ((Pj_gmW n j i).2 hg)
      · intro h8 i hg; have := (Pj_gmW n j i).1 hg; exact h8 i (hgi j hj i this) this
    have hQ : ∀ i ∈ is, (Nat.lor N (lg (fd n) o V 52 G 0)).testBit (i + t) = true ↔
        N.testBit (i + t) = true ∨ ∃ x ∈ r, x.1.testBit i = true ∧ x.2.testBit t = true := by
      intro i hi
      rw [lo, Nat.testBit_or, Bool.or_eq_true, lg_tb (fd n) o V f9 52 G 0 i t hf16 (his16 i hi) ht]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨j, hj, h8, h9⟩
        exact ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, hj, rfl⟩, rfl⟩, (Pj_gmW n j i).1 h8, (hAv j hj).1 h9⟩
      · rintro ⟨x, hx, h8, h9⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
        exact ⟨j, hj, (Pj_gmW n j i).2 h8, (hAv j hj).2 h9⟩
    rw [← List.forall_mem_append, List.forall_mem_append]
    constructor
    · rintro ⟨h8, h9⟩ i hi
      refine (hQ i hi).1 ?_
      rcases List.mem_append.1 (his ▸ hi) with h10 | h10
      · exact h9 i h10
      · exact h8 i h10
    · intro h8
      exact ⟨fun i hi => (hQ i (his ▸ List.mem_append_right _ hi)).2 (h8 i (his ▸ List.mem_append_right _ hi)),
        fun i hi => (hQ i (his ▸ List.mem_append_left _ hi)).2 (h8 i (his ▸ List.mem_append_left _ hi))⟩
  rw [hF] at h
  unfold certOK
  rw [frc_eq, h1, h2, h3, fn_eq, frc_eq, frc_eq, frc_eq, h4, h6, hsub, e1, e5, avs_eq]
  simp only [cond_true, cond_false]
  rw [← hr]
  exact h

/-! ### tables -/

/-- the common shape of a table statement: `T` = generators touching the window, `G` = those present -/
def CV (n L T G : Nat) : Prop := ∀ (V : Type) [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V),
  Env n L F e → (∀ j, G.testBit j = true → gi e j ∈ F) →
  (∀ j, T.testBit j = true → gi e j ∈ F → ∃ j', G.testBit j' = true ∧ gi e j = gi e j') →
  ∃ x, (Generated F).card ≤ 2 * frequency F x

def Kw (L : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.add L 3)) 8

/-- entry `T + 2^64 G` of the certificate code -/
noncomputable def ent (x : Nat) : Nat := prs x 0 fun wp _ js =>
  Nat.add (orl (wp.map fun p => tcB p.1)) (Nat.mul (Nat.pow 2 64) js)

noncomputable def ckt (n L x : Nat) : Bool :=
  prs x false fun wp bp js =>
    bif Nat.ble (Nat.pow 2 64) (orl (wp.map fun p => tcB p.1)) then false else
      certN n L wp bp js

noncomputable def ckh (n L : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => bif ckt n L x then ih else false) l

/-- all entries of a chunk in one number -/
noncomputable def pk (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (ent x) (Nat.mul (Nat.pow 2 128) ih)) l

theorem digs_eq (f x : Nat) : ∃ l, ∀ (α : Type) (k : List Nat → α), digs f x k = k l := by
  induction f generalizing x with
  | zero => exact ⟨[], fun _ _ => rfl⟩
  | succ f ih =>
    have e : ∀ (α : Type) (k : List Nat → α), digs (f + 1) x k = bif Nat.beq x 0 then k [] else
      frc (Nat.mod x 16) fun d => frc (Nat.div x 16) fun y => digs f y fun l => k (d :: l) := fun _ _ => rfl
    by_cases h : Nat.beq x 0 = true
    · exact ⟨[], fun α k => by rw [e, h, cond_true]⟩
    · rw [Bool.not_eq_true] at h
      obtain ⟨l, hl⟩ := ih (Nat.div x 16)
      exact ⟨Nat.mod x 16 :: l, fun α k => by rw [e, h, cond_false, frc_eq, frc_eq, hl]⟩

theorem prs_eq (x : Nat) : (∃ wp bp, ∀ (α : Type) (d : α) k, prs x d k = k wp bp (Nat.mod x (Nat.pow 2 52))) ∨
    ∀ (α : Type) (d : α) k, prs x d k = d := by
  obtain ⟨l, h2⟩ := digs_eq 32 (Nat.div x (Nat.pow 2 52))
  match l, h2 with
  | [], h2 => right; intro α d k; unfold prs; rw [frc_eq, h2]
  | [_], h2 => right; intro α d k; unfold prs; rw [frc_eq, h2]
  | nW :: nB :: l, h2 =>
    left
    exact ⟨_, _, fun α d k => by unfold prs; rw [frc_eq, h2]⟩

theorem orl_tb' (l : List Nat) (i : Nat) : (orl l).testBit i = true ↔ ∃ a ∈ l, a.testBit i = true := by
  induction l with
  | nil => simp [orl]
  | cons a l ih =>
    have e : orl (a :: l) = a ||| orl l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, List.exists_mem_cons_iff]

theorem ckt_sound (n L x : Nat) (h : ckt n L x = true) :
    ent x < 2 ^ 128 ∧ CV n L (ent x % 2 ^ 64) (ent x / 2 ^ 64) := by
  obtain ⟨wp, bp, hp⟩ := (prs_eq x).resolve_right fun h1 => by
    unfold ckt at h; rw [h1] at h; exact absurd h (by simp)
  have h1' : ent x = orl (wp.map fun p => tcB p.1) + 2 ^ 64 * (x % 2 ^ 52) := by
    unfold ent; rw [hp]; rfl
  unfold ckt at h
  rw [hp] at h
  obtain ⟨h2, h''⟩ := cnf h
  clear h
  set T := orl (wp.map fun p => tcB p.1) with hT
  have hG52 : x % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have h := certN_sound n L wp bp (x % 2 ^ 52) hG52 h''
  have hbl := fun j => bl_mem 52 (x % 2 ^ 52) j hG52
  clear h''
  set G := x % 2 ^ 52 with hG
  have hT64 : ∀ {T : Nat}, Nat.ble (Nat.pow 2 64) T = false → T < 2 ^ 64 := by
    intro T h2
    by_contra h3
    have : Nat.ble (Nat.pow 2 64) T = true := Nat.ble_eq_true_of_le (Nat.le_of_not_lt h3)
    rw [this] at h2; exact absurd h2 (by simp)
  replace h2 := hT64 h2
  have h3 : G < 2 ^ 64 := lt_of_lt_of_le hG52 (by norm_num)
  have e1 : ent x % 2 ^ 64 = T := by rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have e2 : ent x / 2 ^ 64 = G := by
    rw [h1', Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h2, zero_add]
  refine ⟨by rw [h1']; omega, ?_⟩
  rw [e1, e2]
  intro V _ F e hE hGF hTG
  obtain ⟨_, _, hK, _, _⟩ := cert_core _ _ _ _ _ h
  refine cert_sound F e (Kw L) ?_ (gmW n) wp bp (bl 52 G) h ?_ ?_
  · intro i j hi hj hij
    replace hi := (Kw_tb L i).1 hi
    replace hj := (Kw_tb L j).1 hj
    exact hE.inj 0 i j hi.1 hi.2 hj.1 hj.2 (by simpa using hij)
  · intro j hj
    rw [img_gmW hE]
    exact hGF j ((hbl j).1 hj)
  · intro i hi B hB hiB
    have hi3 := (Kw_tb L i).1 (hK i (List.mem_append_left _ hi))
    obtain ⟨j, h3, rfl⟩ := hE.cov i hi3.1 B hB hiB
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    obtain ⟨j', h4, h5⟩ := hTG j ((orl_tb' _ _).2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, (tcB_tb _ _).2 h3⟩) hB
    exact ⟨j', (hbl j').2 h4, by rw [img_gmW hE]; exact h5⟩

/-- all entries of a chunk are good -/
def CK (n L : Nat) (y : Nat) : Prop := ∀ m < 64, CV n L (y / 2 ^ (128 * m) % 2 ^ 64) (y / 2 ^ (128 * m) % 2 ^ 128 / 2 ^ 64)

theorem ckh_sound (n L : Nat) (l : List Nat) (h : ckh n L l = true) :
    ∀ m < l.length, CV n L (pk l / 2 ^ (128 * m) % 2 ^ 64) (pk l / 2 ^ (128 * m) % 2 ^ 128 / 2 ^ 64) := by
  induction l with
  | nil => intro m hm; simp at hm
  | cons x l ih =>
    have e : ckh n L (x :: l) = bif ckt n L x then ckh n L l else false := rfl
    have e1 : pk (x :: l) = ent x + 2 ^ 128 * pk l := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := cf h
    obtain ⟨h3, h4⟩ := ckt_sound _ _ _ h1
    intro m hm
    cases m with
    | zero =>
      have e2 : pk (x :: l) % 2 ^ 128 = ent x := by rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      have e3 : pk (x :: l) % 2 ^ 64 = ent x % 2 ^ 64 := by
        rw [← e2, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num : 64 ≤ 128))]
      rw [Nat.mul_zero, pow_zero, Nat.div_one, e2, e3]
      exact h4
    | succ m =>
      have := ih h2 m (by simpa using hm)
      have e2 : pk (x :: l) / 2 ^ (128 * (m + 1)) = pk l / 2 ^ (128 * m) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, pow_add, ← Nat.div_div_eq_div_mul, e1,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h3, zero_add]
      rwa [e2]

theorem CK_of (n L : Nat) (l : List Nat) (hl : l.length = 64) (h : ckh n L l = true) : CK n L (pk l) :=
  fun m hm => ckh_sound n L l h m (by omega)

/-! ### the five configurations -/

/-- `⟨points, weights, masks, tree⟩` -/
structure Cfg where
  k : Nat
  wp : List (Nat × Nat)
  A : List Nat
  t : FT

noncomputable def Cfg.ok (c : Cfg) : Bool :=
  bif Nat.ble c.k 7 then bif c.wp.all (fun p => Nat.blt p.1 c.k) then bif Nat.blt 0 (suw c.wp) then
  bif c.A.all (fun g => Nat.blt g (Nat.pow 2 c.k)) then fck (suw c.wp) (Nat.pow 2 c.k) c.wp c.A c.t [] []
  else false else false else false else false

theorem Cfg.sound {V : Type} [DecidableEq V] (c : Cfg) (h : c.ok = true) (F : Finset (Finset V)) (e : Nat → V)
    (hinj : ∀ i < c.k, ∀ j < c.k, e i = e j → i = j) (hA : ∀ g ∈ c.A, img e g ∈ F) :
    ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  obtain ⟨h1, h⟩ := cf h
  obtain ⟨h2, h⟩ := cf h
  obtain ⟨h3, h⟩ := cf h
  obtain ⟨h4, h⟩ := cf h
  rw [List.all_eq_true] at h2 h4
  refine fc_sound F e c.k (Nat.le_of_ble_eq_true h1) hinj c.wp ?_ (by simpa [Nat.blt_eq] using h3) c.A
    (fun g hg => by simpa [Nat.blt_eq] using h4 g hg) hA c.t h
  intro i hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  simpa [Nat.blt_eq] using h2 p hp

/-- relabelling of a mask -/
def mp : List Nat → Nat → Nat
  | [], _ => 0
  | p :: pm, m => bif Nat.beq (Nat.mod m 2) 0 then mp pm (Nat.div m 2) else
      Nat.lor (Nat.pow 2 p) (mp pm (Nat.div m 2))

theorem mp_tb (pm : List Nat) (m i : Nat) : (mp pm m).testBit i = true ↔
    ∃ d < pm.length, m.testBit d = true ∧ pm.getD d 0 = i := by
  induction pm generalizing m with
  | nil => simp [mp]
  | cons p pm ih =>
    have h2 : ∀ d, (m / 2).testBit d = m.testBit (d + 1) := fun d => (Nat.testBit_succ m d).symm
    have h3 : (∃ d < (p :: pm).length, m.testBit d = true ∧ (p :: pm).getD d 0 = i) ↔
        (m.testBit 0 = true ∧ p = i) ∨ ∃ d < pm.length, (m / 2).testBit d = true ∧ pm.getD d 0 = i := by
      constructor
      · rintro ⟨d, h4, h5, h6⟩
        cases d with
        | zero => exact Or.inl ⟨h5, by simpa using h6⟩
        | succ d => exact Or.inr ⟨d, by simpa using h4, by rw [h2]; exact h5, by simpa using h6⟩
      · rintro (⟨h4, h5⟩ | ⟨d, h4, h5, h6⟩)
        · exact ⟨0, by simp, h4, by simpa using h5⟩
        · exact ⟨d + 1, by simpa using h4, by rw [← h2]; exact h5, by simpa using h6⟩
    rw [h3, ← ih]
    have e : mp (p :: pm) m = bif Nat.beq (Nat.mod m 2) 0 then mp pm (Nat.div m 2) else
      Nat.lor (Nat.pow 2 p) (mp pm (Nat.div m 2)) := rfl
    have e3 : Nat.div m 2 = m / 2 := rfl
    have e4 : Nat.mod m 2 = m % 2 := rfl
    rw [e, bq, e3, e4]
    by_cases h : m % 2 = 0
    · have : m.testBit 0 = false := by rw [Nat.testBit_zero]; simp [h]
      simp [h, this]
    · have : m.testBit 0 = true := by rw [Nat.testBit_zero]; simp; omega
      simp only [h, decide_false, cond_false, this, true_and]
      change (2 ^ p ||| mp pm (m / 2)).testBit i = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]

/-! ### generators that cannot be present -/

/-- `j` is impossible (or gives the theorem) next to `a` and `b` -/
def DV (n L j a b : Nat) : Prop := ∀ (V : Type) [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V),
  Env n L F e → gi e a ∈ F → gi e b ∈ F → gi e j ∈ F → ∃ x, (Generated F).card ≤ 2 * frequency F x

noncomputable def ckU (n L j a b : Nat) : Bool :=
  frc (gmW n j) fun mj => frc (gmW n a) fun ma => frc (gmW n b) fun mb =>
  bif subs (Kw L) [mj, ma, mb] then bif Nat.beq mj ma then false else bif Nat.beq mj mb then false else
    bif Nat.beq ma mb then false else
    bif Nat.beq mj (Nat.lor ma mb) then true else Nat.beq ma (Nat.lor mj mb) else false

theorem img_inj {n L : Nat} {V : Type} [DecidableEq V] {F : Finset (Finset V)} {e : Nat → V} (h : Env n L F e)
    {m m' : Nat} (hm : m &&& Kw L = m) (hm' : m' &&& Kw L = m') (hh : img e m = img e m') : m = m' := by
  rw [land_sub] at hm hm'
  have key : ∀ {m m' : Nat}, (∀ i, m.testBit i = true → (Kw L).testBit i = true) →
      (∀ i, m'.testBit i = true → (Kw L).testBit i = true) → img e m = img e m' →
      ∀ i, m.testBit i = true → m'.testBit i = true := by
    intro m m' hm hm' hh i hi
    have : e i ∈ img e m' := by rw [← hh]; exact (mem_img _ _ _).2 ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hij⟩ := (mem_img _ _ _).1 this
    have h1 := (Kw_tb L i).1 (hm i hi)
    have h2 := (Kw_tb L j).1 (hm' j hj)
    have := h.inj 0 j i h2.1 h2.2 h1.1 h1.2 (by simpa using hij)
    rwa [this] at hj
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]
  exact ⟨key hm hm' hh i, key hm' hm hh.symm i⟩

theorem img_lor {V : Type} [DecidableEq V] (e : Nat → V) (a b : Nat) :
    img e (Nat.lor a b) = img e a ∪ img e b := by
  ext x
  simp only [Finset.mem_union, mem_img, lo, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ⟨i, h1 | h1, h2⟩
    · exact Or.inl ⟨i, h1, h2⟩
    · exact Or.inr ⟨i, h1, h2⟩
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · exact ⟨i, Or.inl h1, h2⟩
    · exact ⟨i, Or.inr h1, h2⟩

theorem ckU_sound (n L j a b : Nat) (h : ckU n L j a b = true) : DV n L j a b := by
  intro V _ F e hE ha hb hj
  unfold ckU at h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨h1, h⟩ := cf h
  obtain ⟨h2, h⟩ := cnf h
  obtain ⟨h3, h⟩ := cnf h
  obtain ⟨h4, h⟩ := cnf h
  rw [bq, decide_eq_false_iff_not] at h2 h3 h4
  have hK := subs_sound _ _ h1
  have kj := hK (gmW n j) (by simp)
  have ka := hK (gmW n a) (by simp)
  have kb := hK (gmW n b) (by simp)
  rw [← img_gmW hE] at ha hb hj
  exfalso
  by_cases h5 : gmW n j = Nat.lor (gmW n a) (gmW n b)
  · exact hE.irr _ hj _ ha _ hb (fun h => h2 (img_inj hE kj ka h)) (fun h => h3 (img_inj hE kj kb h))
      (by conv_lhs => rw [h5]
          exact img_lor e _ _)
  · rw [bq, bq] at h
    simp only [h5, decide_false, cond_false, decide_eq_true_eq] at h
    exact hE.irr _ ha _ hj _ hb (fun h => h2 (img_inj hE ka kj h).symm) (fun h => h4 (img_inj hE ka kb h))
      (by conv_lhs => rw [h]
          exact img_lor e _ _)

/-- the relabelled configuration `c` sits inside the three generators -/
noncomputable def ckV (n L : Nat) (c : Cfg) (pm : List Nat) (j a b : Nat) : Bool :=
  frc (gmW n j) fun mj => frc (gmW n a) fun ma => frc (gmW n b) fun mb =>
  bif Nat.beq pm.length c.k then bif decide pm.Nodup then
  bif pm.all (fun p => Nat.beq (Nat.land (Kw L) (Nat.pow 2 p)) (Nat.pow 2 p)) then
  c.A.all fun g => frc (mp pm g) fun m => bif Nat.beq m mj then true else bif Nat.beq m ma then true else Nat.beq m mb
  else false else false else false

theorem ckV_sound (n L : Nat) (c : Cfg) (hc : c.ok = true) (pm : List Nat) (j a b : Nat)
    (h : ckV n L c pm j a b = true) : DV n L j a b := by
  intro V _ F e hE ha hb hj
  unfold ckV at h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨h1, h⟩ := cf h
  obtain ⟨h2, h⟩ := cf h
  obtain ⟨h3, h⟩ := cf h
  rw [bq, decide_eq_true_eq] at h1
  rw [decide_eq_true_eq] at h2
  rw [List.all_eq_true] at h3 h
  rw [← img_gmW hE] at ha hb hj
  have hw : ∀ d < pm.length, 3 ≤ pm.getD d 0 ∧ pm.getD d 0 < 3 + L := by
    intro d hd
    have h4 := h3 (pm.getD d 0) (by rw [List.getD_eq_getElem _ _ hd]; exact List.getElem_mem hd)
    rw [bq, decide_eq_true_eq] at h4
    have h5 : (Nat.land (Kw L) (Nat.pow 2 (pm.getD d 0))).testBit (pm.getD d 0) = true := by
      rw [h4]; exact Nat.testBit_two_pow_self
    rw [la, Nat.testBit_and, Bool.and_eq_true] at h5
    exact (Kw_tb L _).1 h5.1
  refine c.sound hc F (fun d => e (pm.getD d 0)) ?_ ?_
  · intro d hd d' hd' hdd
    rw [← h1] at hd hd'
    have a1 := hw d hd
    have a2 := hw d' hd'
    have := hE.inj 0 _ _ a1.1 a1.2 a2.1 a2.2 (by simpa using hdd)
    rw [List.getD_eq_getElem _ _ hd, List.getD_eq_getElem _ _ hd'] at this
    exact (List.Nodup.getElem_inj_iff h2).1 this
  · intro g hg
    have h4 := h g hg
    have hgk : ∀ d, g.testBit d = true → d < pm.length := by
      obtain ⟨_, k1⟩ := cf hc
      obtain ⟨_, k1⟩ := cf k1
      obtain ⟨_, k1⟩ := cf k1
      obtain ⟨k2, _⟩ := cf k1
      rw [List.all_eq_true] at k2
      have k3 : g < 2 ^ c.k := by simpa [Nat.blt_eq] using k2 g hg
      intro d hd
      by_contra k4
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le k3 (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hd
      exact absurd hd (by simp)
    have h5 : img (fun d => e (pm.getD d 0)) g = img e (mp pm g) := by
      ext x
      rw [mem_img, mem_img]
      simp only [mp_tb]
      constructor
      · rintro ⟨d, h6, rfl⟩; exact ⟨_, ⟨d, hgk d h6, h6, rfl⟩, rfl⟩
      · rintro ⟨i, ⟨d, _, h6, rfl⟩, rfl⟩; exact ⟨d, h6, rfl⟩
    rw [h5]
    rw [frc_eq, bq, bq, bq] at h4
    by_cases h6 : mp pm g = gmW n j
    · rw [h6]; exact hj
    · by_cases h7 : mp pm g = gmW n a
      · rw [h7]; exact ha
      · simp only [h6, h7, decide_false, cond_false, decide_eq_true_eq] at h4
        rw [h4]; exact hb

/-! ### the machine -/

/-- the state: `P` = generators present, `A` = generators absent -/
def SV (n L P A : Nat) : Prop := ∀ (V : Type) [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V),
  Env n L F e → (∀ j, P.testBit j = true → gi e j ∈ F) → (∀ j, A.testBit j = true → gi e j ∉ F) →
  ∃ x, (Generated F).card ≤ 2 * frequency F x

/-- entry of the two-point table -/
def PV (n L g O : Nat) : Prop := ∀ (V : Type) [DecidableEq V] (F : Finset (Finset V)) (e : Nat → V),
  Env n L F e → gi e g ∈ F → (∀ j, O.testBit j = true → gi e j ∉ F) →
  ∃ x, (Generated F).card ≤ 2 * frequency F x

/-- the generator `j` contains the point `p` -/
def hit (n j p : Nat) : Bool :=
  bif Nat.testBit (gmW n j) p then true else bif Nat.beq n 0 then false else
    bif Nat.ble n p then Nat.testBit (gmW n j) (Nat.sub p n) else false

theorem hit_sound {V : Type} [DecidableEq V] {n L : Nat} {F : Finset (Finset V)} {e : Nat → V} (hE : Env n L F e)
    (j p : Nat) (h : hit n j p = true) : e p ∈ gi e j := by
  rw [← img_gmW hE]
  unfold hit at h
  cases h6 : Nat.testBit (gmW n j) p with
  | true => exact (mem_img _ _ _).2 ⟨p, h6, rfl⟩
  | false =>
    rw [h6, cond_false] at h
    obtain ⟨h1, h⟩ := cnf h
    obtain ⟨h2, h⟩ := cf h
    rw [bq, decide_eq_false_iff_not] at h1
    have h3 := Nat.le_of_ble_eq_true h2
    refine (mem_img _ _ _).2 ⟨p - n, h, ?_⟩
    have := hE.per h1 (p - n)
    rwa [Nat.sub_add_cancel h3, eq_comm] at this

noncomputable def ckP (n g O p q : Nat) : Bool :=
  bif Nat.beq (Nat.div g 4) 3 then
  bif Nat.testBit (gmB g) p then bif Nat.testBit (gmB g) q then
  (List.range 28).all fun j => bif Nat.beq (Nat.land (gmB j) (gmB g)) 0 then true else
    bif Nat.testBit O j then true else bif hit n j p then true else hit n j q
  else false else false else false

theorem ckP_sound (n L g O p q : Nat) (h : ckP n g O p q = true) : PV n L g O := by
  intro V _ F e hE hg hO
  obtain ⟨h0, h⟩ := cf h
  obtain ⟨h1, h⟩ := cf h
  obtain ⟨h2, h⟩ := cf h
  rw [bq, decide_eq_true_eq] at h0
  have h0' : g / 4 = 3 := h0
  rw [List.all_eq_true] at h
  refine two_pt F (gi e g) hg (e p) (e q) ((mem_img _ _ _).2 ⟨p, h1, rfl⟩) ((mem_img _ _ _).2 ⟨q, h2, rfl⟩) ?_
  intro B hB x hxB hxg
  obtain ⟨i, hi, rfl⟩ := (mem_img _ _ _).1 hxg
  have hi2 := (gmB_tb g i).1 hi
  have hi3 := ty_lt _ _ hi2.2
  obtain ⟨j, hj, rfl⟩ := hE.cov i (by omega) B hB hxB
  have hj2 := (gmB_tb j i).1 hj
  have h3 := h j (List.mem_range.2 (by omega))
  have h4 : ¬ (gmB j &&& gmB g = 0) := by
    intro h5
    have h6 := congrArg (fun z => Nat.testBit z i) h5
    simp only [Nat.testBit_and, hj, hi, Nat.zero_testBit] at h6
    exact absurd h6 (by simp)
  rw [bq, la] at h3
  simp only [h4, decide_false, cond_false] at h3
  cases h5 : Nat.testBit O j with
  | true => exact absurd hB (hO j h5)
  | false =>
    rw [h5, cond_false] at h3
    cases h6 : hit n j p with
    | true => exact Or.inl (hit_sound hE j p h6)
    | false =>
      rw [h6, cond_false] at h3
      exact Or.inr (hit_sound hE j q h3)

/-- a packed table: every entry of width `w` satisfies `R` -/
noncomputable def tbl {α : Type} (w : Nat) (ck : α → Nat → Bool) (l : List α) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun a _ ih y => bif ck a (Nat.mod y (Nat.pow 2 w)) then frc (Nat.div y (Nat.pow 2 w)) ih else false) l

theorem tbl_sound {α : Type} (w : Nat) (ck : α → Nat → Bool) (R : Nat → Prop) (hR : ∀ a y, ck a y = true → R y)
    (l : List α) (y : Nat) (h : tbl w ck l y = true) : ∀ m < l.length, R (y / 2 ^ (w * m) % 2 ^ w) := by
  induction l generalizing y with
  | nil => intro m hm; simp at hm
  | cons a l ih =>
    have e : tbl w ck (a :: l) y = bif ck a (Nat.mod y (Nat.pow 2 w)) then
      frc (Nat.div y (Nat.pow 2 w)) (tbl w ck l) else false := rfl
    rw [e, frc_eq] at h
    obtain ⟨h1, h2⟩ := cf h
    intro m hm
    cases m with
    | zero =>
      have h3 : R (y % 2 ^ w) := hR _ _ h1
      simpa using h3
    | succ m =>
      have := ih _ h2 m (by simpa using hm)
      have e2 : Nat.div y (Nat.pow 2 w) / 2 ^ (w * m) = y / 2 ^ (w * (m + 1)) := by
        change y / 2 ^ w / 2 ^ (w * m) = _
        rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
      rwa [e2] at this

/-- side data of a dead entry: `none` = union, `some (c, pm)` = configuration with relabelling -/
noncomputable def ckD (n L : Nat) (cs : List Cfg) (a : Nat × List Nat) (y : Nat) : Bool :=
  bif Nat.beq a.1 0 then ckU n L (Nat.mod y 64) (Nat.mod (Nat.div y 64) 64) (Nat.mod (Nat.div y 4096) 64) else
  match cs[a.1 - 1]? with
  | some c => ckV n L c a.2 (Nat.mod y 64) (Nat.mod (Nat.div y 64) 64) (Nat.mod (Nat.div y 4096) 64)
  | none => false

theorem ckD_sound (n L : Nat) (cs : List Cfg) (hc : ∀ c ∈ cs, c.ok = true) (a : Nat × List Nat) (y : Nat)
    (h : ckD n L cs a y = true) : DV n L (y % 64) (y / 64 % 64) (y / 4096 % 64) := by
  unfold ckD at h
  cases h1 : Nat.beq a.1 0 with
  | true => rw [h1, cond_true] at h; exact ckU_sound _ _ _ _ _ h
  | false =>
    rw [h1, cond_false] at h
    split at h
    · rename_i c h2
      exact ckV_sound _ _ c (hc c (List.mem_of_getElem? h2)) _ _ _ _ h
    · exact absurd h (by simp)

/-- side data of a two-point entry: the two points -/
noncomputable def ckQ (n : Nat) (a : Nat × Nat) (y : Nat) : Bool := ckP n (Nat.mod y 256) (Nat.div y 256) a.1 a.2

/-- chunk `i` of a table in one number -/
def yd (Y i : Nat) : Nat := Nat.mod (Nat.shiftRight Y (Nat.mul 8192 i)) (Nat.pow 2 8192)

theorem yd_eq (Y i : Nat) : yd Y i = Y / 2 ^ (8192 * i) % 2 ^ 8192 := by
  unfold yd
  rw [sr, Nat.shiftRight_eq_div_pow]; rfl

noncomputable def bigY (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul (Nat.pow 2 8192) ih)) l

theorem yd_big (l : List Nat) (hl : ∀ a ∈ l, a < 2 ^ 8192) (i : Nat) : yd (bigY l) i ∈ l ∨ yd (bigY l) i = 0 := by
  induction l generalizing i with
  | nil =>
    right
    change yd 0 i = 0
    rw [yd_eq, Nat.zero_div, Nat.zero_mod]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    cases i with
    | zero =>
      left
      have e : yd (bigY (a :: l)) 0 = a := by
        have e2 : bigY (a :: l) = a + 2 ^ 8192 * bigY l := rfl
        rw [yd_eq, e2, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rw [e]; exact List.mem_cons_self
    | succ i =>
      have e : yd (bigY (a :: l)) (i + 1) = yd (bigY l) i := by
        have e2 : bigY (a :: l) = a + 2 ^ 8192 * bigY l := rfl
        rw [yd_eq, yd_eq, e2, Nat.mul_add, Nat.mul_one, Nat.add_comm (8192 * i), pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, zero_add]
      rw [e]
      exact (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) i).imp (fun h => List.mem_cons_of_mem _ h) id

/-- the tables of one tree -/
structure Tab where
  n : Nat
  L : Nat
  Y : Nat
  D : Nat
  dl : Nat
  P : Nat
  pl : Nat

structure Tab.Ok (t : Tab) : Prop where
  Y : ∀ i, yd t.Y i ≠ 0 → CK t.n t.L (yd t.Y i)
  D : ∀ m < t.dl, DV t.n t.L (t.D / 2 ^ (18 * m) % 2 ^ 18 % 64) (t.D / 2 ^ (18 * m) % 2 ^ 18 / 64 % 64)
    (t.D / 2 ^ (18 * m) % 2 ^ 18 / 4096 % 64)
  P : ∀ m < t.pl, PV t.n t.L (t.P / 2 ^ (64 * m) % 2 ^ 64 % 256) (t.P / 2 ^ (64 * m) % 2 ^ 64 / 256)

abbrev Kt := Nat → Nat → List (Nat × Nat) → Bool

noncomputable def pop (st : List (Nat × Nat)) (k : Kt) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x s _ => k x.1 x.2 s) st

noncomputable def stS (y P A : Nat) (st : List (Nat × Nat)) (k : Kt) : Bool :=
  frc (Nat.pow 2 y) fun b => frc (Nat.lor A b) fun A1 => frc (Nat.lor P b) fun P1 => k P1 A ((P, A1) :: st)

noncomputable def stD (t : Tab) (r c P A : Nat) (st : List (Nat × Nat)) (k : Kt) : Bool :=
  bif Nat.blt c t.dl then
    frc (Nat.mod (Nat.div t.D (Nat.pow 2 (Nat.mul 18 c))) (Nat.pow 2 18)) fun z =>
    frc (rt t.n r (Nat.lor (Nat.pow 2 (Nat.mod (Nat.div z 64) 64)) (Nat.pow 2 (Nat.mod (Nat.div z 4096) 64)))) fun m =>
    bif Nat.beq (Nat.land m P) m then
      frc (Nat.lor A (rt t.n r (Nat.pow 2 (Nat.mod z 64)))) fun A1 => k P A1 st
    else false else false

noncomputable def stP (t : Tab) (r c P A : Nat) (st : List (Nat × Nat)) (k : Kt) : Bool :=
  bif Nat.blt c t.pl then
    frc (Nat.mod (Nat.div t.P (Nat.pow 2 (Nat.mul 64 c))) (Nat.pow 2 64)) fun z =>
    frc (rt t.n r (Nat.pow 2 (Nat.mod z 256))) fun g => frc (rt t.n r (Nat.div z 256)) fun O =>
    bif Nat.beq (Nat.land g P) g then bif Nat.beq (Nat.land O A) O then pop st k else false else false else false

noncomputable def stW (t : Tab) (r c P A : Nat) (st : List (Nat × Nat)) (k : Kt) : Bool :=
  frc (yd t.Y (Nat.div c 64)) fun y => bif Nat.beq y 0 then false else
    frc (Nat.div y (Nat.pow 2 (Nat.mul 128 (Nat.mod c 64)))) fun y =>
    frc (rt t.n r (Nat.mod y (Nat.pow 2 64))) fun T =>
    frc (rt t.n r (Nat.div (Nat.mod y (Nat.pow 2 128)) (Nat.pow 2 64))) fun G =>
    bif Nat.beq (Nat.land T (Nat.lor P A)) T then bif Nat.beq (Nat.land G P) G then
      frc (Nat.land T P) fun Q => bif Nat.beq (Nat.land Q G) Q then pop st k else false else false else false

noncomputable def stp (t : Tab) (x P A : Nat) (st : List (Nat × Nat)) (k : Kt) : Bool :=
  frc (Nat.mod x 4) fun o => frc (Nat.div x 4) fun y =>
  bif Nat.beq o 0 then stS y P A st k else
  frc (Nat.mod y 64) fun r => frc (Nat.div y 64) fun c =>
  bif Nat.beq o 1 then stD t r c P A st k else
  bif Nat.beq o 2 then stP t r c P A st k else stW t r c P A st k

noncomputable def rn1 (t : Tab) (f : Nat) (k : Kt) : Nat → Kt :=
  Nat.rec (motive := fun _ => Nat → Kt) (fun _ => k)
    (fun _ ih x P A st => stp t (Nat.mod x (Nat.pow 2 20)) P A st fun P A st =>
      frc (Nat.div x (Nat.pow 2 20)) fun x => ih x P A st) f

noncomputable def rn (t : Tab) (l : List Nat) : Kt :=
  List.rec (motive := fun _ => Kt) (fun _ _ _ => false) (fun c _ ih => rn1 t 256 ih c) l

/-- everything on the stack is settled -/
def Qs (t : Tab) (P A : Nat) (st : List (Nat × Nat)) : Prop :=
  SV t.n t.L P A ∧ ∀ s ∈ st, SV t.n t.L s.1 s.2

def Kg (t : Tab) (k : Kt) : Prop := ∀ P A st, k P A st = true → Qs t P A st

theorem pop_sound {t : Tab} {k : Kt} (hk : Kg t k) (st : List (Nat × Nat)) (h : pop st k = true) :
    ∀ s ∈ st, SV t.n t.L s.1 s.2 := by
  cases st with
  | nil => intro s hs; simp at hs
  | cons a st =>
    have h1 := hk a.1 a.2 st h
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1.1
    · exact h1.2 s hs

theorem lb {a b : Nat} (h : Nat.beq (Nat.land a b) a = true) (j : Nat) (hj : a.testBit j = true) :
    b.testBit j = true := by
  rw [bq, decide_eq_true_eq, la, land_sub] at h
  exact h j hj

theorem lor_bit {a b j : Nat} : (Nat.lor a b).testBit j = true ↔ a.testBit j = true ∨ b.testBit j = true := by
  rw [lo, Nat.testBit_or, Bool.or_eq_true]

theorem p2_bit {y j : Nat} : (Nat.pow 2 y).testBit j = true ↔ y = j := by
  change (2 ^ y).testBit j = true ↔ _
  rw [Nat.testBit_two_pow, decide_eq_true_eq]

theorem stS_sound {t : Tab} {k : Kt} (hk : Kg t k) (y P A : Nat) (st : List (Nat × Nat))
    (h : stS y P A st k = true) : Qs t P A st := by
  unfold stS at h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨h1, h2⟩ := hk _ _ _ h
  refine ⟨?_, fun s hs => h2 s (List.mem_cons_of_mem _ hs)⟩
  intro V _ F e hE hP hA
  by_cases hy : gi e y ∈ F
  · refine h1 V F e hE (fun j hj => ?_) hA
    rcases lor_bit.1 hj with hj | hj
    · exact hP j hj
    · rw [← p2_bit.1 hj]; exact hy
  · refine h2 _ (List.mem_cons_self ..) V F e hE hP (fun j hj => ?_)
    rcases lor_bit.1 hj with hj | hj
    · exact hA j hj
    · rw [← p2_bit.1 hj]; exact hy

theorem stD_sound {t : Tab} (ht : t.Ok) {k : Kt} (hk : Kg t k) (r c P A : Nat) (st : List (Nat × Nat))
    (h : stD t r c P A st k = true) : Qs t P A st := by
  obtain ⟨h0, h⟩ := cf h
  rw [frc_eq, frc_eq] at h
  obtain ⟨h1, h⟩ := cf h
  rw [frc_eq] at h
  obtain ⟨h2, h3⟩ := hk _ _ _ h
  refine ⟨?_, h3⟩
  have hd := ht.D c (by simpa [Nat.blt_eq] using h0)
  intro V _ F e hE hP hA
  have key : ∀ a, (Nat.lor (Nat.pow 2 (Nat.mod (Nat.div (Nat.mod (Nat.div t.D (Nat.pow 2 (Nat.mul 18 c))) (Nat.pow 2 18)) 64) 64))
      (Nat.pow 2 (Nat.mod (Nat.div (Nat.mod (Nat.div t.D (Nat.pow 2 (Nat.mul 18 c))) (Nat.pow 2 18)) 4096) 64))).testBit a = true →
      gi (fun i => e (r + i)) a ∈ F := by
    intro a ha
    obtain ⟨j', h4, h5⟩ := (rt_tb hE r _).1 a ha
    rw [← h5]; exact hP _ (lb h1 _ h4)
  by_cases hj : gi (fun i => e (r + i)) (t.D / 2 ^ (18 * c) % 2 ^ 18 % 64) ∈ F
  · exact hd V F _ (hE.shift r) (key _ (lor_bit.2 (Or.inl (p2_bit.2 rfl)))) (key _ (lor_bit.2 (Or.inr (p2_bit.2 rfl)))) hj
  · refine h2 V F e hE hP (fun j h4 => ?_)
    rcases lor_bit.1 h4 with h4 | h4
    · exact hA j h4
    · obtain ⟨j', h5, h6⟩ := (rt_tb hE r _).2 j h4
      rw [h6, ← p2_bit.1 h5]; exact hj

theorem stP_sound {t : Tab} (ht : t.Ok) {k : Kt} (hk : Kg t k) (r c P A : Nat) (st : List (Nat × Nat))
    (h : stP t r c P A st k = true) : Qs t P A st := by
  obtain ⟨h0, h⟩ := cf h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨h1, h⟩ := cf h
  obtain ⟨h2, h⟩ := cf h
  refine ⟨?_, pop_sound hk st h⟩
  have hd := ht.P c (by simpa [Nat.blt_eq] using h0)
  intro V _ F e hE hP hA
  refine hd V F _ (hE.shift r) ?_ ?_
  · obtain ⟨j', h4, h5⟩ := (rt_tb hE r _).1 _ (p2_bit.2 rfl)
    rw [← h5]; exact hP _ (lb h1 _ h4)
  · intro j hj
    obtain ⟨j', h4, h5⟩ := (rt_tb hE r _).1 j hj
    rw [← h5]; exact hA _ (lb h2 _ h4)

theorem stW_sound {t : Tab} (ht : t.Ok) {k : Kt} (hk : Kg t k) (r c P A : Nat) (st : List (Nat × Nat))
    (h : stW t r c P A st k = true) : Qs t P A st := by
  unfold stW at h
  rw [frc_eq] at h
  obtain ⟨h0, h⟩ := cnf h
  rw [frc_eq, frc_eq, frc_eq] at h
  obtain ⟨h1, h⟩ := cf h
  obtain ⟨h2, h⟩ := cf h
  rw [frc_eq] at h
  obtain ⟨h3, h⟩ := cf h
  refine ⟨?_, pop_sound hk st h⟩
  rw [bq, decide_eq_false_iff_not] at h0
  have hd := ht.Y (Nat.div c 64) h0 (c % 64) (Nat.mod_lt _ (by norm_num))
  intro V _ F e hE hP hA
  refine hd V F _ (hE.shift r) ?_ ?_
  · intro j hj
    obtain ⟨j', h4, h5⟩ := (rt_tb hE r _).1 j hj
    rw [← h5]; exact hP _ (lb h2 _ h4)
  · intro j hj hjF
    obtain ⟨j', h4, h5⟩ := (rt_tb hE r _).1 j hj
    have h6 : P.testBit j' = true := (lor_bit.1 (lb h1 _ h4)).resolve_right
      fun h7 => hA j' h7 (by rw [h5]; exact hjF)
    have h7 := lb h3 j' (by rw [la, Nat.testBit_and, Bool.and_eq_true]; exact ⟨h4, h6⟩)
    obtain ⟨j2, h8, h9⟩ := (rt_tb hE r _).2 j' h7
    exact ⟨j2, h8, h5.symm.trans h9⟩

theorem stp_sound {t : Tab} (ht : t.Ok) {k : Kt} (hk : Kg t k) (x : Nat) : Kg t fun P A st => stp t x P A st k := by
  intro P A st h
  change stp t x P A st k = true at h
  unfold stp at h
  rw [frc_eq, frc_eq] at h
  cases h1 : Nat.beq (Nat.mod x 4) 0 with
  | true => rw [h1, cond_true] at h; exact stS_sound hk _ _ _ _ h
  | false =>
    rw [h1, cond_false, frc_eq, frc_eq] at h
    cases h2 : Nat.beq (Nat.mod x 4) 1 with
    | true => rw [h2, cond_true] at h; exact stD_sound ht hk _ _ _ _ _ h
    | false =>
      rw [h2, cond_false] at h
      cases h3 : Nat.beq (Nat.mod x 4) 2 with
      | true => rw [h3, cond_true] at h; exact stP_sound ht hk _ _ _ _ _ h
      | false => rw [h3, cond_false] at h; exact stW_sound ht hk _ _ _ _ _ h

theorem rn1_sound {t : Tab} (ht : t.Ok) {k : Kt} (hk : Kg t k) (f x : Nat) : Kg t (rn1 t f k x) := by
  induction f generalizing x with
  | zero => exact hk
  | succ f ih =>
    have e : rn1 t (f + 1) k x = fun P A st => stp t (Nat.mod x (Nat.pow 2 20)) P A st fun P A st =>
      frc (Nat.div x (Nat.pow 2 20)) fun x => rn1 t f k x P A st := rfl
    rw [e]
    refine stp_sound ht (k := fun P A st => frc (Nat.div x (Nat.pow 2 20)) fun x => rn1 t f k x P A st) ?_ _
    intro P A st h
    change frc (Nat.div x (Nat.pow 2 20)) (fun x => rn1 t f k x P A st) = true at h
    rw [frc_eq] at h
    exact ih _ P A st h

theorem rn_sound {t : Tab} (ht : t.Ok) (l : List Nat) : Kg t (rn t l) := by
  induction l with
  | nil => intro P A st h; exact absurd h (by simp [rn])
  | cons c l ih => exact rn1_sound ht ih 256 c

theorem tree_sound {t : Tab} (ht : t.Ok) (l : List Nat) (P A : Nat) (h : rn t l P A [] = true) : SV t.n t.L P A :=
  (rn_sound ht l P A [] h).1

theorem tree_sound' (n L D dl P pl : Nat) (cs : List (List Nat)) (hY : ∀ c ∈ cs, CK n L (pk c))
    (ht : (Tab.mk n L 0 D dl P pl).Ok) (l : List Nat) (Q A : Nat)
    (h : (fn (cs.map pk) fun Y => bif Y.all (fun a => Nat.blt a (Nat.pow 2 8192)) then
      frc (bigY Y) fun Y => rn (Tab.mk n L Y D dl P pl) l Q A [] else false) = true) : SV n L Q A := by
  rw [fn_eq] at h
  obtain ⟨h1, h2⟩ := cf h
  rw [frc_eq] at h2
  rw [List.all_eq_true] at h1
  refine tree_sound (t := Tab.mk n L (bigY (cs.map pk)) D dl P pl) ⟨?_, ht.D, ht.P⟩ l Q A h2
  intro i hi
  obtain ⟨c, hc, hc2⟩ := List.mem_map.1 ((yd_big (cs.map pk) (fun a ha => Nat.le_of_ble_eq_true (h1 a ha)) i).resolve_right hi)
  change CK n L (yd (bigY (cs.map pk)) i)
  rw [← hc2]; exact hY c hc

def g_triangle : Cfg where
  k := 4
  wp := [(0, 1), (1, 1), (2, 1), (3, 1)]
  A := [7, 11, 13]
  t := (.B 0
(.B 1
(.B 2
(.B 4
(.L [33664, 34176, 34433, 34690, 34692, 34568])
(.L [33664, 34176, 34433, 34690, 34696]))
(.L [33664, 34176, 34433, 34692, 34696]))
(.L [33664, 34176, 34434, 34692, 34696]))
(.L [33665, 34178, 34436, 34696]))
theorem h_triangle : g_triangle.ok = true := by decide +kernel
def g_star : Cfg where
  k := 5
  wp := [(0, 3), (1, 3), (2, 2), (3, 2), (4, 2)]
  A := [7, 11, 19]
  t := (.B 4
(.B 24
(.L [66432, 66944, 67456, 35969, 69249, 36098, 69378, 68484, 68996, 36485, 36614, 135048, 34441, 34570, 69516, 67472, 67984, 35473, 35602, 68500, 69016])
(.B 8
(.B 1
(.L [66432, 66944, 34432, 34688, 100225, 34562, 67970, 134020, 36229, 36230, 69000, 69512, 36745, 36746, 69516, 35473, 35602, 69268])
(.L [33664, 66944, 67456, 35200, 34562, 67458, 134020, 34437, 36230, 101768, 36744, 36745, 36746, 69516, 35473, 35218, 33684, 36756]))
(.B 0
(.B 1
(.B 12
(.L [66432, 66944, 34432, 34688, 100225, 34562, 67970, 134020, 36229, 36230, 36233, 36234, 69516, 35472, 102032, 36753, 35602, 69524])
(.L [66432, 66944, 67456, 67457, 35201, 35202, 68482, 68484, 68996, 36229, 36230, 34441, 34570, 35472, 102288, 36753, 35602, 69524]))
(.L [66432, 66944, 67456, 67458, 35202, 35204, 101252, 35717, 36230, 34441, 34570, 69004, 36240, 102288, 35473, 35602, 69524]))
(.L [66433, 34177, 34178, 67458, 67460, 68484, 35717, 35718, 34441, 34570, 69516, 67984, 69008, 35473, 35602, 69524]))))
(.B 8
(.B 9
(.B 16
(.L [66432, 66944, 67456, 67457, 35201, 35202, 68482, 35461, 34566, 68488, 35976, 36232, 36233, 36106, 34444, 36492, 135056, 36753, 36754, 69268, 69016])
(.L [66432, 66944, 67456, 67457, 35201, 35202, 68482, 34437, 34566, 134536, 36745, 36746, 69516, 35729, 35730, 69268, 35992, 36760]))
(.L [66432, 34176, 67456, 35712, 67458, 35202, 34437, 34566, 134536, 36746, 69516, 35216, 101264, 35985, 36114, 69524, 34200, 36760]))
(.B 16
(.L [66432, 66944, 67456, 67457, 35201, 35202, 68482, 35461, 35590, 35977, 36106, 69004, 69008, 69520, 36753, 36754, 69524, 68504])
(.L [66432, 66944, 67456, 67457, 35201, 35202, 68482, 35717, 35718, 36233, 36234, 69516, 36241, 36242, 69524, 69528]))))
theorem h_star : g_star.ok = true := by decide +kernel
def g_path : Cfg where
  k := 5
  wp := [(0, 6), (1, 3), (2, 5), (3, 5), (4, 3)]
  A := [7, 13, 25]
  t := (.B 4
(.B 8
(.B 1
(.B 2
(.L [99200, 99712, 165504, 67329, 100225, 165762, 101506, 68995, 134532, 69252, 102022, 102024, 102280, 102282, 36748, 35216, 101008, 134032, 68497, 167698, 69140, 36756, 102296])
(.L [99200, 165504, 100224, 165761, 66947, 101508, 102020, 67334, 36486, 134792, 69512, 34186, 69002, 36748, 101008, 166800, 35729, 36753, 35218, 134546, 69140, 36756, 102296]))
(.L [99200, 165504, 100224, 67330, 132994, 35970, 36226, 66947, 68740, 134788, 102022, 36488, 167816, 101770, 36748, 199568, 69136, 68241, 69010, 102162, 102292, 34712, 69528]))
(.B 18
(.L [99200, 165504, 100224, 165761, 199554, 68994, 35203, 36227, 101764, 102020, 102022, 67338, 36618, 36620, 101520, 167824, 68241, 167826, 69268, 36756, 69144, 36632])
(.L [99200, 165504, 100224, 165761, 200066, 69250, 69251, 134788, 69508, 102278, 67338, 36746, 36748, 199568, 68752, 68241, 102292, 35992, 69144])))
(.B 8
(.B 18
(.L [99200, 165504, 100224, 165761, 199554, 68738, 66947, 67334, 36614, 200072, 102026, 36620, 134800, 135056, 35217, 36753, 167826, 69140, 36628, 35992, 36504, 36760])
(.L [99200, 165504, 100224, 165761, 101506, 167298, 66947, 67334, 36486, 200328, 36234, 36490, 36746, 36748, 199568, 69520, 69521, 69140, 36756, 102296]))
(.B 1
(.L [99200, 165504, 100224, 165761, 101506, 167298, 36227, 36483, 102022, 99722, 36492, 199568, 69264, 36497, 36753, 35218, 135058, 101012, 102296])
(.L [99200, 165504, 100224, 165762, 101762, 68995, 102278, 36234, 69514, 36492, 199568, 68752, 35985, 36497, 167826, 102036, 102040]))))
theorem h_path : g_path.ok = true := by decide +kernel
def g_pathedge : Cfg where
  k := 6
  wp := [(0, 12), (1, 7), (2, 9), (3, 7), (4, 6), (5, 6)]
  A := [7, 13, 49]
  t := (.B 7
(.B 13
(.B 49
(.B 4
(.B 18
(.B 8
(.B 34
(.B 5
(.L [148352, 149120, 378752, 101248, 51585, 68481, 85377, 185729, 184066, 364418, 83331, 68995, 216964, 267140, 86917, 186118, 71558, 513928, 22664, 22920, 134537, 21897, 235914, 88714, 236172, 23308, 23310, 117392, 347792, 121616, 52369, 138129, 351122, 72596, 220308, 40086, 23830, 72984, 286104, 122266, 56732, 119456, 349856, 40352, 89760, 53665, 54433, 87457, 351906, 122532, 171812, 57126, 171816, 188328, 122794, 57260, 155184, 237488, 155570, 35764, 57268, 150456])
(.L [148352, 149120, 378752, 101248, 248706, 184066, 118658, 83331, 51587, 19843, 462724, 21380, 250758, 86920, 186120, 284552, 150921, 300938, 22666, 252300, 23182, 347792, 236176, 117393, 52369, 19857, 72338, 154386, 138130, 285588, 56214, 88984, 253080, 23832, 72986, 56730, 56732, 349856, 236960, 53665, 119457, 21665, 155042, 204450, 286372, 56998, 24232, 335656, 57130, 73642, 57260, 155184, 237488, 155570, 90036, 155576]))
(.L [148352, 149120, 378752, 101248, 51585, 248705, 85377, 184066, 364418, 83331, 68995, 216964, 22660, 252292, 88709, 236166, 23430, 531336, 23688, 134537, 23689, 220298, 105866, 253324, 23950, 347792, 122256, 122512, 117393, 52369, 24209, 351890, 73364, 221076, 57238, 352152, 122778, 57244, 349088, 235168, 119457, 54433, 22177, 104100, 186276, 55078, 350120, 120618, 55212, 154416, 89392, 155184, 155442, 89908, 155448]))
(.B 12
(.B 1
(.L [148352, 149120, 378752, 51584, 52096, 297857, 85761, 102146, 446338, 135043, 22659, 252292, 236164, 88709, 252806, 150921, 83338, 134538, 105354, 203660, 56972, 24206, 117392, 347792, 122512, 188049, 188050, 171922, 286612, 57238, 52376, 253080, 56728, 122266, 57244, 119456, 349088, 120480, 186017, 53666, 186146, 120738, 54948, 235428, 55206, 54440, 186280, 89384, 40360, 120234, 57132, 154416, 155184, 89904, 155442, 89908, 155064])
(.L [148352, 149120, 378752, 101248, 248706, 184066, 118658, 51587, 102275, 364420, 22660, 104836, 88453, 72070, 187014, 150921, 137866, 187274, 252812, 23438, 347792, 105360, 138896, 117393, 73361, 351890, 286612, 57238, 253080, 105880, 122266, 57244, 349088, 235168, 119457, 71329, 186146, 169890, 54948, 235428, 55206, 137128, 89384, 138664, 122282, 57132, 154416, 155184, 89904, 155442, 89908, 23992, 24376, 122808]))
(.B 1
(.L [148352, 149120, 378752, 51584, 52096, 297857, 85889, 495490, 22658, 39298, 153987, 72068, 318084, 105348, 88965, 252806, 150921, 83338, 134538, 53002, 56714, 20238, 117392, 347792, 121744, 188049, 351890, 24212, 270228, 57238, 52376, 69400, 236696, 122266, 53020, 119456, 349088, 120480, 186017, 53666, 300962, 54948, 235428, 55206, 54440, 23720, 89384, 171432, 40744, 120234, 57132, 154416, 237488, 155570, 90036, 155064])
(.L [148352, 149120, 378752, 101248, 248706, 298882, 51587, 102275, 184196, 22660, 252292, 39556, 88709, 203398, 56198, 150921, 184074, 138122, 23438, 347792, 236432, 117393, 72593, 56210, 302738, 253588, 40852, 57238, 253080, 105880, 122266, 57244, 349088, 235168, 119457, 71329, 350114, 54948, 235428, 56102, 89384, 269736, 120618, 57132, 105264, 286640, 155570, 90036, 155192]))))
(.B 2
(.B 12
(.B 1
(.L [148352, 149120, 378752, 22656, 88448, 170369, 219777, 105090, 449410, 105347, 56963, 482948, 24197, 73605, 253830, 83336, 253064, 220552, 155017, 122250, 204682, 253836, 24462, 51601, 117393, 19345, 281492, 52118, 52376, 282008, 20120, 118554, 52892, 53664, 119456, 349088, 71328, 186017, 186146, 169890, 104100, 186276, 55206, 54440, 284072, 22440, 120746, 55212, 154416, 155184, 89904, 155442, 89908, 89400, 73528])
(.L [148352, 149120, 378752, 22656, 88448, 170370, 318082, 72578, 154499, 334724, 155268, 89733, 253574, 253064, 302472, 83337, 73097, 122250, 73354, 139146, 253836, 24462, 51601, 117393, 19345, 281492, 52118, 347800, 118554, 53020, 349088, 235168, 53665, 119457, 22177, 186146, 169890, 104100, 186276, 55206, 186280, 171944, 122794, 57260, 154416, 155184, 89904, 155442, 89908, 89400, 73528]))
(.B 14
(.L [148352, 149120, 378752, 22656, 88448, 170369, 219777, 105090, 449410, 105347, 56963, 482948, 24197, 73605, 253830, 83337, 72841, 318858, 24462, 51601, 117393, 19345, 281492, 52118, 347800, 118554, 53020, 349088, 235168, 53665, 119457, 22177, 186146, 169890, 104100, 186276, 55206, 186280, 171176, 122282, 57260, 154416, 237360, 155442, 90036, 23736, 89400, 56760])
(.L [148352, 149120, 378752, 22656, 88448, 170369, 219777, 105090, 449410, 105347, 56963, 482948, 24197, 73605, 253830, 83337, 72841, 51601, 117393, 19345, 281492, 52118, 347800, 118554, 53020, 349088, 235168, 53665, 119457, 22177, 350114, 104100, 186276, 55206, 137000, 171176, 56744, 122282, 55084, 154416, 237488, 155570, 90036, 23736, 89400, 56760])))
(.B 8
(.B 14
(.L [148352, 149120, 378752, 22656, 88704, 236161, 154497, 83331, 72067, 400260, 89220, 89221, 89222, 171654, 384648, 171912, 155529, 318858, 253836, 24462, 347024, 233104, 117393, 52369, 20113, 102036, 184084, 53142, 348056, 118682, 53148, 349088, 235168, 119457, 54433, 22177, 87842, 169890, 55714, 56738, 104100, 186276, 55206, 87848, 186280, 90024, 122282, 22316, 40876, 155184, 237360, 137650, 23346, 89908, 73528, 90040])
(.L [148352, 149120, 378752, 22656, 88704, 236161, 154497, 83331, 72067, 400260, 89220, 89221, 89224, 466568, 89737, 73609, 253836, 347024, 233104, 117393, 52369, 20113, 102036, 184212, 53014, 348056, 118554, 53148, 349088, 235168, 119457, 54433, 22177, 136994, 39330, 187810, 104100, 186276, 55078, 350120, 122282, 55212, 155184, 237488, 154034, 90036, 155576]))
(.B 6
(.L [148352, 149120, 378752, 22656, 88704, 236161, 154497, 153987, 400260, 89732, 89733, 253574, 154761, 318858, 138892, 122764, 24462, 347024, 233104, 117393, 69265, 52884, 233364, 53142, 184088, 167832, 118682, 20380, 40860, 349088, 235168, 119457, 71329, 350114, 54948, 235428, 57254, 186152, 105640, 73640, 122282, 57260, 154416, 237488, 104882, 57266, 90036, 155192])
(.L [148352, 149120, 378752, 22656, 88704, 236161, 154497, 153987, 400260, 89732, 89733, 154761, 318858, 253580, 24206, 347024, 233104, 117393, 69265, 52884, 233364, 53142, 298904, 56472, 118554, 56988, 349088, 235168, 119457, 71329, 333730, 22946, 54948, 235428, 22438, 40614, 56488, 24232, 286632, 120618, 57260, 384944, 88498, 72498, 24244, 73652, 155192])))))
(.B 2
(.B 10
(.B 50
(.B 1
(.L [148352, 83328, 149120, 378752, 22656, 252289, 138113, 416642, 89346, 56706, 155011, 88709, 154374, 106246, 253064, 187784, 122504, 155273, 286346, 40842, 253708, 24334, 51600, 347024, 183696, 101777, 85649, 348050, 117396, 167572, 53014, 52376, 102040, 200600, 36762, 90010, 53020, 53664, 349088, 185760, 103841, 87713, 350114, 119460, 169636, 55078, 54440, 104104, 202664, 38826, 90026, 55084, 384944, 155570, 88756, 105912, 57272])
(.L [148352, 149120, 378752, 22656, 88448, 170370, 383874, 83331, 72579, 88709, 154374, 106246, 253064, 89352, 220552, 155017, 122250, 204426, 73356, 188172, 24206, 347024, 233104, 51601, 134545, 348050, 52884, 167700, 72340, 20246, 36758, 69272, 200600, 24216, 73624, 122778, 57116, 349088, 235168, 53665, 136609, 350114, 120484, 169764, 22310, 38822, 202664, 155560, 122794, 57132, 56240, 335792, 56242, 106162, 88756, 155320]))
(.B 1
(.L [148352, 83328, 149120, 378752, 22656, 252289, 138113, 416642, 138626, 155011, 88709, 204166, 56966, 253064, 302728, 155273, 56970, 270218, 253836, 24462, 51600, 347024, 183696, 101777, 85649, 348050, 117396, 167572, 53014, 52376, 102040, 200600, 36762, 90010, 53020, 53664, 349088, 185760, 103841, 87713, 350114, 119460, 169636, 55078, 54440, 104104, 202664, 38826, 90026, 55084, 88756, 89400, 73656])
(.L [148352, 149120, 378752, 22656, 88448, 170370, 383874, 83331, 72579, 88709, 105350, 155014, 253064, 302472, 40329, 122505, 319114, 122508, 139148, 24462, 347024, 233104, 51601, 134545, 348050, 52884, 167700, 72340, 20246, 36758, 69272, 200600, 90008, 122778, 57244, 349088, 235168, 53665, 136609, 350114, 120484, 169764, 22310, 38822, 202664, 155560, 122794, 57260, 88756, 89400, 73656])))
(.B 3
(.B 12
(.L [148352, 149120, 378752, 22656, 88448, 170369, 220033, 334722, 220802, 155267, 88709, 188038, 73606, 83337, 72841, 253836, 24462, 51600, 347024, 183952, 167569, 20369, 184082, 167826, 282516, 53142, 282008, 69528, 122266, 57244, 53664, 349088, 186016, 169633, 22433, 186146, 169890, 284580, 55206, 284072, 71592, 122282, 57260, 155184, 237360, 155442, 88756, 154808])
(.L [148352, 149120, 378752, 22656, 88448, 170369, 220033, 334722, 220802, 155267, 88709, 188038, 73606, 83337, 72841, 24462, 51600, 347024, 183952, 167569, 20369, 348050, 216980, 72340, 57238, 282008, 72856, 122266, 53020, 53664, 349088, 186016, 169633, 22433, 350114, 219044, 72356, 57254, 284072, 72872, 122282, 55084, 384944, 155570, 88756, 56504, 89400, 23992]))
(.L [148352, 149120, 378752, 22656, 88448, 170370, 383874, 88709, 170886, 89734, 83337, 72841, 253580, 24206, 347024, 233104, 51601, 118417, 20369, 348050, 216980, 72340, 56982, 187544, 171416, 122266, 53020, 349088, 235168, 53665, 120481, 22433, 350114, 219044, 72356, 56998, 204200, 106152, 57256, 122794, 55084, 384944, 155570, 88756, 89400, 73656])))
(.B 8
(.B 26
(.L [148352, 149120, 378752, 102272, 281985, 102273, 83331, 69507, 53125, 39557, 184070, 69510, 167816, 22664, 367496, 154505, 39818, 253066, 40330, 253324, 23950, 347024, 233104, 52369, 118417, 23953, 252306, 105874, 285332, 56726, 23960, 335512, 122522, 56988, 349088, 235168, 54433, 120481, 22433, 350114, 22436, 270116, 55078, 202664, 155560, 122794, 57132, 384944, 36786, 56626, 40626, 40882, 89652, 40248, 24248, 106424])
(.B 14
(.L [148352, 149120, 378752, 22656, 88960, 383873, 83331, 72067, 88709, 88966, 171142, 89224, 466568, 89737, 73609, 318858, 253836, 24462, 347024, 233104, 52369, 118417, 20369, 184084, 102292, 53142, 348056, 53148, 349088, 235168, 54433, 120481, 22433, 153378, 169890, 39330, 284580, 55206, 38696, 71592, 253864, 122282, 57260, 384816, 154034, 88756, 155576])
(.L [148352, 149120, 378752, 22656, 88960, 383873, 83331, 72067, 88709, 88968, 253064, 220808, 155273, 318858, 188044, 73612, 347024, 233104, 52369, 118417, 20369, 167828, 121492, 53014, 348056, 53148, 349088, 235168, 54433, 120481, 22433, 186274, 121250, 56738, 169892, 121508, 55078, 219048, 139176, 122282, 57260, 384944, 72114, 89394, 89652, 155576])))
(.B 18
(.L [148352, 149120, 378752, 101248, 51585, 248705, 85889, 151427, 85893, 249734, 150921, 20362, 22666, 252298, 39818, 184076, 72588, 23438, 347792, 236432, 187281, 23442, 335506, 285332, 56982, 253080, 105880, 122266, 56988, 349088, 235168, 120481, 71585, 350114, 169892, 39588, 88868, 56102, 89384, 269736, 122538, 57132, 384944, 155570, 23348, 73652, 155576])
(.B 1
(.L [148352, 149120, 378752, 22656, 88960, 383873, 153987, 88709, 88966, 171654, 154761, 83338, 236938, 253580, 24206, 347024, 233104, 118417, 69521, 117396, 167828, 53142, 52376, 298904, 118170, 56988, 349088, 235168, 120481, 71585, 53666, 300962, 119460, 169892, 55206, 54440, 105640, 73384, 139176, 120234, 57260, 384944, 104882, 57266, 88756, 155576])
(.L [148352, 149120, 378752, 22656, 88960, 153987, 88709, 252806, 154505, 72586, 253322, 253580, 24206, 347024, 233104, 118417, 69521, 282516, 53142, 184216, 171160, 122266, 56988, 349088, 235168, 120481, 71585, 350114, 169892, 121508, 56998, 89256, 188072, 90024, 122282, 57260, 384944, 104882, 57266, 88756, 155576]))))))
(.L [148354, 149122, 247682, 132995, 22915, 318084, 170884, 88965, 252806, 56200, 253064, 253576, 155273, 318858, 155276, 106380, 24462, 347026, 282260, 53142, 69272, 282520, 118682, 53148, 349090, 284324, 55206, 71336, 284584, 120746, 55212, 154034, 90036, 155576]))
(.L [148354, 378754, 22914, 153987, 252806, 301962, 23946, 24462, 347024, 233104, 118417, 69521, 348050, 167828, 121492, 57238, 253080, 106136, 122266, 56988, 349088, 235168, 120481, 71585, 350114, 169892, 121508, 57254, 351912, 122282, 57004, 22704, 368560, 88498, 73650, 88756, 155576]))
(.L [149128, 378760, 23688, 154761, 318858, 253580, 24462, 347024, 233104, 118417, 69521, 348050, 167828, 121492, 56214, 89240, 269976, 122266, 40604, 24476, 349088, 235168, 120481, 71585, 350114, 169892, 121508, 56230, 352168, 56746, 73642, 57260, 22704, 367536, 154034, 88756, 155576]))
theorem h_pathedge : g_pathedge.ok = true := by decide +kernel
def g_matching : Cfg where
  k := 7
  wp := [(0, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)]
  A := [7, 25, 97]
  t := (.B 7
(.B 25
(.B 97
(.B 1
(.B 6
(.B 24
(.L [69504, 78720, 81025, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 81798, 34696, 46216, 46984, 46985, 79242, 79500, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 81816, 48538, 48796, 37792, 40096, 40736, 40865, 73122, 73380, 40870, 71592, 38314, 38572, 72624, 39346, 39604, 40888, 41920, 44224, 44864, 44993, 77250, 77508, 44998, 75720, 42442, 42700, 76752, 43474, 43732, 45016, 81760, 48482, 48740, 46952, 47984])
(.B 30
(.L [69504, 78720, 81025, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 81798, 34696, 46216, 46984, 46985, 79242, 79500, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 48538, 48796, 37792, 40096, 40736, 40865, 73122, 73380, 40870, 71592, 38314, 38572, 72624, 39346, 39604, 40888, 41920, 44224, 44864, 44993, 77250, 77508, 44998, 75720, 42442, 42700, 76752, 43474, 43732, 45016, 81760, 49122, 49124, 46952, 47984])
(.L [69504, 78720, 81025, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 81798, 34696, 46216, 46984, 46985, 79242, 79500, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 38314, 38572, 72624, 39346, 39604, 40760, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 42442, 42700, 76752, 43474, 43732, 44888, 81888, 48610, 48868, 46952, 47984])))
(.B 24
(.B 30
(.L [69504, 78720, 81025, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 34696, 46216, 46984, 46985, 79242, 79500, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 81816, 48538, 48796, 37792, 40096, 40736, 40865, 73122, 73380, 40870, 71592, 38314, 38572, 72624, 39346, 39604, 40888, 41920, 44224, 44864, 44993, 77250, 77508, 44998, 75720, 42442, 42700, 76752, 43474, 43732, 45016, 81760, 48482, 48740, 49128, 49136])
(.L [69504, 78720, 81025, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 34696, 46216, 46984, 46985, 79242, 79500, 35728, 47248, 48016, 48017, 80274, 80532, 81816, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40742, 71592, 38314, 38572, 72624, 39346, 39604, 40888, 41920, 44224, 44992, 44993, 77250, 77508, 44870, 75720, 42442, 42700, 76752, 43474, 43732, 45016, 81888, 48482, 48740, 47080, 48112]))
(.B 96
(.L [69504, 78720, 81025, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 34696, 46216, 46984, 46985, 79242, 79500, 46862, 35728, 47248, 48016, 48017, 80274, 80532, 47894, 48410, 48668, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 38314, 38572, 72624, 39346, 39604, 49080, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 42442, 42700, 76752, 43474, 43732, 49112, 81888, 48610, 48868, 47080, 48112])
(.B 14
(.L [34688, 69504, 45952, 45953, 46977, 36226, 45442, 46978, 46979, 36484, 45700, 48260, 48261, 46216, 81800, 49033, 79242, 79500, 49038, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 48538, 48796, 37792, 71584, 40097, 73122, 73380, 40870, 73640, 38314, 38572, 72624, 39346, 39604, 40760, 41920, 75712, 44225, 77250, 77508, 44998, 77768, 42442, 42700, 76752, 43474, 43732, 44888, 48610, 48868, 46952, 49008])
(.B 2
(.L [36224, 69504, 45440, 78721, 81026, 48514, 48515, 36485, 34696, 46216, 46472, 46473, 79754, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48538, 48796, 37792, 40096, 40352, 40353, 73634, 73380, 40870, 38312, 38824, 38826, 38572, 39344, 39856, 39858, 39604, 49080, 41920, 44224, 44480, 44481, 77762, 77508, 44998, 42440, 42952, 42954, 42700, 43472, 43984, 43986, 43732, 49112, 49122, 45796, 47080, 49136])
(.L [69504, 78720, 81025, 36227, 36484, 45700, 48772, 48773, 34696, 46216, 46984, 46985, 79242, 79500, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 38314, 38572, 72624, 39346, 39604, 49080, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 42442, 42700, 76752, 43474, 43732, 49112, 45538, 49124, 47080, 49136]))))))
(.B 10
(.B 99
(.B 105
(.B 106
(.B 5
(.B 6
(.B 3
(.L [34688, 36224, 36480, 36736, 36738, 45442, 45698, 45955, 45956, 46212, 46468, 46469, 79494, 46856, 79752, 46985, 81034, 81292, 48526, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48408, 48920, 48794, 48796, 37792, 38304, 38816, 38817, 73122, 73380, 40870, 38568, 40104, 40874, 40876, 39344, 39600, 39858, 39860, 40760, 41920, 42432, 42944, 42945, 77250, 77508, 44998, 42696, 44232, 45002, 45004, 43472, 43728, 43986, 43988, 44888, 81888, 49122, 49124, 48872, 47984])
(.L [34688, 36224, 36480, 36736, 36738, 45442, 45698, 78724, 46212, 46469, 46470, 46726, 46728, 46856, 46984, 46985, 46986, 48266, 48268, 48524, 48526, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48408, 48920, 48794, 48796, 37792, 71584, 38305, 73122, 73380, 40870, 38568, 40104, 40874, 40876, 39600, 39856, 39858, 40756, 48824, 41920, 75712, 42433, 77250, 77508, 44998, 42696, 44232, 45002, 45004, 43728, 43984, 43986, 44884, 48984, 81888, 49122, 49124, 48616, 47984]))
(.L [34688, 36224, 36480, 36736, 36738, 45442, 45698, 45955, 45956, 46212, 46468, 46469, 79496, 46984, 46985, 46986, 48266, 46860, 48268, 48526, 35728, 47248, 47504, 47505, 80786, 47764, 48916, 48022, 48408, 48536, 48538, 48924, 37792, 71584, 38305, 73122, 73380, 40870, 38568, 40104, 40874, 40876, 39600, 39856, 39858, 40756, 48824, 41920, 75712, 42433, 77250, 77508, 44998, 42696, 44232, 45002, 45004, 43728, 43984, 43986, 44884, 48856, 81888, 49122, 49124, 48872, 47856]))
(.B 36
(.B 3
(.L [34688, 36224, 69504, 37762, 71554, 40579, 36484, 40580, 40836, 73606, 45448, 45704, 45960, 38537, 45962, 46218, 79244, 46734, 35728, 72592, 39569, 40722, 48018, 47764, 48020, 48022, 81688, 48282, 48540, 38304, 40096, 40352, 40353, 81314, 81572, 48806, 81832, 49066, 49068, 39344, 47280, 47538, 47796, 48440, 41920, 42432, 42944, 42945, 77250, 77508, 44998, 44232, 45000, 45002, 46796, 43472, 43984, 43986, 44884, 48728, 46944, 47072, 47074, 47076, 48360, 47600])
(.L [34688, 36224, 69504, 37762, 71554, 36484, 73348, 73606, 40840, 45448, 45704, 38537, 78730, 46220, 46476, 46478, 35728, 72592, 39569, 40722, 48018, 80788, 48918, 47000, 48920, 48282, 48284, 40096, 73120, 38305, 81314, 48548, 48804, 48806, 48808, 49064, 49066, 49068, 47280, 47536, 47538, 47796, 48440, 41920, 75712, 42433, 77250, 77508, 44998, 44232, 45000, 45002, 49100, 76752, 47954, 44884, 48728, 79584, 46946, 47076, 47080, 47856]))
(.B 6
(.B 68
(.L [34688, 36224, 69504, 41858, 75650, 44675, 36484, 44676, 44932, 77702, 45448, 45704, 45960, 42633, 45962, 46218, 79244, 46734, 35728, 76688, 43665, 44818, 48018, 80788, 48918, 48280, 48408, 48282, 48540, 37792, 71584, 38305, 73122, 40870, 40104, 40872, 40874, 40620, 72624, 40754, 40628, 48696, 44224, 77248, 42433, 81346, 81604, 48838, 81864, 49098, 49100, 47312, 47568, 47570, 47828, 48984, 46816, 46944, 47074, 47076, 47080, 47856])
(.L [34688, 36224, 69504, 45442, 78722, 46211, 36484, 45700, 48772, 46470, 46854, 112520, 48265, 48266, 48522, 79500, 48526, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48408, 48536, 48922, 48796, 37792, 71584, 38305, 73122, 40870, 40104, 40872, 40874, 40620, 72624, 40754, 40628, 48952, 41920, 75712, 42433, 77250, 44998, 44232, 45000, 45002, 44748, 76752, 44882, 44756, 49112, 81888, 49122, 48868, 46568, 47984]))
(.B 18
(.L [34688, 35712, 36224, 36736, 36738, 45442, 45954, 45955, 36484, 45700, 48772, 79240, 46984, 46985, 46986, 47498, 79500, 46862, 47248, 47504, 48016, 48017, 48018, 48274, 80532, 48918, 48408, 48536, 48538, 48796, 37792, 71584, 38305, 72610, 40742, 40104, 40360, 40362, 40620, 73648, 40882, 40628, 49080, 41920, 75712, 42433, 76738, 77508, 44870, 44232, 44488, 44490, 48972, 77776, 45010, 48852, 49112, 46304, 49120, 48354, 47972, 48616, 49136])
(.L [34688, 36224, 69504, 45442, 78722, 46211, 36484, 45700, 48772, 46472, 79752, 46985, 81034, 79500, 46862, 35728, 47248, 47504, 47505, 80532, 48918, 48408, 48536, 48538, 48924, 37792, 71584, 38305, 73122, 40870, 40104, 40872, 40874, 40620, 72624, 48050, 40628, 49080, 41920, 75712, 42433, 77250, 77508, 44998, 44232, 45000, 45002, 48844, 76752, 48082, 44884, 49112, 81888, 46562, 48868, 48616, 48112])))))
(.B 32
(.B 2
(.L [34688, 36224, 69504, 37762, 71554, 38275, 36484, 81540, 48773, 73606, 40840, 45448, 45960, 45961, 46218, 46474, 73356, 46478, 35728, 72592, 39313, 80786, 40724, 47764, 48022, 81048, 48538, 48540, 48544, 81824, 49057, 40098, 49058, 45732, 46756, 40358, 40360, 47016, 47018, 46764, 47280, 47536, 47538, 47796, 47032, 41921, 75716, 44998, 44748, 76752, 44498, 44756, 44248, 46948, 48496])
(.L [34688, 36224, 69504, 37763, 36484, 81540, 48773, 73094, 106376, 38281, 45450, 45962, 73356, 45966, 35728, 72592, 48017, 46482, 48018, 40724, 46996, 46998, 47000, 48280, 48282, 48540, 81312, 49056, 49057, 81826, 45732, 46756, 38822, 38824, 40104, 46250, 46764, 47280, 47536, 47538, 47796, 46520, 41921, 75716, 44998, 44748, 76752, 44498, 44756, 44248, 46948, 48112]))
(.B 3
(.L [34688, 36224, 69504, 45442, 78722, 46211, 36484, 45700, 48772, 46469, 79750, 46984, 81032, 48521, 81290, 79500, 49038, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 81816, 49050, 48796, 37793, 38306, 38818, 38820, 40612, 40870, 40104, 40360, 40362, 40620, 39344, 39856, 39858, 40756, 40888, 41920, 42432, 42944, 42945, 77250, 77508, 44998, 44232, 45000, 45002, 48844, 43472, 43984, 43986, 44884, 46552, 46948, 48496])
(.L [34688, 36224, 69504, 45442, 78722, 36484, 45700, 48772, 46469, 46470, 46982, 79752, 48264, 48265, 81290, 79500, 48526, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 81816, 49050, 48796, 38305, 71586, 73380, 37798, 40104, 40360, 40362, 40876, 72624, 40882, 40756, 40888, 41920, 75712, 42433, 77250, 77508, 44998, 44232, 45000, 45002, 48844, 76752, 46290, 44884, 49112, 46948, 48496]))))
(.L [34688, 36224, 69504, 45442, 78722, 46467, 36484, 45700, 48772, 48773, 79750, 81034, 79500, 48526, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 81304, 49050, 48796, 37792, 71584, 38305, 73122, 73380, 40870, 40874, 40876, 72624, 49074, 40756, 40120, 41920, 75712, 42433, 77250, 77508, 44998, 45002, 45004, 76752, 49106, 44884, 44248, 46560, 49120, 47074, 46948, 48496]))
(.L [34688, 36224, 69504, 36484, 45700, 48772, 48773, 79238, 46216, 79752, 46985, 81034, 79500, 48526, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 81304, 49050, 48796, 37792, 71584, 38305, 73380, 40870, 40104, 40360, 40362, 40876, 72624, 40882, 40756, 49080, 41920, 75712, 42433, 77508, 44998, 44232, 44488, 44490, 45004, 76752, 45010, 44884, 49112, 46048, 49120, 46948, 46056, 48496]))
(.B 12
(.B 108
(.B 48
(.B 2
(.L [34688, 36224, 36480, 36736, 36738, 72578, 39299, 40068, 73092, 39557, 73350, 40713, 73612, 40846, 35728, 45456, 45968, 45969, 79506, 46868, 46996, 46998, 47000, 47256, 47514, 47516, 37792, 71584, 38561, 80802, 45732, 47780, 48038, 46248, 46504, 46506, 48300, 48304, 48560, 48562, 47796, 48568, 41920, 75712, 42689, 77250, 77508, 44998, 44232, 45000, 45002, 48716, 76752, 44882, 47956, 48472, 81632, 48866, 48996, 49000, 49136])
(.L [34688, 36480, 69504, 36227, 72580, 40068, 39557, 81670, 106376, 45961, 45964, 46732, 40718, 35728, 46736, 46992, 46993, 73106, 46996, 47252, 48022, 80792, 48538, 48284, 37792, 71584, 38561, 45474, 48546, 45732, 47780, 46886, 46248, 48808, 46506, 48812, 48816, 49072, 47538, 47796, 49080, 41920, 75712, 42689, 77250, 77508, 47942, 44232, 45000, 46538, 45004, 76752, 44882, 49108, 45016, 40672, 48352, 47586, 40676, 48744, 49136]))
(.B 6
(.B 2
(.L [34688, 36224, 36480, 36736, 36738, 45442, 45954, 45955, 45700, 79492, 46853, 79750, 46217, 46988, 48268, 48270, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 81304, 48538, 48668, 37792, 71584, 38561, 73122, 73380, 40870, 40104, 40872, 40874, 48812, 39858, 39860, 40760, 41920, 75712, 42689, 77250, 77508, 44998, 44232, 45000, 45002, 48844, 76752, 44882, 48852, 48984, 81888, 49122, 49124, 46568, 47984])
(.L [34688, 36480, 69504, 36227, 45700, 78724, 46725, 46726, 46854, 46216, 79752, 46985, 81036, 48782, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 48664, 48792, 48538, 48796, 37792, 71584, 38561, 73122, 73380, 40870, 40104, 40872, 46506, 40876, 39858, 39860, 40760, 41920, 75712, 42689, 77250, 77508, 44998, 44232, 45000, 46538, 45004, 76752, 44882, 48980, 48984, 81888, 45538, 49124, 49128, 47984]))
(.B 5
(.L [34688, 36480, 69504, 36226, 45442, 48514, 48515, 45956, 79492, 46981, 46216, 79752, 48265, 48268, 48780, 46862, 35728, 47248, 47760, 47761, 80274, 80788, 48918, 48664, 48792, 48922, 48796, 37792, 38560, 38816, 38817, 73122, 73380, 40870, 40104, 40872, 46506, 40876, 39858, 39604, 49080, 41920, 42688, 42944, 42945, 77250, 77508, 44998, 44232, 45000, 46538, 49100, 43728, 43984, 44882, 43988, 45016, 45792, 46048, 48610, 49124, 49128, 48112])
(.L [34688, 36480, 69504, 36226, 45442, 48514, 48515, 45700, 79492, 46216, 79752, 46985, 81036, 46862, 35728, 47248, 48016, 48017, 80274, 80532, 48918, 48664, 48792, 48922, 48796, 37792, 71584, 38561, 73122, 73380, 40870, 40104, 40872, 46506, 40876, 39858, 39860, 49080, 41920, 75712, 42689, 77250, 77508, 44998, 44232, 45000, 46538, 45004, 76752, 44882, 49108, 49112, 78816, 48610, 48868, 49128, 48112]))))
(.B 32
(.L [34688, 36480, 69504, 36226, 40322, 48514, 38787, 40068, 73348, 38533, 73606, 40840, 78728, 46217, 79500, 46990, 35728, 72592, 48017, 40338, 47506, 47764, 48020, 40726, 81048, 48538, 48796, 81568, 49056, 49057, 45474, 48546, 45732, 49060, 49062, 37800, 47016, 46506, 38828, 47280, 48048, 47538, 47796, 47032, 41921, 75714, 44998, 44490, 76752, 44498, 44756, 44248, 46946, 48752])
(.L [34688, 36480, 69504, 36226, 45442, 48514, 48515, 45700, 79492, 46981, 79750, 46216, 81032, 48777, 81548, 49038, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 81816, 48538, 49052, 38561, 38818, 40354, 37796, 40612, 40870, 38824, 40872, 46506, 40876, 72624, 40370, 40628, 40120, 41920, 75712, 42689, 77250, 77508, 44998, 44232, 45000, 46538, 45004, 76752, 44882, 46036, 46040, 46946, 48752])))
(.B 6
(.B 24
(.B 18
(.L [35712, 36224, 69504, 45442, 78722, 47491, 36484, 45700, 47492, 48005, 80774, 34696, 46216, 46984, 46985, 46990, 47248, 81040, 48529, 81298, 80532, 49046, 81816, 49050, 48796, 37792, 72608, 39329, 73122, 73380, 40742, 71592, 46506, 46764, 40112, 40880, 40882, 48820, 40888, 41920, 76736, 43457, 77250, 77508, 44870, 75720, 46538, 46796, 44240, 45008, 45010, 48852, 45016, 47968, 48480, 48994, 48740, 46952, 49008])
(.L [69504, 78720, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 81798, 34696, 46216, 46984, 46985, 46990, 35728, 47248, 48016, 48017, 80532, 48022, 81816, 48538, 48796, 37792, 40096, 40736, 40865, 73122, 73380, 40870, 71592, 46506, 46764, 72624, 47538, 40884, 48312, 41920, 44224, 44864, 44993, 77250, 77508, 44998, 75720, 46538, 46796, 76752, 47570, 45012, 48344, 81760, 48482, 48740, 46952, 47984]))
(.B 102
(.B 18
(.L [35712, 36224, 69504, 45442, 78722, 47491, 36484, 45700, 48772, 47877, 80774, 34696, 46216, 46856, 46985, 46990, 47248, 48016, 48272, 48273, 81298, 80532, 48534, 48922, 48924, 37792, 72608, 39329, 73122, 73380, 40870, 71592, 46506, 46764, 40112, 40880, 40882, 48820, 40760, 41920, 76736, 43457, 77250, 77508, 44998, 75720, 46538, 46796, 44240, 45008, 45010, 48852, 44888, 81888, 49122, 49124, 47080, 47600])
(.L [69504, 78720, 36226, 45442, 48514, 48515, 36484, 45700, 48772, 48773, 81798, 34696, 46216, 46856, 46985, 46990, 35728, 47248, 47888, 48017, 80532, 48022, 48922, 48924, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 46506, 46764, 72624, 47538, 48052, 40760, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 46538, 46796, 76752, 47570, 49108, 44888, 48352, 49120, 48610, 48868, 47080, 48368]))
(.L [69504, 78720, 36226, 45442, 48258, 48259, 36484, 45700, 48772, 48773, 81798, 34696, 46216, 46984, 46985, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 46506, 46764, 72624, 48562, 49076, 40760, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 46538, 46796, 76752, 48594, 49108, 44888, 46952, 47984])))
(.B 2
(.B 26
(.B 3
(.L [36224, 69504, 45440, 78722, 48258, 48259, 36485, 34697, 46990, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 81304, 48538, 48796, 37792, 40096, 40352, 40353, 73634, 73380, 40742, 38312, 38824, 38826, 46764, 39344, 39856, 39858, 48820, 40888, 41920, 44224, 44480, 44481, 77762, 77508, 44870, 42440, 42952, 42954, 45004, 43472, 43984, 43986, 48852, 49112, 48480, 49120, 49122, 45796, 46312, 49136])
(.L [36224, 69504, 45440, 78722, 48258, 36485, 34697, 46990, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48280, 48536, 48538, 48796, 37792, 40096, 40352, 40353, 73634, 73380, 40742, 71592, 46506, 46764, 72624, 40882, 48820, 49080, 41920, 44224, 44480, 44481, 77762, 77508, 44870, 75720, 46538, 46796, 76752, 45010, 48852, 49112, 48480, 48608, 49122, 45796, 46312, 49136]))
(.B 3
(.L [36224, 69504, 45440, 78722, 48258, 48259, 36485, 34697, 46990, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48796, 37792, 40096, 40352, 40353, 73634, 73380, 40870, 38312, 38824, 38826, 46764, 39344, 39856, 39858, 48564, 48568, 41920, 44224, 44480, 44481, 77762, 77508, 44998, 42440, 42952, 42954, 46796, 43472, 43984, 43986, 48852, 49112, 81888, 49122, 45796, 46312, 48624])
(.L [36224, 69504, 45440, 78722, 48258, 36485, 34697, 46990, 35728, 47248, 47504, 47505, 80786, 80532, 48022, 48796, 37792, 40096, 40352, 40353, 73634, 73380, 40870, 71592, 46506, 46764, 72624, 48562, 48820, 48568, 41920, 44224, 44480, 44481, 77762, 77508, 44998, 75720, 46538, 46796, 76752, 49106, 48852, 49112, 81888, 48354, 45796, 46312, 48624])))
(.B 20
(.B 24
(.L [35712, 36480, 69504, 36227, 45700, 78724, 47749, 34696, 46216, 46984, 46985, 46990, 47248, 47760, 48016, 48017, 80274, 48020, 48276, 48278, 81560, 48538, 48796, 37792, 72608, 39585, 73122, 73380, 40742, 71592, 46506, 46764, 40112, 40880, 48562, 40884, 40888, 41920, 76736, 43713, 77250, 77508, 44870, 75720, 46538, 46796, 44240, 45008, 48594, 45012, 45016, 48736, 49120, 45538, 49124, 49128, 49136])
(.L [35712, 36480, 69504, 36227, 45700, 78724, 47749, 34696, 46216, 46984, 46985, 46990, 47248, 47760, 48016, 48017, 80274, 48020, 48276, 48278, 48538, 48796, 37792, 72608, 39585, 73122, 73380, 40870, 71592, 40746, 46764, 40112, 40880, 48562, 40884, 48824, 41920, 76736, 43713, 77250, 77508, 44998, 75720, 44874, 46796, 44240, 45008, 48594, 45012, 49112, 81888, 45538, 48868, 48744, 49136]))
(.B 24
(.L [69504, 78720, 36227, 36484, 45700, 48772, 48773, 34696, 46216, 46984, 46985, 46990, 35728, 47248, 48016, 48017, 80274, 48022, 81816, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40742, 71592, 46506, 46764, 72624, 48562, 47796, 40888, 41920, 44224, 44992, 44993, 77250, 77508, 44870, 75720, 46538, 46796, 76752, 48594, 47828, 45016, 81120, 45538, 48740, 49128, 49136])
(.B 4
(.L [36480, 69504, 45696, 36227, 78724, 48260, 48261, 34697, 46990, 35729, 80274, 48022, 48538, 48796, 37792, 40096, 40608, 40609, 73122, 73636, 40870, 71592, 46506, 46764, 72624, 48050, 47796, 48824, 41920, 44224, 44736, 44737, 77250, 77764, 44998, 75720, 46538, 46796, 76752, 48082, 47828, 48856, 81888, 45538, 49124, 46312, 47344])
(.L [69504, 78720, 36227, 36485, 34696, 46216, 46984, 46985, 46990, 35728, 47248, 48016, 48017, 80274, 48022, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 46506, 46764, 72624, 48562, 47796, 49080, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 46538, 46796, 76752, 48594, 47828, 49112, 81888, 45538, 45796, 48360, 48368])))))))))
(.L [36226, 36738, 48514, 45443, 36484, 45700, 45956, 45957, 81030, 34696, 46216, 46984, 46985, 79242, 79500, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 81816, 48538, 48796, 37794, 40354, 73380, 40870, 71592, 40362, 40876, 72624, 40882, 48820, 40120, 41922, 44482, 77508, 44998, 75720, 44490, 45004, 76752, 45010, 48852, 44248, 48610, 49124, 49128, 36848]))
(.L [36226, 36738, 48514, 45443, 36484, 45700, 45956, 45957, 81798, 34698, 46474, 79500, 46990, 35730, 47506, 80532, 48022, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 46506, 47020, 72624, 47538, 48052, 48312, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 47050, 48844, 76752, 48082, 48852, 48344, 81888, 48610, 36836, 46312, 47344]))
(.L [34696, 69512, 46217, 36234, 46474, 36492, 46732, 46990, 35728, 47248, 48016, 48017, 80274, 80532, 48022, 81048, 48538, 48796, 37792, 40096, 40864, 40865, 73122, 73380, 40870, 71592, 46506, 46764, 72624, 48562, 48820, 49080, 41920, 44224, 44992, 44993, 77250, 77508, 44998, 75720, 47050, 47052, 76752, 48594, 48852, 49112, 78816, 45538, 45796, 49128, 49136]))
theorem h_matching : g_matching.ok = true := by decide +kernel
def cfgs : List Cfg := [g_triangle, g_star, g_path, g_pathedge, g_matching]
theorem cfgs_ok : ∀ c ∈ cfgs, c.ok = true := by
  intro c hc
  simp only [cfgs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact h_triangle
  · exact h_star
  · exact h_path
  · exact h_pathedge
  · exact h_matching

/-- equality of two stacks -/
noncomputable def steq (s : List (Nat × Nat)) : List (Nat × Nat) → Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool)
    (fun l => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)
    (fun a _ ih l => List.rec (motive := fun _ => Bool) false
      (fun b l _ => bif Nat.beq a.1 b.1 then bif Nat.beq a.2 b.2 then ih l else false else false) l) s

theorem steq_eq (s l : List (Nat × Nat)) (h : steq s l = true) : s = l := by
  induction s generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons b l => exact absurd h (by simp [steq])
  | cons a s ih =>
    cases l with
    | nil => exact absurd h (by simp [steq])
    | cons b l =>
      have h' : (bif Nat.beq a.1 b.1 then bif Nat.beq a.2 b.2 then steq s l else false else false) = true := h
      obtain ⟨h1, h2⟩ := cf h'
      obtain ⟨h3, h4⟩ := cf h2
      rw [ih l h4, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h3)]

/-- the machine with another end -/
noncomputable def rnk (t : Tab) (k : Kt) (l : List Nat) : Kt :=
  List.rec (motive := fun _ => Kt) k (fun c _ ih => rn1 t 256 ih c) l

theorem rnk_sound {t : Tab} (ht : t.Ok) {k : Kt} (hk : Kg t k) (l : List Nat) : Kg t (rnk t k l) := by
  induction l with
  | nil => exact hk
  | cons c l ih => exact rn1_sound ht ih 256 c

abbrev Seg := List Nat × List (Nat × Nat)

/-- the end of a piece: the state at the start of the next piece -/
noncomputable def ke (r : List Seg) : Kt :=
  List.rec (motive := fun _ => Kt) (fun _ _ _ => false) (fun b _ _ P A st => steq ((P, A) :: st) b.2) r

/-- all pieces, one after the other -/
noncomputable def runSeg (t : Tab) (g : List Seg) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun a r ih => bif pop a.2 (rnk t (ke r) a.1) then ih else false) g

theorem runSeg_sound {t : Tab} (ht : t.Ok) (g : List Seg) (h : runSeg t g = true) :
    ∀ a ∈ g.head?, ∀ s ∈ a.2, SV t.n t.L s.1 s.2 := by
  induction g with
  | nil => intro a ha; simp at ha
  | cons a r ih =>
    have h' : (bif pop a.2 (rnk t (ke r) a.1) then runSeg t r else false) = true := h
    obtain ⟨h1, h2⟩ := cf h'
    have h3 := ih h2
    have hk : Kg t (ke r) := by
      intro P A st h4
      cases r with
      | nil => exact absurd h4 (by simp [ke])
      | cons b r =>
        have h4' : steq ((P, A) :: st) b.2 = true := h4
        have h5 := steq_eq _ _ h4'
        have h6 := h3 b (by simp)
        rw [← h5] at h6
        exact ⟨h6 _ List.mem_cons_self, fun s hs => h6 s (List.mem_cons_of_mem _ hs)⟩
    intro b hb
    have hb' : a = b := by simpa using hb
    subst hb'
    exact pop_sound (rnk_sound ht hk a.1) a.2 h1

theorem tree_seg (n L D dl P pl : Nat) (cs : List (List Nat)) (hY : ∀ c ∈ cs, CK n L (pk c))
    (ht : (Tab.mk n L 0 D dl P pl).Ok) (l : List Nat) (g : List Seg) (Q A : Nat)
    (h : (fn (cs.map pk) fun Y => bif Y.all (fun a => Nat.blt a (Nat.pow 2 8192)) then
      frc (bigY Y) fun Y => runSeg (Tab.mk n L Y D dl P pl) ((l, [(Q, A)]) :: g) else false) = true) : SV n L Q A := by
  rw [fn_eq] at h
  obtain ⟨h1, h2⟩ := cf h
  rw [frc_eq] at h2
  rw [List.all_eq_true] at h1
  refine runSeg_sound (t := Tab.mk n L (bigY (cs.map pk)) D dl P pl) ⟨?_, ht.D, ht.P⟩ _ h2 (l, [(Q, A)]) (by simp) (Q, A)
    (by simp)
  intro i hi
  obtain ⟨c, hc, hc2⟩ := List.mem_map.1 ((yd_big (cs.map pk) (fun a ha => Nat.le_of_ble_eq_true (h1 a ha)) i).resolve_right hi)
  change CK n L (yd (bigY (cs.map pk)) i)
  rw [← hc2]; exact hY c hc

theorem ckh_app (n L : Nat) (a b : List Nat) (ha : ckh n L a = true) (hb : ckh n L b = true) : ckh n L (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons x a ih =>
    have h1 : (bif ckt n L x then ckh n L a else false) = true := ha
    obtain ⟨h2, h3⟩ := cf h1
    change (bif ckt n L x then ckh n L (a ++ b) else false) = true
    rw [h2, ih h3]; rfl

/-- a chunk checked in four steps -/
theorem CK_of4 (n L : Nat) (l : List Nat) (hl : l.length = 64) (h0 : ckh n L (l.take 16) = true)
    (h1 : ckh n L ((l.drop 16).take 16) = true) (h2 : ckh n L ((l.drop 32).take 16) = true)
    (h3 : ckh n L ((l.drop 48).take 16) = true) : CK n L (pk l) := by
  refine CK_of n L l hl ?_
  have e : l = l.take 16 ++ ((l.drop 16).take 16 ++ ((l.drop 32).take 16 ++ (l.drop 48).take 16)) := by
    have e1 : (l.drop 48).take 16 = l.drop 48 := List.take_of_length_le (by rw [List.length_drop]; omega)
    have e2 : l.drop 48 = (l.drop 32).drop 16 := by rw [List.drop_drop]
    have e3 : l.drop 32 = (l.drop 16).drop 16 := by rw [List.drop_drop]
    rw [e1, e2, List.take_append_drop, e3, List.take_append_drop, List.take_append_drop]
  rw [e]
  exact ckh_app _ _ _ _ h0 (ckh_app _ _ _ _ h1 (ckh_app _ _ _ _ h2 h3))

/-! ### cyclic coordinates -/

theorem small_two {V : Type} [DecidableEq V] (F : Finset (Finset V)) (g : Finset V) (hg : g ∈ F)
    (hne : g.Nonempty) (hc : g.card ≤ 2) : ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  obtain ⟨p, hp⟩ := hne
  have h1 : (g.erase p).card ≤ 1 := by rw [Finset.card_erase_of_mem hp]; omega
  rw [Finset.card_le_one] at h1
  by_cases h2 : (g.erase p).Nonempty
  · obtain ⟨q, hq⟩ := h2
    refine two_pt F g hg p q hp (Finset.mem_of_mem_erase hq) fun B hB x hxB hxg => ?_
    by_cases h3 : x = p
    · exact Or.inl (h3 ▸ hxB)
    · exact Or.inr (h1 x (Finset.mem_erase.2 ⟨h3, hxg⟩) q hq ▸ hxB)
  · refine two_pt F g hg p p hp hp fun B hB x hxB hxg => Or.inl ?_
    by_contra h3
    exact h2 ⟨x, Finset.mem_erase.2 ⟨fun h => h3 (h ▸ hxB), hxg⟩⟩

theorem min_fam {V : Type} [DecidableEq V] (F0 : Finset (Finset V)) : ∃ F ⊆ F0, Generated F = Generated F0 ∧
    ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, B ≠ C → B ≠ D → B ≠ C ∪ D := by
  classical
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image (F0.powerset.filter fun F => Generated F = Generated F0)
    Finset.card ⟨F0, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  refine ⟨F, hF.1, hF.2, ?_⟩
  intro B hB C hC D hD hBC hBD h
  have h1 : Generated (F.erase B) = Generated F := by
    ext T
    rw [mem_gen, mem_gen]
    constructor
    · intro h x hx
      obtain ⟨B', h2, h3⟩ := h x hx
      exact ⟨B', Finset.mem_of_mem_erase h2, h3⟩
    · intro h' x hx
      obtain ⟨B', h2, h3, h4⟩ := h' x hx
      by_cases h5 : B' = B
      · subst h5
        rw [h] at h3 h4
        rcases Finset.mem_union.1 h4 with h4 | h4
        · exact ⟨C, Finset.mem_erase.2 ⟨hBC.symm, hC⟩, Finset.subset_union_left.trans h3, h4⟩
        · exact ⟨D, Finset.mem_erase.2 ⟨hBD.symm, hD⟩, Finset.subset_union_right.trans h3, h4⟩
      · exact ⟨B', Finset.mem_erase.2 ⟨h5, h2⟩, h3, h4⟩
  have h2 := hmin (F.erase B) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    ((Finset.erase_subset _ _).trans hF.1), h1.trans hF.2⟩)
  have h3 := Finset.card_erase_lt_of_mem hB
  omega

section grp
variable {V : Type} [DecidableEq V] [AddCommGroup V]

/-- the line through `a` in direction `u` -/
def ln (u a : V) (i : Nat) : V := a + i • u

/-- every nonempty member is one of the four shapes in direction `u` -/
def Shp (u : V) (F : Finset (Finset V)) : Prop :=
  ∀ B ∈ F, B.Nonempty → ∃ a k, k < 4 ∧ B = img (ln u a) (ty k)

theorem gi_ln (u a : V) (p k : Nat) (hk : k < 4) : gi (ln u a) (4 * p + k) = img (ln u (a + p • u)) (ty k) := by
  have h1 : 4 * p + k = k + 4 * p := Nat.add_comm _ _
  rw [h1, ← gi_shift]
  have h2 : gmB k = ty k := by interval_cases k <;> rfl
  unfold gi
  rw [h2]
  congr 1
  funext i
  simp only [ln, add_smul, add_assoc]

theorem env_ln (u : V) (n N L : Nat) (hper : n • u = 0) (hinj : ∀ i < n, ∀ j < n, i • u = j • u → i = j)
    (hN : N ≠ 0 → N = n) (hL : L ≤ n) (F : Finset (Finset V)) (hF : Shp u F)
    (irr : ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, B ≠ C → B ≠ D → B ≠ C ∪ D) (s : V) : Env N L F (ln u s) where
  irr := irr
  per h i := by
    rw [hN h]; simp only [ln, add_smul, hper, add_zero]
  inj r i j h1 h2 h3 h4 h := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
    have h5 : i • u = j • u := by
      simp only [ln, add_smul] at h
      simpa using h
    rw [hinj i (by omega) j (by omega) h5]
  cov i hi B hB hiB := by
    obtain ⟨a, k, hk, rfl⟩ := hF B hB ⟨_, hiB⟩
    obtain ⟨d, hd, hd2⟩ := (mem_img _ _ _).1 hiB
    have h4 := ty_lt _ _ hd
    obtain ⟨p, rfl⟩ : ∃ p, i = p + d := ⟨i - d, by omega⟩
    refine ⟨4 * p + k, ?_, ?_⟩
    · rw [gmB_tb, show (4 * p + k) / 4 = p by omega, show (4 * p + k) % 4 = k by omega]
      exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hd⟩
    · rw [gi_ln _ _ _ _ hk]
      have : a = s + p • u := by
        simp only [ln, add_smul, ← add_assoc] at hd2
        exact add_right_cancel hd2
      rw [this]

/-- a member of the first shape is enough -/
theorem use_tree (u : V) (n N L : Nat) (hper : n • u = 0) (hinj : ∀ i < n, ∀ j < n, i • u = j • u → i = j)
    (hN : N ≠ 0 → N = n) (hL : L ≤ n) (F : Finset (Finset V)) (hF : Shp u F)
    (irr : ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, B ≠ C → B ≠ D → B ≠ C ∪ D) (p : Nat) (hS : SV N L (2 ^ (4 * p)) 0)
    (a : V) (ha : img (ln u a) 11 ∈ F) : ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  refine hS V F (ln u (a - p • u)) (env_ln u n N L hper hinj hN hL F hF irr _) ?_ ?_
  · intro j hj
    have : 4 * p = j := p2_bit.1 hj
    have h1 := gi_ln u (a - p • u) p 0 (by norm_num)
    rw [Nat.add_zero, this, sub_add_cancel] at h1
    rw [h1]; exact ha
  · intro j hj; simp at hj

/-- the same shapes read backwards -/
theorem shp_neg (u a : V) (k : Nat) (hk : k < 4) : ∃ b, img (ln u a) (ty k) =
    img (ln (-u) b) (ty (if k = 0 then 1 else if k = 1 then 0 else k)) := by
  have key : ∀ (c m m' : Nat), (∀ i, m.testBit i = true → i ≤ c ∧ m'.testBit (c - i) = true) →
      (∀ i, m'.testBit i = true → i ≤ c ∧ m.testBit (c - i) = true) →
      img (ln u a) m = img (ln (-u) (a + c • u)) m' := by
    intro c m m' h1 h2
    have h3 : ∀ i ≤ c, ln (-u) (a + c • u) (c - i) = ln u a i := by
      intro i hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      simp only [ln, Nat.add_sub_cancel_left, add_smul, smul_neg]
      abel
    ext x
    rw [mem_img, mem_img]
    constructor
    · rintro ⟨i, h4, rfl⟩
      obtain ⟨h5, h6⟩ := h1 i h4
      exact ⟨c - i, h6, h3 i h5⟩
    · rintro ⟨i, h4, rfl⟩
      obtain ⟨h5, h6⟩ := h2 i h4
      refine ⟨c - i, h6, ?_⟩
      rw [← h3 (c - i) (by omega), show c - (c - i) = i by omega]
  have small : ∀ (m m' c : Nat), m < 16 → m' < 16 → (∀ i < 4, m.testBit i = true → i ≤ c ∧ m'.testBit (c - i) = true) →
      ∀ i, m.testBit i = true → i ≤ c ∧ m'.testBit (c - i) = true := by
    intro m m' c hm _ h i hi
    refine h i ?_ hi
    by_contra h1
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_of_not_lt h1)))] at hi
    exact absurd hi (by simp)
  interval_cases k
  · exact ⟨_, key 3 11 13 (small _ _ _ (by norm_num) (by norm_num) (by decide)) (small _ _ _ (by norm_num) (by norm_num) (by decide))⟩
  · exact ⟨_, key 3 13 11 (small _ _ _ (by norm_num) (by norm_num) (by decide)) (small _ _ _ (by norm_num) (by norm_num) (by decide))⟩
  · exact ⟨_, key 2 7 7 (small _ _ _ (by norm_num) (by norm_num) (by decide)) (small _ _ _ (by norm_num) (by norm_num) (by decide))⟩
  · exact ⟨_, key 3 15 15 (small _ _ _ (by norm_num) (by norm_num) (by decide)) (small _ _ _ (by norm_num) (by norm_num) (by decide))⟩

theorem ty_int (l i : Nat) (hl : l = 2 ∨ l = 3) : (ty l).testBit i = true ↔ i ≤ l := by
  constructor
  · intro h
    have := ty_lt _ _ h
    rcases hl with rfl | rfl
    · interval_cases i <;> first | omega | exact absurd h (by decide)
    · omega
  · intro h
    rcases hl with rfl | rfl <;> interval_cases i <;> decide

/-- only intervals: the end points of one of them -/
theorem intervals (u : V) (F : Finset (Finset V)) (hF : ∀ B ∈ F, B.Nonempty → ∃ a k, (k = 2 ∨ k = 3) ∧ B = img (ln u a) (ty k))
    (hne : ∃ B ∈ F, B.Nonempty) : ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  obtain ⟨g, hg, hgn⟩ := hne
  obtain ⟨a, l, hl, rfl⟩ := hF g hg hgn
  refine two_pt F _ hg (ln u a 0) (ln u a l) ((mem_img _ _ _).2 ⟨0, (ty_int _ _ hl).2 (by omega), rfl⟩)
    ((mem_img _ _ _).2 ⟨l, (ty_int _ _ hl).2 le_rfl, rfl⟩) ?_
  intro B hB x hxB hxg
  obtain ⟨b, l', hl', rfl⟩ := hF B hB ⟨x, hxB⟩
  obtain ⟨i, hi, rfl⟩ := (mem_img _ _ _).1 hxg
  obtain ⟨d, hd, hdi⟩ := (mem_img _ _ _).1 hxB
  rw [ty_int _ _ hl] at hi
  rw [ty_int _ _ hl'] at hd
  by_cases h : i ≤ d
  · left
    refine (mem_img _ _ _).2 ⟨d - i, (ty_int _ _ hl').2 (by omega), ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    simp only [ln, add_smul, zero_smul, add_zero] at hdi ⊢
    have h2 : b + c • u + i • u = a + i • u := by rw [← hdi]; abel
    exact add_right_cancel h2
  · right
    refine (mem_img _ _ _).2 ⟨d + (l - i), (ty_int _ _ hl').2 (by omega), ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left]
    simp only [ln, add_smul] at hdi ⊢
    rw [← add_assoc, hdi, add_assoc]

theorem all_dirs (u : V) (n N L : Nat) (hper : n • u = 0) (hinj : ∀ i < n, ∀ j < n, i • u = j • u → i = j)
    (hN : N ≠ 0 → N = n) (hL : L ≤ n) (F : Finset (Finset V)) (hF : Shp u F)
    (irr : ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, B ≠ C → B ≠ D → B ≠ C ∪ D) (p : Nat) (hS : SV N L (2 ^ (4 * p)) 0)
    (hne : ∃ B ∈ F, B.Nonempty) : ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  by_cases h0 : ∃ a, img (ln u a) 11 ∈ F
  · obtain ⟨a, ha⟩ := h0
    exact use_tree u n N L hper hinj hN hL F hF irr p hS a ha
  by_cases h1 : ∃ a, img (ln u a) 13 ∈ F
  · obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := shp_neg u a 1 (by norm_num)
    have hb' : img (ln u a) 13 = img (ln (-u) b) 11 := hb
    rw [hb'] at ha
    refine use_tree (-u) n N L (by rw [smul_neg, hper, neg_zero]) ?_ hN hL F ?_ irr p hS b ha
    · intro i hi j hj h
      rw [smul_neg, smul_neg, neg_inj] at h
      exact hinj i hi j hj h
    · intro B hB hBn
      obtain ⟨a, k, hk, rfl⟩ := hF B hB hBn
      obtain ⟨b, hb⟩ := shp_neg u a k hk
      refine ⟨b, _, ?_, hb⟩
      split_ifs <;> omega
  · refine intervals u F ?_ hne
    intro B hB hBn
    obtain ⟨a, k, hk, rfl⟩ := hF B hB hBn
    refine ⟨a, k, ?_, rfl⟩
    interval_cases k
    · exact absurd ⟨a, hB⟩ h0
    · exact absurd ⟨a, hB⟩ h1
    · exact Or.inl rfl
    · exact Or.inr rfl

end grp

theorem fin_smul {n : Nat} [NeZero n] (i : Nat) : (i • (1 : Fin n)).val = i % n := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]

theorem span_shape {n : Nat} [NeZero n] (B : Finset (Fin n)) (hB : SpanFour B) (hc : 3 ≤ B.card) :
    ∃ a k, k < 4 ∧ B = img (ln (1 : Fin n) a) (ty k) := by
  obtain ⟨a, ha⟩ := hB
  have hln : ∀ i, (ln (1 : Fin n) a i).val = (a.val + i) % n := by
    intro i; simp [ln, Fin.val_add, fin_smul]
  have h1 : ∀ x ∈ B, ∃ j < 4, ln (1 : Fin n) a j = x := by
    intro x hx
    obtain ⟨j, hj⟩ := ha x hx
    exact ⟨j.val, j.isLt, Fin.ext (by rw [hln, hj])⟩
  have h2 : ∀ b0 b1 b2 b3 : Bool, (ln (1 : Fin n) a 0 ∈ B ↔ b0 = true) → (ln (1 : Fin n) a 1 ∈ B ↔ b1 = true) →
      (ln (1 : Fin n) a 2 ∈ B ↔ b2 = true) → (ln (1 : Fin n) a 3 ∈ B ↔ b3 = true) →
      ∃ m < 16, B = img (ln (1 : Fin n) a) m ∧ m = b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat := by
    intro b0 b1 b2 b3 e0 e1 e2 e3
    refine ⟨b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat, ?_, ?_, rfl⟩
    · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    · have h3 : ∀ j < 4, (ln (1 : Fin n) a j ∈ B ↔
          (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat).testBit j = true) := by
        intro j hj
        interval_cases j
        · rw [e0]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
        · rw [e1]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
        · rw [e2]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
        · rw [e3]; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
      ext x
      rw [mem_img]
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := h1 x hx
        exact ⟨j, (h3 j hj).1 hx, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine (h3 j ?_).2 hj
        by_contra h4
        have h5 : b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat < 2 ^ j :=
          lt_of_lt_of_le (b := 2 ^ 4) (by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide)
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt h4))
        rw [Nat.testBit_lt_two_pow h5] at hj
        exact absurd hj (by simp)
  obtain ⟨m, hm, h3, _⟩ := h2 (decide (ln (1 : Fin n) a 0 ∈ B)) (decide (ln (1 : Fin n) a 1 ∈ B))
    (decide (ln (1 : Fin n) a 2 ∈ B)) (decide (ln (1 : Fin n) a 3 ∈ B)) (by simp) (by simp) (by simp) (by simp)
  have h4 : B.card ≤ ((List.range 4).filter fun i => m.testBit i).length := by
    have h5 : B ⊆ (((List.range 4).filter fun i => m.testBit i).map (ln (1 : Fin n) a)).toFinset := by
      intro x hx
      have hx' := hx
      rw [h3, mem_img] at hx'
      obtain ⟨j, hj, rfl⟩ := hx'
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨j, List.mem_filter.2 ⟨List.mem_range.2 ?_, hj⟩, rfl⟩
      by_contra h4
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_of_not_lt h4)))] at hj
      exact absurd hj (by simp)
    refine (Finset.card_le_card h5).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map]
  have h5 : m = 11 ∨ m = 13 ∨ m = 7 ∨ m = 15 ∨ m = 14 := by
    have h6 : 3 ≤ ((List.range 4).filter fun i => m.testBit i).length := hc.trans h4
    clear h4 h3 h2 h1 hln ha hc
    revert h6
    interval_cases m <;> decide
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · exact ⟨a, 0, by norm_num, h3⟩
  · exact ⟨a, 1, by norm_num, h3⟩
  · exact ⟨a, 2, by norm_num, h3⟩
  · exact ⟨a, 3, by norm_num, h3⟩
  · refine ⟨a + 1, 2, by norm_num, ?_⟩
    have h6 := gi_ln (1 : Fin n) a 1 2 (by norm_num)
    rw [one_smul] at h6
    rw [← h6, h3]; rfl

theorem tiny {n : Nat} (hn : n ≤ 4) (F : Finset (Finset (Fin n))) (h3 : ∀ B ∈ F, B.Nonempty → 3 ≤ B.card)
    (hne : ∃ B ∈ F, B.Nonempty) : ∃ x, (Generated F).card ≤ 2 * frequency F x := by
  obtain ⟨g, hg, hgn⟩ := hne
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by norm_num) (h3 g hg hgn))
  refine two_pt F g hg p q hp hq fun B hB x hxB _ => ?_
  by_contra h
  rw [not_or] at h
  have h1 := h3 B hB ⟨x, hxB⟩
  have h2 : (insert p (insert q B)).card = B.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, h.1]), Finset.card_insert_of_notMem h.2]
  have h4 := Finset.card_le_univ (insert p (insert q B))
  rw [Fintype.card_fin] at h4
  omega

/-- the theorem for one length out of the tree -/
theorem from_tree (n N L p : Nat) (hN : N ≠ 0 → N = n) (hL : L ≤ n) (hS : n ≤ 4 ∨ SV N L (2 ^ (4 * p)) 0)
    (F0 : Finset (Finset (Fin n))) (hne : ∃ B ∈ F0, B.Nonempty) (hs : ∀ B ∈ F0, SpanFour B) :
    ∃ x : Fin n, (Generated F0).card ≤ 2 * frequency F0 x := by
  obtain ⟨F, hFs, hG, irr⟩ := min_fam F0
  have hf : ∀ x, frequency F0 x = frequency F x := fun x => by unfold frequency; rw [hG]
  simp only [hf, ← hG]
  have hne' : ∃ B ∈ F, B.Nonempty := by
    obtain ⟨B, hB, x, hx⟩ := hne
    have h1 : B ∈ Generated F := by
      rw [hG, mem_gen]; exact fun y hy => ⟨B, hB, subset_rfl, hy⟩
    obtain ⟨C, hC, _, hxC⟩ := (mem_gen F B).1 h1 x hx
    exact ⟨C, hC, x, hxC⟩
  by_cases h2 : ∃ g ∈ F, g.Nonempty ∧ g.card ≤ 2
  · obtain ⟨g, hg, h3, h4⟩ := h2
    exact small_two F g hg h3 h4
  have h3 : ∀ B ∈ F, B.Nonempty → 3 ≤ B.card := by
    intro B hB hBn
    by_contra h4
    exact h2 ⟨B, hB, hBn, by omega⟩
  rcases hS with hS | hS
  · exact tiny hS F h3 hne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨_, _, x, _⟩ := hne
    exact x.elim0
  haveI : NeZero n := ⟨hn0⟩
  have hv : ∀ i : Nat, (i • (1 : Fin n)).val = i % n := by intro i; exact fin_smul i
  refine all_dirs (1 : Fin n) n N L (Fin.ext (by rw [hv, Nat.mod_self]; rfl)) ?_ hN hL F
    (fun B hB hBn => span_shape B (hs B (hFs hB)) (h3 B hB hBn)) irr p hS hne'
  intro i hi j hj h
  have := congrArg Fin.val h
  rwa [hv, hv, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

def cz0 : List Nat := [
0xcba543011098766400089998c8000,0xba9430110876554000089998c000,0xcba54301109876640008999848000,0xba94301108765540000899984000,
0xcba543100198766400089918c8000,0xba9431001876554000089918c000,0xcba54310019876640008991848000,0xba94310018765540000899184000,
0xcba543100198766400089990c8000,0xba9431001876554000089990c000,0xcba543100198766400089910c8000,0xba9431001876554000089910c000,
0xcba543011098766400089198c8000,0xba9430110876554000089198c000,0xcba54301109876640008919848000,0xba94301108765540000891984000,
0xcba543100198766400089190c8000,0xba9431001876554000089190c000,0xcba54310019876640008919048000,0xba94310018765540000891904000,
0xcba543100198766400089118c8000,0xba9431001876554000089118c000,0xcba54310019876640008911848000,0xba94310018765540000891184000,
0xcba543100198766400089110c8000,0xba9431001876554000089110c000,0xcba54310019876640008911048000,0xba94310018765540000891104000,
0xcba5430110987664000899988a000,0xcba54310019876640008999889000,0xcba54301109876640008999888000,0xcba5430110987664000899980a000,
0xcba54310019876640008999809000,0xcba54301109876640008999808000,0xcba5431001987664000899188a000,0xcba54310019876640008991889000,
0xcba54310019876640008991888000,0xcba5431001987664000899180a000,0xcba54310019876640008991809000,0xcba54310019876640008991808000,
0xcba5431001987664000899908a000,0xcba54310019876640008999089000,0xcba54310019876640008999088000,0xcba5431001987664000899108a000,
0xcba54310019876640008991089000,0xcba54310019876640008991088000,0xcba5430110987664000891988a000,0xcba54310019876640008919889000,
0xcba54301109876640008919888000,0xcba5430110987664000891980a000,0xcba54310019876640008919809000,0xcba54301109876640008919808000,
0xcba5431001987664000891908a000,0xcba54310019876640008919089000,0xcba54310019876640008919088000,0xcba5431001987664000891900a000,
0xcba54310019876640008919009000,0xcba54310019876640008919008000,0xcba5431001987664000891188a000,0xcba54310019876640008911889000,
0xcba54310019876640008911888000,0xcba5431001987664000891180a000,0xcba54310019876640008911809000,0xcba54310019876640008911808000]
theorem kz0 : CK 0 11 (pk cz0) := CK_of4 _ _ cz0 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz1 : List Nat := [
0xcba5431001987664000891108a000,0xcba54310019876640008911089000,0xcba54310019876640008911088000,0xcba5431001987664000891100a000,
0xcba54310019876640008911009000,0xcba54310019876640008911008000,0xcba54301109876640008999882000,0xcba5301109876540008999802000,
0xcba54310019876640008999082000,0xcba54310019876640008991882000,0xcba5310019876540008991802000,0xcba54310019876640008991082000,
0xcba54301109876640008919882000,0xcba5301109876540008919802000,0xcba54310019876640008919082000,0xcba5310019876540008919002000,
0xcba54310019876640008911882000,0xcba5310019876540008911802000,0xcba54310019876640008911082000,0xcba5310019876540008911002000,
0xcba54310019876640008999881000,0xcba54310019876640008999801000,0xcba54310019876640008999081000,0xcba54310019876640008991881000,
0xcba54310019876640008991801000,0xcba54310019876640008991081000,0xcba54310019876640008919881000,0xcba54310019876640008919801000,
0xcba54310019876640008919081000,0xcba4310019876540008919001000,0xcba54310019876640008911881000,0xcba54310019876640008911801000,
0xcba54310019876640008911081000,0xcba4310019876540008911001000,0xcba543011098766400081998c8000,0xba9430110876554000081998c000,
0xcba54301109876640008199848000,0xba94301108765540000819984000,0xcba543100198766400081918c8000,0xba9431001876554000081918c000,
0xcba54310019876640008191848000,0xba94310018765540000819184000,0xcba543100198766400081990c8000,0xba9431001876554000081990c000,
0xcba543100198766400081910c8000,0xba9431001876554000081910c000,0xcba543011098766400081198c8000,0xba9430110876554000081198c000,
0xcba54301109876640008119848000,0xba94301108765540000811984000,0xcba543100198766400081190c8000,0xba9431001876554000081190c000,
0xcba54310019876640008119048000,0xba94310018765540000811904000,0xcba543100198766400081118c8000,0xba9431001876554000081118c000,
0xcba54310019876640008111848000,0xba94310018765540000811184000,0xcba543100198766400081110c8000,0xba9431001876554000081110c000,
0xcba54310019876640008111048000,0xba94310018765540000811104000,0xcba5430110987664000819988a000,0xcba54310019876640008199889000]
theorem kz1 : CK 0 11 (pk cz1) := CK_of4 _ _ cz1 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz2 : List Nat := [
0xcba54301109876640008199888000,0xcba5430110987664000819980a000,0xcba54310019876640008199809000,0xcba54301109876640008199808000,
0xcba5431001987664000819188a000,0xcba54310019876640008191889000,0xcba54310019876640008191888000,0xcba5431001987664000819180a000,
0xcba54310019876640008191809000,0xcba54310019876640008191808000,0xcba5431001987664000819908a000,0xcba54310019876640008199089000,
0xcba54310019876640008199088000,0xcba5431001987664000819108a000,0xcba54310019876640008191089000,0xcba54310019876640008191088000,
0xcba5430110987664000811988a000,0xcba54310019876640008119889000,0xcba54301109876640008119888000,0xcba5430110987664000811980a000,
0xcba54310019876640008119809000,0xcba54301109876640008119808000,0xcba5431001987664000811908a000,0xcba54310019876640008119089000,
0xcba54310019876640008119088000,0xcba5431001987664000811900a000,0xcba54310019876640008119009000,0xcba54310019876640008119008000,
0xcba5431001987664000811188a000,0xcba54310019876640008111889000,0xcba54310019876640008111888000,0xcba5431001987664000811180a000,
0xcba54310019876640008111809000,0xcba54310019876640008111808000,0xcba5431001987664000811108a000,0xcba54310019876640008111089000,
0xcba54310019876640008111088000,0xcba5431001987664000811100a000,0xcba54310019876640008111009000,0xcba54310019876640008111008000,
0xcba54301109876640008199882000,0xcba5301109876540008199802000,0xcba54310019876640008199082000,0xcba54310019876640008191882000,
0xcba5310019876540008191802000,0xcba54310019876640008191082000,0xcba54301109876640008119882000,0xcba5301109876540008119802000,
0xcba54310019876640008119082000,0xcba5310019876540008119002000,0xcba54310019876640008111882000,0xcba5310019876540008111802000,
0xcba54310019876640008111082000,0xcba5310019876540008111002000,0xcba54310019876640008199881000,0xcba54310019876640008199801000,
0xcba54310019876640008199081000,0xcba54310019876640008191881000,0xcba54310019876640008191801000,0xcba54310019876640008191081000,
0xcba54310019876640008119881000,0xcba54310019876640008119801000,0xcba54310019876640008119081000,0xcba4310019876540008119001000]
theorem kz2 : CK 0 11 (pk cz2) := CK_of4 _ _ cz2 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz3 : List Nat := [
0xcba54310019876640008111881000,0xcba54310019876640008111801000,0xcba54310019876640008111081000,0xcba4310019876540008111001000,
0xba543001198765400009918c8000,0xa9430011876544000009918c000,0xba5430011987654000099188a000,0xba54300119876540000991889000,
0xba54300119876540000991888000,0xba54300119876540000991882000,0xba54300119876540000991881000,0xba54300119876540000991848000,
0xa94300118765440000099184000,0xba5430011987654000099180a000,0xba54300119876540000991809000,0xba54300119876540000991808000,
0xba5300119876440000991802000,0xba54300119876540000991801000,0xba543001198765400009910c8000,0xa9430011876544000009910c000,
0xba5430011987654000099108a000,0xba54300119876540000991089000,0xba54300119876540000991088000,0xba54300119876540000991082000,
0xba54300119876540000991081000,0xba543001198765400009118c8000,0xa9430011876544000009118c000,0xba5430011987654000091188a000,
0xba54300119876540000911889000,0xba54300119876540000911888000,0xba54300119876540000911882000,0xba54300119876540000911881000,
0xba54300119876540000911848000,0xa94300118765440000091184000,0xba5430011987654000091180a000,0xba54300119876540000911809000,
0xba54300119876540000911808000,0xba5300119876440000911802000,0xba54300119876540000911801000,0xba543001198765400009110c8000,
0xa9430011876544000009110c000,0xba5430011987654000091108a000,0xba54300119876540000911089000,0xba54300119876540000911088000,
0xba54300119876540000911082000,0xba54300119876540000911081000,0xba54300119876540000911048000,0xa94300118765440000091104000,
0xba5430011987654000091100a000,0xba54300119876540000911009000,0xba54300119876540000911008000,0xba5300119876440000911002000,
0xba4300119876440000911001000,0xba543001198765400001918c8000,0xa9430011876544000001918c000,0xba5430011987654000019188a000,
0xba54300119876540000191889000,0xba54300119876540000191888000,0xba54300119876540000191882000,0xba54300119876540000191881000,
0xba54300119876540000191848000,0xa94300118765440000019184000,0xba5430011987654000019180a000,0xba54300119876540000191809000]
theorem kz3 : CK 0 11 (pk cz3) := CK_of4 _ _ cz3 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz4 : List Nat := [
0xba54300119876540000191808000,0xba5300119876440000191802000,0xba54300119876540000191801000,0xba543001198765400001910c8000,
0xa9430011876544000001910c000,0xba5430011987654000019108a000,0xba54300119876540000191089000,0xba54300119876540000191088000,
0xba54300119876540000191082000,0xba54300119876540000191081000,0xba543001198765400001118c8000,0xa9430011876544000001118c000,
0xba5430011987654000011188a000,0xba54300119876540000111889000,0xba54300119876540000111888000,0xba54300119876540000111882000,
0xba54300119876540000111881000,0xba54300119876540000111848000,0xa94300118765440000011184000,0xba5430011987654000011180a000,
0xba54300119876540000111809000,0xba54300119876540000111808000,0xba5300119876440000111802000,0xba54300119876540000111801000,
0xba543001198765400001110c8000,0xa9430011876544000001110c000,0xba5430011987654000011108a000,0xba54300119876540000111089000,
0xba54300119876540000111088000,0xba54300119876540000111082000,0xba54300119876540000111081000,0xba54300119876540000111048000,
0xa94300118765440000011104000,0xba5430011987654000011100a000,0xba54300119876540000111009000,0xba54300119876540000111008000,
0xba5300119876440000111002000,0xba4300119876440000111001000,0xcba54301019876640008893888000,0xcba54301009876640008893808000,
0xcba54301019876640008893088000,0xcba54301019876640008813888000,0xcba54301009876640008813808000,0xcba54301019876640008813088000,
0xcba54301019876640008813008000,0xcba54300109876640008093888000,0xcba54300109876640008093808000,0xcba54300109876640008093088000,
0xcba54300109876640008013888000,0xcba54300109876640008013808000,0xcba54300109876640008013088000,0xcba54300119876640008013008000,
0xdcb54310201a98766500aaa889a8000,0xdcb54310201a987665002aa889a8000,0xcba43101009876555000aaa889a000,0xcba431010098765550002aa889a000,
0xdcb54310201a98766500aaa88928000,0xdcb54310201a987665002aa88928000,0xcba43101009876555000aaa8892000,0xcba431010098765550002aa8892000,
0xdcb54310201a98766500aaa881a8000,0xdcb54310201a987665002aa881a8000,0xcba43101009876555000aaa881a000,0xcba431010098765550002aa881a000]
theorem kz4 : CK 0 11 (pk cz4) := CK_of4 _ _ cz4 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz5 : List Nat := [
0xdcb54310201a98766500aaa88128000,0xdcb54310201a987665002aa88128000,0xcba43101009876555000aaa8812000,0xcba431010098765550002aa8812000,
0xdcb54310201a98766500aa2889a8000,0xdcb54310201a987665002a2889a8000,0xcba43101009876555000aa2889a000,0xcba431010098765550002a2889a000,
0xdcb54310201a98766500aa288928000,0xdcb54310201a987665002a288928000,0xcba43101009876555000aa28892000,0xcba431010098765550002a28892000,
0xdcb54310201a98766500aa2881a8000,0xdcb54310201a987665002a2881a8000,0xcba43101009876555000aa2881a000,0xcba431010098765550002a2881a000,
0xdcb54310201a98766500aa288128000,0xdcb54310201a987665002a288128000,0xcba43101009876555000aa28812000,0xcba431010098765550002a28812000,
0xdcb54310001a98766500a8a889a8000,0xdcb54310001a9876650028a889a8000,0xba943011087655400008a889a000,0xdcb54310001a98766500a8a88928000,
0xdcb54310001a9876650028a88928000,0xba943011087655400008a8892000,0xdcb54310001a98766500a8a881a8000,0xdcb54310001a9876650028a881a8000,
0xba943011087655400008a881a000,0xdcb54310001a98766500a8a88128000,0xdcb54310001a9876650028a88128000,0xba943011087655400008a8812000,
0xdcb54310001a98766500a82889a8000,0xdcb54310001a98766500282889a8000,0xba9430110876554000082889a000,0xdcb54310001a98766500a8288928000,
0xdcb54310001a9876650028288928000,0xba94301108765540000828892000,0xdcb54310001a98766500a82881a8000,0xdcb54310001a98766500282881a8000,
0xba9430110876554000082881a000,0xdcb54310001a98766500a8288128000,0xdcb54310001a9876650028288128000,0xba94301108765540000828812000,
0xdcb54310201a98766500a2a889a8000,0xdcb54310201a9876650022a889a8000,0xcba43101009876555000a2a889a000,0xcba4310100987655500022a889a000,
0xdcb54310201a98766500a2a88928000,0xdcb54310201a9876650022a88928000,0xcba43101009876555000a2a8892000,0xcba4310100987655500022a8892000,
0xdcb54310201a98766500a2a881a8000,0xdcb54310201a9876650022a881a8000,0xcba43101009876555000a2a881a000,0xcba4310100987655500022a881a000,
0xdcb54310201a98766500a2a88128000,0xdcb54310201a9876650022a88128000,0xcba43101009876555000a2a8812000,0xcba4310100987655500022a8812000,
0xdcb54310201a98766500a22889a8000,0xdcb54310201a98766500222889a8000,0xcba43101009876555000a22889a000,0xcba43101009876555000222889a000]
theorem kz5 : CK 0 11 (pk cz5) := CK_of4 _ _ cz5 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz6 : List Nat := [
0xdcb54310201a98766500a2288928000,0xdcb54310201a9876650022288928000,0xcba43101009876555000a228892000,0xcba431010098765550002228892000,
0xdcb54310201a98766500a22881a8000,0xdcb54310201a98766500222881a8000,0xcba43101009876555000a22881a000,0xcba43101009876555000222881a000,
0xdcb54310201a98766500a2288128000,0xdcb54310201a9876650022288128000,0xcba43101009876555000a228812000,0xcba431010098765550002228812000,
0xdcb54310001a9876650089a889a8000,0xba543011098765400009a889a000,0xba943011087655400009a889a000,0xdcb54310001a9876650089a88928000,
0xba543011098765400009a8892000,0xba943011087655400009a8892000,0xdcb54310001a9876650089a881a8000,0xba543011098765400009a881a000,
0xba943011087655400009a881a000,0xdcb54310001a9876650089a88128000,0xba543011098765400009a8812000,0xba943011087655400009a8812000,
0xdcb54310001a98766500892889a8000,0xba5430110987654000092889a000,0xba9430110876554000092889a000,0xdcb54310001a9876650089288928000,
0xba54301109876540000928892000,0xba94301108765540000928892000,0xdcb54310001a98766500892881a8000,0xba5430110987654000092881a000,
0xba9430110876554000092881a000,0xdcb54310001a9876650089288128000,0xba54301109876540000928812000,0xba94301108765540000928812000,
0xcba5431001987664000883a889000,0xcba5431001987664000883a881000,0xcba54310019876640008832889000,0xcba54310019876640008832881000,
0xcba54300019876640008083a88000,0xcba54300109876640008083288000,0xcba5431001987664000803a889000,0xcba5431001987664000803a881000,
0xba5430110987654000032889a000,0xba54301109876540000328892000,0xba5430110987654000032881a000,0xba54301109876540000328812000,
0xdcb54310001a9876650081a889a8000,0xba543011098765400001a889a000,0xba943011087655400001a889a000,0xdcb54310001a9876650081a88928000,
0xba543011098765400001a8892000,0xba943011087655400001a8892000,0xdcb54310001a9876650081a881a8000,0xba543011098765400001a881a000,
0xba943011087655400001a881a000,0xdcb54310001a9876650081a88128000,0xba543011098765400001a8812000,0xba943011087655400001a8812000,
0xdcb54310001a98766500812889a8000,0xba5430110987654000012889a000,0xba9430110876554000012889a000,0xdcb54310001a9876650081288928000]
theorem kz6 : CK 0 11 (pk cz6) := CK_of4 _ _ cz6 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz7 : List Nat := [
0xba54301109876540000128892000,0xba94301108765540000128892000,0xdcb54310001a98766500812881a8000,0xba5430110987654000012881a000,
0xba9430110876554000012881a000,0xdcb54310001a9876650081288128000,0xba54301109876540000128812000,0xba94301108765540000128812000,
0xcba543100198766400088aaa89000,0xcba543100198766400088aaa81000,0xcba543100198766400088a2a89000,0xcba543100198766400088a2a81000,
0xba543010198765400008aaa89000,0xba543010198765400008aaa81000,0xba543010198765400008a2a89000,0xba543010198765400008a2a81000,
0xcba5431001987664000882aa89000,0xcba5431001987664000882aa81000,0xcba54310019876640008822a89000,0xcba54310019876640008822a81000,
0xba5430101987654000082aa89000,0xba5430101987654000082aa81000,0xba54301019876540000822a89000,0xba54301019876540000822a81000,
0xba54301019876540000aaa89a000,0xba54301019876540000aaa892000,0xba54301019876540000aaa81a000,0xba54301019876540000aaa812000,
0xba54301019876540000a2a89a000,0xba54301019876540000a2a892000,0xba54301019876540000a2a81a000,0xba54301019876540000a2a812000,
0xba543010198765400002aa89a000,0xba543010198765400002aa892000,0xba543010198765400002aa81a000,0xba543010198765400002aa812000,
0xba5430101987654000022a89a000,0xba5430101987654000022a892000,0xba5430101987654000022a81a000,0xba5430101987654000022a812000,
0xcba543100198766400088aa289000,0xcba543100198766400088aa281000,0xcba543100198766400088a2289000,0xcba543100198766400088a2281000,
0xba543010198765400008aa289000,0xba543010198765400008aa281000,0xba543010198765400008a2289000,0xba543010198765400008a2281000,
0xcba5431001987664000882a289000,0xcba5431001987664000882a281000,0xcba54310019876640008822289000,0xcba54310019876640008822281000,
0xba5430101987654000082a289000,0xba5430101987654000082a281000,0xba54301019876540000822289000,0xba54301019876540000822281000,
0xcba543100198766400080aa289000,0xcba543100198766400080aa281000,0xba54301019876540000a2289a000,0xba54301019876540000a22892000,
0xba54301019876540000a2281a000,0xba54301019876540000a22812000,0xcba5431001987664000802a289000,0xcba5431001987664000802a281000]
theorem kz7 : CK 0 11 (pk cz7) := CK_of4 _ _ cz7 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz8 : List Nat := [
0xba5430101987654000022289a000,0xba54301019876540000222892000,0xba5430101987654000022281a000,0xba54301019876540000222812000,
0xcba54301109876640008989a48000,0xba943011087655400008989a4000,0xcba54301109876640008989248000,0xba94301108765540000898924000,
0xcba54301109876640008189a48000,0xba943011087655400008189a4000,0xcba54301109876640008189248000,0xba94301108765540000818924000,
0xcba5430101987664000981a488000,0xcba5430101987664000981a408000,0xcba5430101987664000181a488000,0xcba5430101987664000181a408000,
0xcba54310019876640008981248000,0xba94310018765540000898124000,0xcba54310019876640008181248000,0xba94310018765540000818124000,
0xba54300109876540000981248000,0xa94300108765440000098124000,0xba54300109876540000181248000,0xa94300108765440000018124000,
0xcba54301109876640008989a8a000,0xcba54310019876640008989a89000,0xcba54301109876640008989a88000,0xcba54301109876640008989a0a000,
0xcba54310019876640008989a09000,0xcba54301109876640008989a08000,0xcba5430110987664000898928a000,0xcba54310019876640008989289000,
0xcba54301109876640008989288000,0xcba5430110987664000898920a000,0xcba54310019876640008989209000,0xcba54301109876640008989208000,
0xcba54310019876640008981a8a000,0xcba54310019876640008981a89000,0xcba54310019876640008981a88000,0xcba54310019876640008981a0a000,
0xcba54310019876640008981a09000,0xcba54310019876640008981a08000,0xcba5431001987664000898128a000,0xcba54310019876640008981289000,
0xcba54310019876640008981288000,0xcba5431001987664000898120a000,0xcba54310019876640008981209000,0xcba54310019876640008981208000,
0xcba54301109876640008189a8a000,0xcba54310019876640008189a89000,0xcba54301109876640008189a88000,0xcba54301109876640008189a0a000,
0xcba54310019876640008189a09000,0xcba54301109876640008189a08000,0xcba5430110987664000818928a000,0xcba54310019876640008189289000,
0xcba54301109876640008189288000,0xcba5430110987664000818920a000,0xcba54310019876640008189209000,0xcba54301109876640008189208000,
0xcba54310019876640008181a8a000,0xcba54310019876640008181a89000,0xcba54310019876640008181a88000,0xcba54310019876640008181a0a000]
theorem kz8 : CK 0 11 (pk cz8) := CK_of4 _ _ cz8 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz9 : List Nat := [
0xcba54310019876640008181a09000,0xcba54310019876640008181a08000,0xcba5431001987664000818128a000,0xcba54310019876640008181289000,
0xcba54310019876640008181288000,0xcba5431001987664000818120a000,0xcba54310019876640008181209000,0xcba54310019876640008181208000,
0xba54300109876540000981a8a000,0xba54300119876540000981a89000,0xba54300109876540000981a88000,0xba54300109876540000981a0a000,
0xba54300119876540000981a09000,0xba54300109876540000981a08000,0xba5430010987654000098128a000,0xba54300119876540000981289000,
0xba54300109876540000981288000,0xba5430010987654000098120a000,0xba54300119876540000981209000,0xba54300109876540000981208000,
0xba54300109876540000181a8a000,0xba54300119876540000181a89000,0xba54300109876540000181a88000,0xba54300109876540000181a0a000,
0xba54300119876540000181a09000,0xba54300109876540000181a08000,0xba5430010987654000018128a000,0xba54300119876540000181289000,
0xba54300109876540000181288000,0xba5430010987654000018120a000,0xba54300119876540000181209000,0xba54300109876540000181208000,
0xcba54301109876640008989a82000,0xcba5301109876540008989a02000,0xcba54301109876640008989282000,0xcba5301109876540008989202000,
0xcba54301109876640008189a82000,0xcba5301109876540008189a02000,0xcba54301109876640008189282000,0xcba5301109876540008189202000,
0xcba5430101987664000981a828000,0xcba5430101987664000981a028000,0xcba5430101987664000181a828000,0xcba5430101987664000181a028000,
0xcba54310019876640008981282000,0xcba5310019876540008981202000,0xcba54310019876640008181282000,0xcba5310019876540008181202000,
0xba54300109876540000981282000,0xba5300109876440000981202000,0xba54300109876540000181282000,0xba5300109876440000181202000,
0xcba54310019876640008989a81000,0xcba54310019876640008989a01000,0xcba54310019876640008989281000,0xcba54310019876640008989201000,
0xcba54310019876640008981a81000,0xcba54310019876640008981a01000,0xcba54310019876640008981281000,0xcba54310019876640008981201000,
0xcba54310019876640008189a81000,0xcba54310019876640008189a01000,0xcba54310019876640008189281000,0xcba54310019876640008189201000]
theorem kz9 : CK 0 11 (pk cz9) := CK_of4 _ _ cz9 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz10 : List Nat := [
0xcba54310019876640008181a81000,0xcba54310019876640008181a01000,0xcba54310019876640008181281000,0xcba54310019876640008181201000,
0xba54300119876540000981a81000,0xba54300119876540000981a01000,0xba54300119876540000981281000,0xba54300119876540000981201000,
0xba54300119876540000181a81000,0xba54300119876540000181a01000,0xba54300119876540000181281000,0xba54300119876540000181201000,
0xcba54301019876640008883a88000,0xcba54301009876640008883a08000,0xcba54301019876640008883288000,0xcba54301009876640008883208000,
0xcba54300019876640008083a08000,0xcba54300109876640008083208000,0xcba54310019876640008c09a48000,0xba943100187655400008c09a4000,
0xcba54310019876640008c09248000,0xba943100187655400008c0924000,0xcba54310019876640008c01a48000,0xba943100187655400008c01a4000,
0xcba54310019876640008c01248000,0xba943100187655400008c0124000,0xba54300109876540000c01a48000,0xa943001087654400000c01a4000,
0xba54300109876540000c01248000,0xa943001087654400000c0124000,0xcba5430101987664000a09a488000,0xcba5430101987664000a09a408000,
0xcba5431001987664000a092488000,0xba94310018765540000a09248000,0xcba5431001987664000a092408000,0xa983100176544400000a0924000,
0xcba5430101987664000a01a488000,0xcba5430101987664000a01a408000,0xcba5431001987664000a012488000,0xba94310018765540000a01248000,
0xcba5431001987664000a012408000,0xa983100176544400000a0124000,0xcba54310019876640008909a48000,0xba943100187655400008909a4000,
0xcba54310019876640008909248000,0xba94310018765540000890924000,0xcba54310019876640008901a48000,0xba943100187655400008901a4000,
0xcba54310019876640008901248000,0xba94310018765540000890124000,0xba54300109876540000901a48000,0xa943001087654400000901a4000,
0xba54300109876540000901248000,0xa94300108765440000090124000,0xcba5430101987664000809a488000,0xcba5430101987664000809a408000,
0xcba54301019876640008092488000,0xba94301008765540000809248000,0xcba54301019876640008092408000,0xa98301007654440000080924000,
0xcba5430101987664000801a488000,0xcba5430101987664000801a408000,0xcba54301019876640008012488000,0xba94301008765540000801248000]
theorem kz10 : CK 0 11 (pk cz10) := CK_of4 _ _ cz10 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz11 : List Nat := [
0xcba54301019876640008012408000,0xa98301007654440000080124000,0xba5430101987654000409a488000,0xba5430101987654000409a408000,
0xcba54310019876640008409248000,0xba94310018765540000840924000,0xba5430101987654000401a488000,0xba5430101987654000401a408000,
0xcba54310019876640008401248000,0xba94310018765540000840124000,0xa54300109876440000401248000,0x94300108765340000040124000,
0xcba5430101987664000209a488000,0xcba5430101987664000209a408000,0xcba54310019876640002092488000,0xba94310018765540000209248000,
0xcba54310019876640002092408000,0xa98310017654440000020924000,0xcba5430101987664000201a488000,0xcba5430101987664000201a408000,
0xcba54310019876640002012488000,0xba94310018765540000201248000,0xcba54310019876640002012408000,0xa98310017654440000020124000,
0xca5430101987654000109a488000,0xca5430101987654000109a408000,0xcba54310019876640008109248000,0xba94310018765540000810924000,
0xca5430101987654000101a488000,0xca5430101987654000101a408000,0xcba54310019876640008101248000,0xba94310018765540000810124000,
0xb54300109876440000101248000,0xa4300108765340000010124000,0xcba5430101987664000c09a8a8000,0xcba5430101987664000c09a828000,
0xcba5430101987664000a09a8a8000,0xcba5430101987664000a09a828000,0xcba5430101987664000909a8a8000,0xcba5430101987664000909a828000,
0xcba5430101987664000809a8a8000,0xcba5430101987664000809a828000,0xba5430101987654000409a8a8000,0xba5430101987654000409a828000,
0xcba5430101987664000209a8a8000,0xcba5430101987664000209a828000,0xca5430101987654000109a8a8000,0xca5430101987654000109a828000,
0xcb54300101a9876550009a89998000,0xba4300101987654500009a8999000,0xcb54300101a9876550009a89918000,0xba4300101987654500009a8991000,
0xcb54300101a9876550009a89198000,0xba4300101987654500009a8919000,0xcb54300101a9876550009a89118000,0xba4300101987654500009a8911000,
0xcba54310019876640008c09a88000,0xcba5430101987664000a09a889000,0xcba5430101987664000a09a881000,0xcba54310019876640008909a88000,
0xcba5430101987664000809a889000,0xcba5430101987664000809a881000,0xcba54310019876640008409a88000,0xcba5430101987664000209a889000]
theorem kz11 : CK 0 11 (pk cz11) := CK_of4 _ _ cz11 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz12 : List Nat := [
0xcba5430101987664000209a881000,0xcba54310019876640008109a88000,0xcb54300110a9876550009a81998000,0xba4300110987654500009a8199000,
0xcb54300110a9876550009a81918000,0xba4300110987654500009a8191000,0xcb54300110a9876550009a81198000,0xba4300110987654500009a8119000,
0xcb54300110a9876550009a81118000,0xba4300110987654500009a8111000,0xcba54310019876640008c0928a000,0xcba54310019876640008c09282000,
0xcba5431001987664000a0928a8000,0xba94310018765540000a0928a000,0xcba5431001987664000a092828000,0xba94310018765540000a09282000,
0xcba5431001987664000890928a000,0xcba54310019876640008909282000,0xcba543010198766400080928a8000,0xba9430100876554000080928a000,
0xcba54301019876640008092828000,0xba94301008765540000809282000,0xcba5431001987664000840928a000,0xcba54310019876640008409282000,
0xcba543100198766400020928a8000,0xba9431001876554000020928a000,0xcba54310019876640002092828000,0xba94310018765540000209282000,
0xcba5431001987664000810928a000,0xcba54310019876640008109282000,0xcb54300101a9876550009289998000,0xba430010198765450000928999000,
0xcb54300101a9876550009289918000,0xba430010198765450000928991000,0xcb54300101a9876550009289198000,0xba430010198765450000928919000,
0xcb54300101a9876550009289118000,0xba430010198765450000928911000,0xcba54310019876640008c09288000,0xcba5431001987664000a092889000,
0xcba5431001987664000a092881000,0xcba54310019876640008909288000,0xcba54301019876640008092889000,0xcba54301019876640008092881000,
0xcba54310019876640008409288000,0xcba54310019876640002092889000,0xcba54310019876640002092881000,0xcba54310019876640008109288000,
0xcb54300110a9876550009281998000,0xba430011098765450000928199000,0xcb54300110a9876550009281918000,0xba430011098765450000928191000,
0xcb54300110a9876550009281198000,0xba430011098765450000928119000,0xcb54300110a9876550009281118000,0xba430011098765450000928111000,
0xcba5431001987664000c809a0a000,0xcba5431001987664000c809a09000,0xcba5431001987664000c809a08000,0xcba5431101987664000aa09a0a000,
0xcba5431101987664000aa09a09000,0xcba5431101987664000aa09a08000,0xcba5431001987664000a809a0a000,0xcba5431001987664000a809a09000]
theorem kz12 : CK 0 11 (pk cz12) := CK_of4 _ _ cz12 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz13 : List Nat := [
0xcba5431001987664000a809a08000,0xcba54311019876640009a09a0a000,0xcba54311019876640009a09a09000,0xcba54311019876640009a09a08000,
0xcba54310019876640009809a0a000,0xcba54310019876640009809a09000,0xcba54310019876640009809a08000,0xcba54310019876640008c09a0a000,
0xcba54310019876640008c09a09000,0xcba54310019876640008c09a08000,0xcba54311019876640008a09a0a000,0xcba54311019876640008a09a09000,
0xcba54311019876640008a09a08000,0xcba54310019876640008909a0a000,0xcba54310019876640008909a09000,0xcba54310019876640008909a08000,
0xcba54310019876640008809a0a000,0xcba54310019876640008809a09000,0xcba54310019876640008809a08000,0xcba5310019876540008c09a02000,
0xcba5430101987664000a09a028000,0xcba5310019876540008909a02000,0xcba5430101987664000809a028000,0xcba5431001987664000c809a01000,
0xcba5431101987664000aa09a01000,0xcba5431001987664000a809a01000,0xcba54311019876640009a09a01000,0xcba54310019876640009809a01000,
0xcba54310019876640008c09a01000,0xcba54311019876640008a09a01000,0xcba54310019876640008909a01000,0xcba54310019876640008809a01000,
0xcba5431001987664000c80920a000,0xcba5431001987664000c809209000,0xcba5431001987664000c809208000,0xcba5431101987664000aa0920a000,
0xcba5431101987664000aa09209000,0xcba5431101987664000aa09208000,0xcba5431001987664000a80920a000,0xcba5431001987664000a809209000,
0xcba5431001987664000a809208000,0xcba54311019876640009a0920a000,0xcba54311019876640009a09209000,0xcba54311019876640009a09208000,
0xcba5431001987664000980920a000,0xcba54310019876640009809209000,0xcba54310019876640009809208000,0xcba54310019876640008c0920a000,
0xcba54310019876640008c09209000,0xcba54310019876640008c09208000,0xcba54311019876640008a0920a000,0xcba54311019876640008a09209000,
0xcba54311019876640008a09208000,0xcba5431001987664000890920a000,0xcba54310019876640008909209000,0xcba54310019876640008909208000,
0xcba5431001987664000880920a000,0xcba54310019876640008809209000,0xcba54310019876640008809208000,0xcba5310019876540008c09202000,
0xcba5431001987664000a092028000,0xba9310018765440000a09202000,0xcba5310019876540008909202000,0xcba54301019876640008092028000]
theorem kz13 : CK 0 11 (pk cz13) := CK_of4 _ _ cz13 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz14 : List Nat := [
0xba9301008765440000809202000,0xcba5431001987664000c809201000,0xcba5431101987664000aa09201000,0xcba5431001987664000a809201000,
0xcba54311019876640009a09201000,0xcba54310019876640009809201000,0xcba54310019876640008c09201000,0xcba54311019876640008a09201000,
0xcba54310019876640008909201000,0xcba54310019876640008809201000,0xba54310019876540004809a0a000,0xba54310019876540004809a09000,
0xba54310019876540004809a08000,0xba5431001987654000480920a000,0xba54310019876540004809209000,0xba54310019876540004809208000,
0xcba54311019876640002a09a0a000,0xcba54311019876640002a09a09000,0xcba54311019876640002a09a08000,0xcba54311019876640002a0920a000,
0xcba54311019876640002a09209000,0xcba54311019876640002a09208000,0xcba54310019876640002809a0a000,0xcba54310019876640002809a09000,
0xcba54310019876640002809a08000,0xcba5431001987664000280920a000,0xcba54310019876640002809209000,0xcba54310019876640002809208000,
0xcba54311019876640001a09a0a000,0xcba54311019876640001a09a09000,0xcba54311019876640001a09a08000,0xcba54311019876640001a0920a000,
0xcba54311019876640001a09209000,0xcba54311019876640001a09208000,0xcba54310019876640001809a0a000,0xcba54310019876640001809a09000,
0xcba54310019876640001809a08000,0xcba5431001987664000180920a000,0xcba54310019876640001809209000,0xcba54310019876640001809208000,
0xba54310019876540004809a01000,0xba54310019876540004809201000,0xcba54311019876640002a09a01000,0xcba54311019876640002a09201000,
0xcba54310019876640002809a01000,0xcba54310019876640002809201000,0xcba54311019876640001a09a01000,0xcba54311019876640001a09201000,
0xcba54310019876640001809a01000,0xcba54310019876640001809201000,0xcba54310019876640008409a0a000,0xcba54310019876640008409a09000,
0xcba54310019876640008409a08000,0xcba5310019876540008409a02000,0xcba54310019876640008409a01000,0xcba5431001987664000840920a000,
0xcba54310019876640008409209000,0xcba54310019876640008409208000,0xcba5310019876540008409202000,0xcba54310019876640008409201000,
0xcba54311019876640008209a0a000,0xcba54311019876640008209a09000,0xcba54311019876640008209a08000,0xcba5311019876540008209a02000]
theorem kz14 : CK 0 11 (pk cz14) := CK_of4 _ _ cz14 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz15 : List Nat := [
0xcba54311019876640008209a01000,0xcba5431201987664000820920a000,0xdcb54301101a98766500a8209209000,0xcba54312019876640008209208000,
0xcba5312019876540008209202000,0xdcb54301101a98766500a8209201000,0xcba4310010987655500082a209a000,0xba4310010987654500002a209a000,
0xcba4310010987655500082a2092000,0xba4310010987654500002a2092000,0xdcb54301101a9876650028209209000,0xdcb54301101a9876650028209201000,
0xcba43100109876555000822209a000,0xba43100109876545000022209a000,0xcba431001098765550008222092000,0xba431001098765450000222092000,
0xcba54311019876640009209a0a000,0xcba54311019876640009209a09000,0xcba54311019876640009209a08000,0xcba543100198766400020920a8000,
0xba9431001876554000020920a000,0xdcb54301101a9876650089209209000,0xcb54300101a9876550009209209000,0xdcb54301101a9876650089209208000,
0xcb54300101a9876550009209208000,0xcba54311019876640001209a0a000,0xcba54311019876640001209a09000,0xcba54311019876640001209a08000,
0xdcb54301101a9876650081209209000,0xcb54300101a9876550001209209000,0xdcb54301101a9876650081209208000,0xcb54300101a9876550001209208000,
0xcba5430101987664000209a028000,0xcba54310019876640002092028000,0xba9310018765440000209202000,0xcba54311019876640009209a01000,
0xdcb54301101a9876650089209201000,0xcb54300101a9876550009209201000,0xcba54311019876640001209a01000,0xdcb54301101a9876650081209201000,
0xcb54300101a9876550001209201000,0xcba54310019876640008109a0a000,0xcba54310019876640008109a09000,0xcba54310019876640008109a08000,
0xcba5310019876540008109a02000,0xcba54310019876640008109a01000,0xcba5431001987664000810920a000,0xcba54310019876640008109209000,
0xcba54310019876640008109208000,0xcba5310019876540008109202000,0xcba54310019876640008109201000,0xcba54301019876640008803a88000,
0xcba54301009876640008803a08000,0xcba54301019876640008803288000,0xcba54301009876640008803208000,0xcba54300119876640008003288000,
0xcba54300119876640008003208000,0xcb54301011a9876550001a0c899000,0xcb54301011a9876550001a0c891000,0xcb54301011a9876550001a0c819000,
0xcb54301011a9876550001a0c811000,0xba94301018765540000c01a0c000,0xba94301018765540000a01a0c000,0xba94301018765540000901a0c000]
theorem kz15 : CK 0 11 (pk cz15) := CK_of4 _ _ cz15 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz16 : List Nat := [
0xba94301018765540000801a0c000,0xa94301018765440000401a0c000,0xba94301018765540000201a0c000,0xb94301018765440000101a0c000,
0xcba5430101987664000c01a8a8000,0xcba5430101987664000a01a8a8000,0xcba5430101987664000901a8a8000,0xcba5430101987664000801a8a8000,
0xba5430101987654000401a8a8000,0xcba5430101987664000201a8a8000,0xca5430101987654000101a8a8000,0xcb54300101a9876550001a89998000,
0xba4300101987654500001a8999000,0xcb54300101a9876550001a89918000,0xba4300101987654500001a8991000,0xcb54300101a9876550001a88999000,
0xcb54300101a9876550001a88991000,0xba543011098765400001a8898000,0xcb54300101a9876550001a88938000,0xba4300101987654500001a8893000,
0xcb54300101a9876550001a88919000,0xcb54300101a9876550001a88911000,0xcb54300101a9876550001a89198000,0xba4300101987654500001a8919000,
0xcb54300101a9876550001a89118000,0xba4300101987654500001a8911000,0xcba5430101987664000c01a881000,0xcba5430101987664000a01a881000,
0xcba5430101987664000901a881000,0xcba5430101987664000801a881000,0xba5430101987654000401a881000,0xcba5430101987664000201a881000,
0xca5430101987654000101a881000,0xcba54310019876640008c01a0a000,0xcba54310019876640008c01a09000,0xcba54310019876640008c01a08000,
0xba54300109876540000c01a0a000,0xba54300119876540000c01a09000,0xba54300109876540000c01a08000,0xcba5430101987664000a01a0a8000,
0xcba5431011987664000a01a09a000,0xcba5431011987664000a01a099000,0xcba5431011987664000a01a098000,0xcba5430101987664000a01a08a000,
0xcba5430101987664000a01a089000,0xcba5430101987664000a01a088000,0xcba5430101987664000901a0a8000,0xcba54310019876640008901a09000,
0xcba54310019876640008901a08000,0xba54300119876540000901a09000,0xba54300109876540000901a08000,0xcba5430101987664000801a0a8000,
0xcba5430111987664000801a09a000,0xcba5430111987664000801a099000,0xcba5430111987664000801a098000,0xcba5430101987664000801a08a000,
0xcba5430101987664000801a089000,0xcba5430101987664000801a088000,0xcba5431011987664000a01a092000,0xcba5430101987664000a01a082000,
0xcb75430011a98664000901a082000,0xcba5430111987664000801a092000,0xcba5430101987664000801a082000,0xcba5431011987664000a01a091000]
theorem kz16 : CK 0 11 (pk cz16) := CK_of4 _ _ cz16 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz17 : List Nat := [
0xcba5430101987664000a01a081000,0xcb75430011a98664000901a081000,0xcba5430111987664000801a091000,0xcba5430101987664000801a081000,
0xba5430101987654000401a0a8000,0xcba5430101987664000201a0a8000,0xca5430101987654000101a0a8000,0xcba54310019876640008401a09000,
0xcba54310019876640008401a08000,0xa54300119876440000401a09000,0xa54300109876440000401a08000,0xcba5431011987664000201a09a000,
0xcba5431011987664000201a099000,0xcba5431011987664000201a098000,0xcba5431011987664000201a092000,0xcba5431011987664000201a091000,
0xcba5430101987664000201a08a000,0xcba5430101987664000201a089000,0xcba5430101987664000201a088000,0xcba5430101987664000201a082000,
0xcba5430101987664000201a081000,0xcba54310019876640008101a09000,0xcba54310019876640008101a08000,0xb54300119876440000101a09000,
0xb54300109876440000101a08000,0xba54301109876540000128a48000,0xa943011087654400000128a4000,0xba54301109876540000128a8a000,
0xcb54300101a987655000128a899000,0xcb54300101a987655000128a891000,0xba54301109876540000128a88000,0xba54301109876540000128a0a000,
0xba94301008765540000c0128a000,0xba94310018765540000a0128a000,0xba9430100876554000090128a000,0xba9430100876554000080128a000,
0xa9430100876544000040128a000,0xba9431001876554000020128a000,0xb9430100876544000010128a000,0xba54301109876540000128a08000,
0xcb54300101a9876550001289998000,0xba430010198765450000128999000,0xcb54300101a9876550001289198000,0xba430010198765450000128919000,
0xcb54300101a9876550001288999000,0xcb54300101a9876550001288991000,0xba54301109876540000128898000,0xcb54300101a9876550001288199000,
0xcb54300101a9876550001288191000,0xba54301109876540000128818000,0xcb54300101a987655000128a838000,0xba430010098765450000128a83000,
0xba54301109876540000128a82000,0xcb54300101a987655000128a038000,0xba6300119875440000128a02000,0xba5301109876440000128a02000,
0xcb54300101a9876550001288938000,0xba430010198765450000128893000,0xcb54300101a9876550001288138000,0xba430010198765450000128813000,
0xcb54300101a987655000128a819000,0xcb54300101a987655000128a811000,0xcb54300101a9876550001289918000,0xba430010198765450000128991000]
theorem kz17 : CK 0 11 (pk cz17) := CK_of4 _ _ cz17 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz18 : List Nat := [
0xcb54300101a9876550001289118000,0xba430010198765450000128911000,0xcb54300101a9876550001288919000,0xcb54300101a9876550001288911000,
0xcb54300101a9876550001288119000,0xcb54300101a9876550001288111000,0xcba54310019876640008c01208000,0xba54300109876540000c01208000,
0xcba5431001987664000a0120c8000,0xba94310018765540000a0120c000,0xcba54310019876640008901208000,0xba54300109876540000901208000,
0xcba543010198766400080120c8000,0xba9430101876554000080120c000,0xba543010198765400040120c8000,0xcba543100198766400020120c8000,
0xca543010198765400010120c8000,0xa9430101876544000040120c000,0xba9431001876554000020120c000,0xb9430101876544000010120c000,
0xcba5430101987664000c0120a8000,0xcba5431001987664000a0120a8000,0xcba543010198766400090120a8000,0xcba543010198766400080120a8000,
0xba543010198765400040120a8000,0xcba543100198766400020120a8000,0xca543010198765400010120a8000,0xba94301008765540000c0120a000,
0xba94310018765540000a0120a000,0xba9430100876554000090120a000,0xba9430100876554000080120a000,0xa9430100876544000040120a000,
0xba9431001876554000020120a000,0xb9430100876544000010120a000,0xcba54310019876640008c01209000,0xba54300119876540000c01209000,
0xcba4310100987655500082aa012000,0xba4301100987654500002aa012000,0xdcb54302011a987665002aa01208000,0xdcb54310001a987665009a01209a000,
0xdcb54310001a987665009a012099000,0xdcb54310001a987665009a012098000,0xdcb54310001a987665009a012092000,0xdcb54310001a987665009a012091000,
0xcba431000198765550009a01209000,0xdcb54302011a9876650089a01208000,0xcb54301010a9876550009a01208000,0xdcb54301001a987665008a01209a000,
0xdcb54301001a987665008a012099000,0xdcb54301001a987665008a012098000,0xdcb54301001a987665008a012092000,0xdcb54301001a987665008a012091000,
0xcba430100198765550008a01209000,0xcba5431001987664000a01208a000,0xcba5431001987664000a012089000,0xcba5431001987664000a012088000,
0xcba5431001987664000a012082000,0xcba5431001987664000a012081000,0xba94310018765540000a01208000,0xcba43101009876555000822a012000,
0xba43011009876545000022a012000,0xdcb54302011a9876650022a01208000,0xdcb54310001a987665001a01209a000,0xdcb54310001a987665001a012099000]
theorem kz18 : CK 0 11 (pk cz18) := CK_of4 _ _ cz18 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz19 : List Nat := [
0xdcb54310001a987665001a012098000,0xdcb54310001a987665001a012092000,0xdcb54310001a987665001a012091000,0xcba431000198765550001a01209000,
0xdcb54302011a9876650081a01208000,0xcb54301010a9876550001a01208000,0xcb54301001a987655000a01209a000,0xcb54301001a987655000a012099000,
0xcb54301001a987655000a012098000,0xcb54301001a987655000a012092000,0xcb54301001a987655000a012091000,0xba430011098765450000a01209000,
0xcba54310019876640008901209000,0xba54300119876540000901209000,0xdcb54311020a98766500801209a8000,0xcba43010109876555000801209a000,
0xdcb54311020a9876650080120991000,0xcba5431001987664000c801209000,0xcba5431001987664000a801209000,0xcba54310019876640009801209000,
0xcba54310019876640008801209000,0xba54310019876540004801209000,0xcba54310019876640002801209000,0xcba54310019876640001801209000,
0xba54300119876540000801209000,0xdcb54311020a9876650080120928000,0xcba430101098765550008012092000,0xdcb54311020a9876650080120911000,
0xcba5430101987664000801208a000,0xcba54301019876640008012089000,0xcba54301019876640008012088000,0xcba54301019876640008012082000,
0xcba54301019876640008012081000,0xba94301008765540000801208000,0xcba54310019876640008401209000,0xcba54310019876640008401208000,
0xa54300119876440000401209000,0xa54300109876440000401208000,0xdcb54311011a98766500a201209a000,0xdcb54311011a987665009201209a000,
0xdcb54301001a987665008201209a000,0xdcb54311011a987665002201209a000,0xdcb54311011a987665001201209a000,0xcb54300101a9876550001209918000,
0xba430010198765450000120991000,0xdcb54311011a98766500a2012098000,0xdcb54311011a9876650092012098000,0xdcb54301001a9876650082012098000,
0xdcb54311011a9876650022012098000,0xdcb54311011a9876650012012098000,0xdcb54311011a98766500a2012092000,0xdcb54311011a9876650092012092000,
0xdcb54301001a9876650082012092000,0xdcb54311011a9876650022012092000,0xdcb54311011a9876650012012092000,0xcb54300101a9876550001209118000,
0xba430010198765450000120911000,0xcba43100109876555000a201209000,0xcba431001098765550009201209000,0xcba430100198765550008201209000,
0xcb84310109765540002001209000,0xca84310109765540001001209000,0xcba5431001987664000201208a000,0xcba54310019876640002012089000]
theorem kz19 : CK 0 11 (pk cz19) := CK_of4 _ _ cz19 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz20 : List Nat := [
0xcba54310019876640002012088000,0xcba54310019876640002012082000,0xcba54310019876640002012081000,0xba94310018765540000201208000,
0xcba54310019876640008101209000,0xcba54310019876640008101208000,0xb54300119876440000101209000,0xb54300109876440000101208000,
0xba543011098765400001a828a000,0xcb54300101a9876550001a82838000,0xba4300100987654500001a8283000,0xba543011098765400001a8282000,
0xcb54300101a9876550001a82899000,0xcb54300101a9876550001a82891000,0xba543011098765400001a8288000,0xcb54300101a9876550001a82819000,
0xcb54300101a9876550001a82811000,0xcb54300101a9876550001a02889000,0xcb54300101a9876550001a02881000,0xcb54300101a9876550001a02809000,
0xcb54300101a9876550001a02801000,0xcba54310019876640008c01282000,0xcba5310019876540008c01202000,0xba54300109876540000c01282000,
0xba5300109876440000c01202000,0xcba5431001987664000a012828000,0xba94310018765540000a01282000,0xcba5431001987664000a012028000,
0xba9310018765440000a01202000,0xcba54310019876640008901282000,0xcba5310019876540008901202000,0xba54300109876540000901282000,
0xba5300109876440000901202000,0xcba54301019876640008012828000,0xba94301008765540000801282000,0xcba54301019876640008012028000,
0xba9301008765440000801202000,0xcba54310019876640008401282000,0xcba5310019876540008401202000,0xa54300109876440000401282000,
0xa5300109876340000401202000,0xcba54310019876640002012828000,0xba94310018765540000201282000,0xcba54310019876640002012028000,
0xba9310018765440000201202000,0xcba54310019876640008101282000,0xcba5310019876540008101202000,0xb54300109876440000101282000,
0xb5300109876340000101202000,0xcba54310019876640008c01a01000,0xdcb54310110a98766500a01a01a8000,0xcba54310019876640008901a01000,
0xdcb54301110a98766500801a01a8000,0xcb54301110a98765500401a01a8000,0xdcb54310110a98766500201a01a8000,0xdb54301110a98765500101a01a8000,
0xcba43101009876555000a01a01a000,0xcba43011009876555000801a01a000,0xba43011009876545000401a01a000,0xcba43101009876555000201a01a000,
0xca43011009876545000101a01a000,0xdcb54310110a98766500a01a0128000,0xdcb54301110a98766500801a0128000,0xcb54301110a98765500401a0128000]
theorem kz20 : CK 0 11 (pk cz20) := CK_of4 _ _ cz20 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz21 : List Nat := [
0xdcb54310110a98766500201a0128000,0xdb54301110a98765500101a0128000,0xcba43101009876555000a01a012000,0xcba43011009876555000801a012000,
0xba43011009876545000401a012000,0xcba43101009876555000201a012000,0xca43011009876545000101a012000,0xcba54310019876640008c01201000,
0xdcb54311011a98766500aa01201a000,0xdcb54311011a987665009a01201a000,0xdcb54311011a987665008a01201a000,0xcba54310019876640008901201000,
0xcba5431001987664000c801201000,0xcba5431001987664000a801201000,0xcba54310019876640009801201000,0xcba54310019876640008801201000,
0xcba54310019876640008401201000,0xdcb54311011a98766500a201201a000,0xdcb54311011a987665009201201a000,0xdcb54311011a987665008201201a000,
0xcba54310019876640008101201000,0xcba43030109876555000801201a000,0xdcb54311011a98766500aa012012000,0xdcb54311011a987665009a012012000,
0xdcb54311011a987665008a012012000,0xdcb54311011a98766500a2012012000,0xdcb54311011a9876650092012012000,0xdcb54311011a9876650082012012000,
0xcb54300110a9876550001a81998000,0xba4300110987654500001a8199000,0xcb54300110a9876550001a81918000,0xba4300110987654500001a8191000,
0xcb54301001a9876550001a01918000,0xba4301001987654500001a0191000,0xdcb54310110a98766500a01a0189000,0xcba5430121987664000801a018000,
0xba5430121987654000401a018000,0xdcb54310110a98766500201a0189000,0xca5430121987654000101a018000,0xdcb54310110a98766500a01a0181000,
0xdcb54310110a98766500201a0181000,0xcb54300110a9876550001281998000,0xba430011098765450000128199000,0xcb54300110a9876550001281918000,
0xba430011098765450000128191000,0xcba54300119876640002019188000,0xba94300118765540000201918000,0xcba54300119876640002019108000,
0xdcb54310010a98766500aa012018000,0xdcb54310010a987665009a012018000,0xdcb54301010a987665008a012018000,0xdcb54311011a98766500a2012018000,
0xdcb54311011a9876650092012018000,0xdcb54301010a9876650082012018000,0xcb54300110a9876550001a81198000,0xba4300110987654500001a8119000,
0xcb54300110a9876550001a81118000,0xba4300110987654500001a8111000,0xcb54301001a9876550001a01118000,0xba4301001987654500001a0111000,
0xcb54300110a9876550001281198000,0xba430011098765450000128119000,0xcb54300110a9876550001281118000,0xba430011098765450000128111000]
theorem kz21 : CK 0 11 (pk cz21) := CK_of4 _ _ cz21 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz22 : List Nat := [
0xcba54310019876640002011188000,0xba94310018765540000201118000,0xcba54310019876640002011108000,0xa98310017654440000020111000,
0xba54300119876540000c01a01000,0xba54300119876540000901a01000,0xba54300119876540000c01201000,0xdcb54311011a987665002a01201a000,
0xdcb54311011a987665001a01201a000,0xcb54301001a987655000a01201a000,0xba54300119876540000901201000,0xba54310019876540004801201000,
0xcba54310019876640002801201000,0xcba54310019876640001801201000,0xba54300119876540000801201000,0xa54300119876440000401201000,
0xdcb54311011a987665002201201a000,0xdcb54311011a987665001201201a000,0xb54300119876440000101201000,0xdcb54311011a987665002a012012000,
0xdcb54311011a987665001a012012000,0xcb7530101a98654000a012002000,0xdcb54311011a9876650022012012000,0xdcb54311011a9876650012012012000,
0xdcb54310010a987665002a012018000,0xdcb54310010a987665001a012018000,0xcb54301001a987655000a012018000,0xdcb54311011a9876650022012018000,
0xdcb54311011a9876650012012018000,0xcba5432121987664000aa8989a000,0xcba5432121987664000aa89892000,0xcba5432121987664000aa8981a000,
0xcba5432121987664000aa89812000,0xcba43001109876555000aa8189a000,0xcba43001109876555000aa81892000,0xcba43001109876555000aa8181a000,
0xcba43001109876555000aa81812000,0xcba5431001987664000a88989a000,0xcba5431001987664000a889892000,0xcba5431001987664000a88981a000,
0xcba5431001987664000a889812000,0xcba5431001987664000a88189a000,0xcba5431001987664000a881892000,0xcba5431001987664000a88181a000,
0xcba5431001987664000a881812000,0xcba54321219876640002a8989a000,0xcba54321219876640002a89892000,0xcba54321219876640002a8981a000,
0xcba54321219876640002a89812000,0xcba430011098765550002a8189a000,0xcba430011098765550002a81892000,0xcba430011098765550002a8181a000,
0xcba430011098765550002a81812000,0xcba5431001987664000288989a000,0xcba54310019876640002889892000,0xcba5431001987664000288981a000,
0xcba54310019876640002889812000,0xcba5431001987664000288189a000,0xcba54310019876640002881892000,0xcba5431001987664000288181a000,
0xcba54310019876640002881812000,0xcba43001109876555000a28989a000,0xcba43001109876555000a289892000,0xcba43001109876555000a28981a000]
theorem kz22 : CK 0 11 (pk cz22) := CK_of4 _ _ cz22 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz23 : List Nat := [
0xcba43001109876555000a289812000,0xcba43001109876555000a28189a000,0xcba43001109876555000a281892000,0xcba43001109876555000a28181a000,
0xcba43001109876555000a281812000,0xcba43001109876555000228989a000,0xcba430011098765550002289892000,0xcba43001109876555000228981a000,
0xcba430011098765550002289812000,0xcba43001109876555000228189a000,0xcba430011098765550002281892000,0xcba43001109876555000228181a000,
0xcba430011098765550002281812000,0xcba5431001987664000898989a000,0xcba54310019876640008989892000,0xcba5431001987664000898981a000,
0xcba54310019876640008989812000,0xcba5431001987664000898189a000,0xcba54310019876640008981892000,0xcba5431001987664000898181a000,
0xcba54310019876640008981812000,0xcba5431111987664000838989a000,0xcba54311119876640008389892000,0xcba5431111987664000838981a000,
0xcba54311119876640008389812000,0xcba43001109876555000838189a000,0xcba430011098765550008381892000,0xcba43001109876555000838181a000,
0xcba430011098765550008381812000,0xcba5431001987664000818989a000,0xcba54310019876640008189892000,0xcba5431001987664000818981a000,
0xcba54310019876640008189812000,0xcba5431001987664000818189a000,0xcba54310019876640008181892000,0xcba5431001987664000818181a000,
0xcba54310019876640008181812000,0xba5430011987654000098989a000,0xba54300119876540000989892000,0xba5430011987654000098981a000,
0xba54300119876540000989812000,0xba5430011987654000098189a000,0xba54300119876540000981892000,0xba5430011987654000098181a000,
0xba54300119876540000981812000,0xba5430101987654000038989a000,0xba54301019876540000389892000,0xba5430101987654000038981a000,
0xba54301019876540000389812000,0xba43001009876545000038189a000,0xba430010098765450000381892000,0xba43001009876545000038181a000,
0xba430010098765450000381812000,0xba5430011987654000018989a000,0xba54300119876540000189892000,0xba5430011987654000018981a000,
0xba54300119876540000189812000,0xba5430011987654000018189a000,0xba54300119876540000181892000,0xba5430011987654000018181a000,
0xba54300119876540000181812000,0xcba43100109876555000aa8909a000,0xcba43100109876555000aa89092000,0xcba43100109876555000aa8901a000]
theorem kz23 : CK 0 11 (pk cz23) := CK_of4 _ _ cz23 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz24 : List Nat := [
0xcba43100109876555000aa89012000,0xcba5431001987664000a88909a000,0xcba5431001987664000a889092000,0xcba5431001987664000a88901a000,
0xcba5431001987664000a889012000,0xcba43100109876555000a88109a000,0xcba43100109876555000a881092000,0xcba43100109876555000a88101a000,
0xcba43100109876555000a881012000,0xcba43100109876555000a28909a000,0xcba43100109876555000a289092000,0xcba43100109876555000a28901a000,
0xcba43100109876555000a289012000,0xcba5430011987664000a08909a000,0xcba5430011987664000a089092000,0xcba5430011987664000a08901a000,
0xcba5430011987664000a089012000,0xcba43100109876555000a08109a000,0xcba43100109876555000a081092000,0xcba43100109876555000a08101a000,
0xcba43100109876555000a081012000,0xcba431001098765550002a8909a000,0xcba431001098765550002a89092000,0xcba431001098765550002a8901a000,
0xcba431001098765550002a89012000,0xcba5431001987664000288909a000,0xcba54310019876640002889092000,0xcba5431001987664000288901a000,
0xcba54310019876640002889012000,0xcba43100109876555000288109a000,0xcba431001098765550002881092000,0xcba43100109876555000288101a000,
0xcba431001098765550002881012000,0xcba43100109876555000228909a000,0xcba431001098765550002289092000,0xcba43100109876555000228901a000,
0xcba431001098765550002289012000,0xcba5430011987664000208909a000,0xcba54300119876640002089092000,0xcba5430011987664000208901a000,
0xcba54300119876640002089012000,0xcba43100109876555000208109a000,0xcba431001098765550002081092000,0xcba43100109876555000208101a000,
0xcba431001098765550002081012000,0xdcb54330001a98766500aa8909a8000,0xdcb54330001a98766500aa890928000,0xdcb54330001a98766500aa8901a8000,
0xdcb54330001a98766500aa890128000,0xdcb54310201a98766500aa8189a8000,0xdcb54310201a98766500aa818928000,0xdcb54310201a98766500aa8181a8000,
0xdcb54310201a98766500aa818128000,0xcba54310019876640008109a8a000,0xcba54310019876640008109a89000,0xcba54310019876640008109289000,
0xcba54310019876640008101a8a000,0xcba54310019876640008101a89000,0xcba54310019876640008101a88000,0xcba5431001987664000810128a000,
0xcba54310019876640008101289000,0xcba54310019876640008101288000,0xdcb54310201a98766500a28989a8000,0xdcb54310201a98766500a2898928000]
theorem kz24 : CK 0 11 (pk cz24) := CK_of4 _ _ cz24 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz25 : List Nat := [
0xdcb54310201a98766500a28981a8000,0xdcb54310201a98766500a2898128000,0xdcb54320310a98766500a28909a8000,0xdcb54320310a98766500a2890928000,
0xdcb54320310a98766500a28901a8000,0xdcb54320310a98766500a2890128000,0xdcb54310201a98766500a28189a8000,0xdcb54310201a98766500a2818928000,
0xdcb54310201a98766500a28181a8000,0xdcb54310201a98766500a2818128000,0xdcb54330001a987665002a8909a8000,0xdcb54330001a987665002a890928000,
0xdcb54330001a987665002a8901a8000,0xdcb54330001a987665002a890128000,0xdcb54310201a987665002a8189a8000,0xdcb54310201a987665002a818928000,
0xdcb54310201a987665002a8181a8000,0xdcb54310201a987665002a818128000,0xdcb54310201a98766500228989a8000,0xdcb54310201a9876650022898928000,
0xdcb54310201a98766500228981a8000,0xdcb54310201a9876650022898128000,0xdcb54320310a98766500228909a8000,0xdcb54320310a9876650022890928000,
0xdcb54320310a98766500228901a8000,0xdcb54320310a9876650022890128000,0xdcb54310201a98766500228189a8000,0xdcb54310201a9876650022818928000,
0xdcb54310201a98766500228181a8000,0xdcb54310201a9876650022818128000,0xdcb54310201a98766500838189a8000,0xdcb54310201a9876650083818928000,
0xdcb54310201a98766500838181a8000,0xdcb54310201a9876650083818128000,0xcb54300100a98765500038189a8000,0xcb54300100a9876550003818928000,
0xcb54300100a98765500038181a8000,0xcb54300100a9876550003818128000,0xba54300109876540000901a8a000,0xba54300119876540000901a89000,
0xba54300109876540000901a88000,0xba54300109876540000901a0a000,0xba5430010987654000090128a000,0xba54300119876540000901289000,
0xba54300109876540000901288000,0xba5430010987654000090120a000,0xb54300109876440000101a8a000,0xb54300119876440000101a89000,
0xb54300109876440000101a88000,0xb54300109876440000101a0a000,0xb5430010987644000010128a000,0xb54300119876440000101289000,0xb54300109876440000101288000,
0xb5430010987644000010120a000,0xcba54310019876640008909a82000,0xcba54310019876640008109a82000,0xcba54310019876640008101a82000,
0xcba5310019876540008101a02000,0xba54300109876540000981a82000,0xba5300109876440000981a02000,0xba54300109876540000901a82000,
0xba5300109876440000901a02000,0xba54300109876540000181a82000,0xba5300109876440000181a02000]
theorem kz25 : CK 0 11 (pk cz25) := CK_of4 _ _ cz25 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz26 : List Nat := [
0xb54300109876440000101a82000,0xb5300109876340000101a02000,0xcba54310019876640008109a81000,0xcba54310019876640008109281000,
0xcba54310019876640008101a81000,0xcba54310019876640008101a01000,0xcba54310019876640008101281000,0xba54300119876540000901a81000,
0xba54300119876540000901281000,0xb54300119876440000101a81000,0xb54300119876440000101a01000,0xb54300119876440000101281000,
0xcba54310019876640008989998000,0xba94301108765540000898999000,0xcba54310019876640008989918000,0xba94301108765540000898991000,
0xcba54310019876640008981998000,0xba94310018765540000898199000,0xcba54310019876640008981918000,0xba94310018765540000898191000,
0xba54300119876540000989998000,0xba54300119876540000989918000,0xba54300119876540000981998000,0xa94300118765440000098199000,
0xba54300119876540000981918000,0xa94300118765440000098191000,0xcba54310019876640008909918000,0xba94310018765540000890991000,
0xcba54310019876640008901918000,0xba94310018765540000890191000,0xba54300019876540000909918000,0xba54300019876540000901918000,
0xa94300018765440000090191000,0xcba54310019876640008189998000,0xba94301108765540000818999000,0xcba54310019876640008189918000,
0xba94301108765540000818991000,0xcba54310019876640008181998000,0xba94310018765540000818199000,0xcba54310019876640008181918000,
0xba94310018765540000818191000,0xba54300119876540000189998000,0xba54300119876540000189918000,0xba54300119876540000181998000,
0xa94300118765440000018199000,0xba54300119876540000181918000,0xa94300118765440000018191000,0xcba54310019876640008109918000,
0xcba54310019876640008101918000,0xb54300019876440000109918000,0xb54300019876440000101918000,0xca54300119876540001099108000,
0xca54300119876540001019108000,0xcba5431001987664000890981a000,0xcba54310019876640008909812000,0xcba5431001987664000890181a000,
0xcba54310019876640008901812000,0xcba54311119876640008a83098000,0xcba54311119876640008a83018000,0xcba54310119876640008283098000,
0xcba54310209876640008283018000,0xcba5431001987664000810981a000,0xcba54310019876640008109812000,0xcba5431001987664000810181a000]
theorem kz26 : CK 0 11 (pk cz26) := CK_of4 _ _ cz26 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz27 : List Nat := [
0xcba54310019876640008101812000,0xba5430011987654000090981a000,0xba54300119876540000909812000,0xba5430011987654000090181a000,
0xba54300119876540000901812000,0xba5430101987654000030981a000,0xba54301019876540000309812000,0xcb54301001a98765500030181a8000,
0xb8430110976544000010181a000,0xcb54301001a9876550003018128000,0xb84301109765440000101812000,0xb5430011987644000010981a000,
0xb54300119876440000109812000,0xb5430011987644000010181a000,0xb54300119876440000101812000,0xcba54310019876640008989899000,
0xcba54300109876640008989898000,0xcba54310019876640008989819000,0xcba54300109876640008989818000,0xcba54310019876640008981899000,
0xcba54300109876640008981898000,0xcba54310019876640008981819000,0xcba54300109876640008981818000,0xcba54301109876640008a83898000,
0xcba54301109876640008a83818000,0xcba54301109876640008283898000,0xcba54301109876640008283818000,0xcba54310019876640008189899000,
0xcba54300109876640008189898000,0xcba54310019876640008189819000,0xcba54300109876640008189818000,0xcba54310019876640008181899000,
0xcba54300109876640008181898000,0xcba54310019876640008181819000,0xcba54300109876640008181818000,0xba54300119876540000989899000,
0xba54300109876540000989898000,0xba54300119876540000989819000,0xba54300109876540000989818000,0xba54300119876540000981899000,
0xba54300109876540000981898000,0xba54300119876540000981819000,0xba54300109876540000981818000,0xcba54311119876640008a03898000,
0xcba54302019876640008a03818000,0xcba54311119876640008203898000,0xcba54302019876640008203818000,0xba54300119876540000189899000,
0xba54300109876540000189898000,0xba54300119876540000189819000,0xba54300109876540000189818000,0xba54300119876540000181899000,
0xba54300109876540000181898000,0xba54300119876540000181819000,0xba54300109876540000181818000,0xcba54310019876640008989198000,
0xba94301108765540000898919000,0xcba54310019876640008989118000,0xba94301108765540000898911000,0xcba54310019876640008981198000,
0xba94310018765540000898119000,0xcba54310019876640008981118000,0xba94310018765540000898111000,0xcba54310019876640008189198000]
theorem kz27 : CK 0 11 (pk cz27) := CK_of4 _ _ cz27 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz28 : List Nat := [
0xba94301108765540000818919000,0xcba54310019876640008189118000,0xba94301108765540000818911000,0xcba54310019876640008181198000,
0xba94310018765540000818119000,0xcba54310019876640008181118000,0xba94310018765540000818111000,0xcba54310019876640008909899000,
0xcba54310019876640008909898000,0xcba54310019876640008909819000,0xcba54310019876640008909818000,0xcba54310019876640008901899000,
0xcba54310019876640008901898000,0xcba54310019876640008901819000,0xcba54310019876640008901818000,0xcba54310019876640008109899000,
0xcba54310019876640008109898000,0xcba54310019876640008109819000,0xcba54310019876640008109818000,0xcba54310019876640008101899000,
0xcba54310019876640008101898000,0xcba54310019876640008101819000,0xcba54310019876640008101818000,0xba54300119876540000909899000,
0xba54300109876540000909898000,0xba54300119876540000909819000,0xba54300109876540000909818000,0xba54300119876540000901899000,
0xba54300109876540000901898000,0xba54300119876540000901819000,0xba54300109876540000901818000,0xcba54311119876640008a03098000,
0xcba54311119876640008a03018000,0xcba54311119876640008203098000,0xcba54311119876640008203018000,0xb54300119876440000109899000,
0xb54300109876440000109898000,0xb54300119876440000109819000,0xb54300109876440000109818000,0xb54300119876440000101899000,0xb54300109876440000101898000,
0xb54300119876440000101819000,0xb54300109876440000101818000,0xba54300119876540000989198000,0xba54300119876540000989118000,
0xba54300119876540000981198000,0xa94300118765440000098119000,0xba54300119876540000981118000,0xa94300118765440000098111000,
0xba54300119876540000189198000,0xba54300119876540000189118000,0xba54300119876540000181198000,0xa94300118765440000018119000,
0xba54300119876540000181118000,0xa94300118765440000018111000,0xcba5434233987664000aa89891000,0xcba5434233987664000aa89811000,
0xcba54310019876640008909118000,0xba94310018765540000890911000,0xcba54310019876640008901118000,0xba94310018765540000890111000,
0xdcb54320011a98766500aa818919000,0xdcb54320011a98766500aa818911000,0xdcb54320011a98766500aa818119000]
theorem kz28 : CK 0 11 (pk cz28) := CK_of4 _ _ cz28 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz29 : List Nat := [
0xdcb54320011a98766500aa818111000,0xcba5431001987664000a889891000,0xcba5431001987664000a889811000,0xcba5431001987664000a889091000,
0xcba5431001987664000a889011000,0xcba5431001987664000a881891000,0xcba5431001987664000a881811000,0xcba54310019876640008109118000,
0xba94310018765540000810911000,0xcba54310019876640008101118000,0xba94310018765540000810111000,0xdcb54311011a98766500a2898919000,
0xdcb54311011a98766500a2898911000,0xdcb54311011a98766500a2898119000,0xdcb54311011a98766500a2898111000,0xdcb54321121a98766500a2818919000,
0xdcb54321121a98766500a2818911000,0xdcb54321121a98766500a2818119000,0xdcb54321121a98766500a2818111000,0xcba5430011987664000a089891000,
0xcba5430011987664000a089811000,0xcba5430011987664000a089091000,0xcba5430011987664000a089011000,0xcba5431001987664000a081891000,
0xcba5431001987664000a081811000,0xcba54342339876640002a89891000,0xcba54342339876640002a89811000,0xdcb54320011a987665002a818919000,
0xdcb54320011a987665002a818911000,0xdcb54320011a987665002a818119000,0xdcb54320011a987665002a818111000,0xcba54310019876640002889891000,
0xcba54310019876640002889811000,0xcba54310019876640002889091000,0xcba54310019876640002889011000,0xcba54310019876640002881891000,
0xcba54310019876640002881811000,0xdcb54311011a9876650022898919000,0xdcb54311011a9876650022898911000,0xdcb54311011a9876650022898119000,
0xdcb54311011a9876650022898111000,0xdcb54321121a9876650022818919000,0xdcb54321121a9876650022818911000,0xdcb54321121a9876650022818119000,
0xdcb54321121a9876650022818111000,0xcba54300119876640002089891000,0xcba54300119876640002089811000,0xcba54300119876640002089091000,
0xcba54300119876640002089011000,0xcba54310019876640002081891000,0xcba54310019876640002081811000,0xcba54310019876640008989891000,
0xcba54310019876640008989811000,0xcba54310019876640008981891000,0xcba54310019876640008981811000,0xcba54311119876640008389891000,
0xcba54311119876640008389811000,0xdcb54320011a9876650083818919000,0xdcb54320011a9876650083818911000,0xdcb54320011a9876650083818119000,
0xdcb54320011a9876650083818111000,0xcba54310019876640008189891000,0xcba54310019876640008189811000,0xcba54310019876640008181891000]
theorem kz29 : CK 0 11 (pk cz29) := CK_of4 _ _ cz29 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cz30 : List Nat := [
0xcba54310019876640008181811000,0xba54300119876540000989891000,0xba54300119876540000989811000,0xba54300119876540000981891000,
0xba54300119876540000981811000,0xba54301019876540000389891000,0xba54301019876540000389811000,0xcb54301011a9876550003818919000,
0xcb54301011a9876550003818911000,0xcb54301011a9876550003818119000,0xcb54301011a9876550003818111000,0xba54300119876540000189891000,
0xba54300119876540000189811000,0xba54300119876540000181891000,0xba54300119876540000181811000,0xba54300019876540000909118000,
0xba54300019876540000901118000,0xa94300018765440000090111000,0xb54300019876440000109118000,0xb54300019876440000101118000,0xa4300018765340000010111000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,
0xcba543011098766400089998c8000,0xcba543011098766400089998c8000,0xcba543011098766400089998c8000]
theorem kz30 : CK 0 11 (pk cz30) := CK_of4 _ _ cz30 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def dz : List (Nat × List Nat) := [(0, []),
(4, [6, 4, 3, 5, 7, 9]),
(4, [6, 3, 4, 5, 7, 9]),
(4, [6, 3, 5, 4, 7, 9]),
(5, [6, 3, 4, 5, 8, 7, 9]),
(4, [6, 3, 5, 8, 7, 9]),
(4, [5, 3, 4, 7, 6, 8]),
(4, [6, 5, 8, 9, 3, 4]),
(4, [6, 5, 8, 7, 3, 4]),
(4, [6, 7, 9, 8, 3, 4]),
(4, [6, 7, 9, 8, 3, 5]),
(4, [5, 6, 8, 7, 3, 4]),
(3, [4, 3, 6, 7, 5]),
(0, []),
(4, [5, 4, 7, 8, 3, 6]),
(3, [6, 4, 3, 5, 7]),
(4, [6, 4, 3, 5, 7, 9]),
(4, [6, 4, 3, 5, 8, 9]),
(4, [6, 4, 3, 5, 7, 8]),
(3, [6, 4, 3, 5, 8]),
(3, [4, 3, 6, 7, 5]),
(4, [6, 7, 5, 8, 3, 4]),
(5, [6, 3, 4, 5, 8, 7, 9]),
(4, [6, 4, 7, 9, 3, 5]),
(5, [6, 3, 5, 4, 7, 8, 9]),
(4, [6, 4, 7, 8, 3, 5]),
(0, []),
(3, [6, 3, 5, 7, 4]),
(4, [6, 3, 5, 8, 4, 7]),
(3, [5, 3, 6, 4, 7]),
(4, [5, 3, 6, 8, 4, 7]),
(3, [5, 3, 6, 7, 4]),
(4, [6, 3, 5, 8, 4, 7]),
(5, [6, 3, 5, 4, 7, 8, 9]),
(4, [5, 4, 7, 8, 3, 6]),
(4, [5, 3, 6, 4, 7, 8]),
(3, [5, 3, 6, 8, 7]),
(3, [5, 3, 6, 7, 8]),
(4, [6, 3, 4, 7, 8, 9]),
(4, [5, 4, 3, 6, 7, 8]),
(5, [6, 3, 4, 5, 7, 8, 9]),
(4, [6, 3, 5, 7, 8, 9]),
(4, [5, 3, 6, 4, 7, 8]),
(4, [5, 3, 4, 6, 7, 8]),
(4, [6, 4, 7, 9, 3, 5]),
(4, [6, 7, 9, 8, 3, 5]),
(4, [6, 8, 7, 9, 3, 5]),
(4, [6, 4, 3, 5, 8, 9]),
(4, [6, 5, 8, 9, 3, 4]),
(5, [6, 3, 4, 5, 7, 8, 9]),
(4, [6, 7, 9, 8, 3, 4]),
(4, [6, 7, 8, 9, 3, 4]),
(3, [5, 3, 6, 8, 7]),
(3, [4, 3, 5, 7, 6]),
(3, [6, 5, 3, 4, 7]),
(4, [6, 7, 9, 8, 3, 5]),
(4, [6, 8, 7, 9, 3, 5]),
(4, [6, 7, 8, 9, 3, 5]),
(4, [6, 5, 7, 9, 3, 4]),
(5, [6, 3, 4, 5, 7, 8, 9]),
(4, [6, 5, 7, 8, 3, 4]),
(4, [5, 3, 6, 8, 4, 7]),
(3, [4, 6, 3, 5, 7]),
(4, [6, 3, 4, 5, 8, 9]),
(5, [6, 3, 4, 5, 8, 7, 9]),
(4, [6, 5, 7, 9, 3, 4]),
(4, [6, 5, 8, 7, 3, 4]),
(0, []),
(4, [6, 5, 7, 8, 3, 4]),
(4, [6, 8, 7, 9, 3, 4]),
(4, [6, 7, 8, 9, 3, 4]),
(0, []),
(4, [6, 7, 9, 8, 3, 4]),
(4, [6, 8, 7, 9, 3, 4]),
(4, [6, 4, 3, 5, 7, 8]),
(3, [4, 3, 6, 5, 7]),
(0, []),
(3, [6, 4, 3, 5, 7]),
(3, [6, 3, 4, 5, 7]),
(4, [6, 3, 4, 7, 5, 8]),
(3, [5, 6, 3, 4, 7]),
(4, [6, 3, 4, 7, 8, 9]),
(4, [6, 4, 3, 5, 8, 9]),
(5, [6, 3, 5, 4, 7, 8, 9]),
(4, [6, 3, 4, 5, 8, 9]),
(4, [6, 3, 5, 4, 8, 9]),
(0, []),
(0, []),
(4, [6, 5, 8, 7, 3, 4]),
(0, []),
(4, [6, 7, 5, 8, 3, 4]),
(3, [5, 3, 6, 4, 7]),
(3, [4, 6, 3, 5, 7]),
(3, [4, 5, 3, 6, 7]),
(3, [4, 3, 5, 7, 6]),
(3, [4, 3, 5, 6, 7]),
(0, []),
(4, [5, 3, 6, 4, 7, 8]),
(3, [6, 3, 4, 5, 8]),
(4, [5, 6, 8, 7, 3, 4]),
(3, [6, 4, 3, 5, 8])]
def pz : List (Nat × Nat) := [(5, 6), (4, 6), (3, 5), (3, 5), (3, 6), (3, 4), (3, 4), (3, 6), (3, 6), (4, 6), (3, 5), (4, 5), (5, 6)]
def Dz : Nat := 0xd31450e55431248d54d3d244e49139044e30e31049035650c48f31a50c38f34e3cc65235948c64d45934c64c45034e51131631258c34c3ce40c49a30d60c69831934f39a31968c61a31648f35a31460c59831464c49030e51035631a58c65631868d65a35864d60d31145039550d64c69931864c59931464c35835a60d65835155239548d65635958c54d39944c54d59535454d49535065135135440d59035440d49444d44d58c3cd44d69135944d61431850c59031150c34d31a34c64d31834c59035534c3d140c55439960d65831431a50c65440e61435850c61235848c60d30d3cc
def Pz : Nat := 0x4eb0d0000000f00004b0f000000000200100e0000000020014b0f000000002102100f000000002102000d0000000ff000000f0000000fd000000c000000000102100c0000000f0200000d0000000f0200100f0000000000014b0c000000000004fb0f
theorem oz : (Tab.mk 0 11 0 Dz 101 Pz 13).Ok where
  Y := fun i hi => absurd (by change yd 0 i = 0; rw [yd_eq, Nat.zero_div, Nat.zero_mod]) hi
  D := tbl_sound 18 (ckD 0 11 cfgs) (fun y => DV 0 11 (y % 64) (y / 64 % 64) (y / 4096 % 64))
    (ckD_sound _ _ _ cfgs_ok) dz _ (by decide +kernel)
  P := tbl_sound 64 (ckQ 0) (fun y => PV 0 11 (y % 256) (y / 256))
    (fun a y h => ckP_sound _ _ _ _ _ _ h) pz _ (by decide +kernel)
def csz : List (List Nat) := [cz0, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10, cz11, cz12, cz13, cz14, cz15, cz16, cz17, cz18, cz19, cz20, cz21, cz22, cz23, cz24, cz25, cz26, cz27, cz28, cz29, cz30]
theorem hcsz : ∀ c ∈ csz, CK 0 11 (pk c) := by
  intro c hc
  simp only [csz, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kz0
  · exact kz1
  · exact kz2
  · exact kz3
  · exact kz4
  · exact kz5
  · exact kz6
  · exact kz7
  · exact kz8
  · exact kz9
  · exact kz10
  · exact kz11
  · exact kz12
  · exact kz13
  · exact kz14
  · exact kz15
  · exact kz16
  · exact kz17
  · exact kz18
  · exact kz19
  · exact kz20
  · exact kz21
  · exact kz22
  · exact kz23
  · exact kz24
  · exact kz25
  · exact kz26
  · exact kz27
  · exact kz28
  · exact kz29
  · exact kz30
def iz0 : Nat := 0x64130007c06317062130007c0008c000ac0009c000bc0031100211000880011e06113060130008c05f1305e130008c0009c05d1305c130008c05b1305a130008c0009c000ac00022059130008c05813057130008c0009c00022056130008c05513054130008c0009c000ac000bc0007005313052130008c05113050130008c0009c04f1304e130008c04d1304c130008c0009c000ac0002204b130008c04a13049130008c0009c00022048130008c04713046130008c0009c000ac000bc00111000740451304413000700431300011000740421304113000700401300011000740008c03f1303e130007003d13000110007403c1303b130007003a1300011000740008c0009c0391303813000700371300011000740361303513000700341300011000740008c0331303213000700311300011000740301302f130007002e1300011000740008c0009c000ac0002202d1302c130007002b13000110007402a130291300070028130001100074000ac0008c0271302613000700251300011000740241302313000700221300011000740008c02113020130007001f13000110007401e1301d130007001c1300011000740008c000ac0009c000bc0007c01b1701a130007c01917018130007c0008c01717016130007c01517014130007c0008c0009c01317012130007c01117010130007c0008c00f1700e130007c00d1700c130007c0008c0009c000ac0002200b1700a130007c00917008130007c000ac0008c00717006130007c00517004130007c0008c00317002130007c00117000130007c0008c000ac0009c000bc003110021100088000cc000dc0081d0071d0161d0151d014210131d00419000c004b1d0141d03e1d0061903d190051500415000b0
def iz1 : Nat := 0x700d01300111000740cf130ce13000700cd1300011000740007c0cc170cb130007c0031100211000880011e0ca13000700c91300111000740c8130c713000700c61300011000740007c0c5170c4130007c0031100211000880008c0009c0021e000ac000bc000cc0011e0c3130c2130008c0c1130c0130008c0009c0bf130be130008c0bd130bc130008c0009c000ac000220bb130008c0ba130b9130008c0009c000220b8130008c0b7130b6130008c0009c000ac000bc000700b5130b4130008c0b3130b2130008c0009c0b1130b0130008c0af130ae130008c0009c000ac000220ad130008c0ac130ab130008c0009c000220aa130008c0a9130a8130008c0009c000ac000bc00111000740a7130a613000700a51300011000740a4130a313000700a21300011000740008c0a1130a0130007009f13000110007409e1309d130007009c1300011000740008c0009c09b1309a13000700991300011000740981309713000700961300011000740008c0951309413000700931300011000740921309113000700901300011000740008c0009c000ac0002208f1308e130007008d13000110007408c1308b130007008a130001100074000ac0008c0891308813000700871300011000740861308513000700841300011000740008c0831308213000700811300011000740801307f130007007e1300011000740008c000ac0009c000bc0007c07d1707c130007c07b1707a130007c0008c07917078130007c07717076130007c0008c0009c07517074130007c07317072130007c0008c07117070130007c06f1706e130007c0008c0009c000ac0002206d1706c130007c06b1706a130007c000ac0008c06917068130007c06717066130007c0008c06517
def iz2 : Nat := 0xe1d00d1d00c1900b1500a1100911000a40011e12513000701241300111000741231312213000701211300011000740007c1201711f130007c0031100211000880011e11e130007011d13001110007411c1311b130007011a1300011000740007c11917118130007c0031100211000880008c0011e11713000701161300111000741151311413000701131300011000740007c11217111130007c0031100211000880011e110130007010f13001110007410e1310d130007010c1300011000740007c10b1710a130007c0031100211000880008c0009c0021e000ac000220011e10913000701081300111000741071310613000701051300011000740007c10417103130007c0031100211000880008c0011e1021300070101130011100074100130ff13000700fe1300011000740007c0fd170fc130007c0031100211000880011e0fb13000700fa1300111000740f9130f813000700f71300011000740007c0f6170f5130007c0031100211000880008c0009c0021e000ac000bc0011e0f413000700f31300111000740f2130f113000700f01300011000740007c0ef170ee130007c0031100211000880011e0ed13000700ec1300111000740eb130ea13000700e91300011000740007c0e8170e7130007c0031100211000880008c0011e0e613000700e51300111000740e4130e313000700e21300011000740007c0e1170e0130007c0031100211000880011e0df13000700de1300111000740dd130dc13000700db1300011000740007c0da170d9130007c0031100211000880008c0009c0021e000ac000220011e0d813000700d71300111000740d6130d513000700d41300011000740007c0d3170d2130007c0031100211000880008c0011e0d113
def iz3 : Nat := 0x9c0590f0560f0009c000cc0007c0d10f0ca0f0007c0021a0009c0580f0570f0007c0550f0540f0007c0009c000cc0008c000600001e0d70f0021a0009c04b0f0480f0009c000cc0007c0d00f0c90f0007c0021a0009c04a0f0490f0007c0470f0460f0007c0009c000cc0008c0010d000640001e0d60f0d50f000600d40f0000d000640021a0009c02d0f02c0f0006002b0f0000d0006402a0f0290f000600280f0000d000640009c000cc0007c0cf0f0ce0f000600cd0f0000d000640c80f0c70f000600c60f0000d000640007c0021a0009c0270f0260f000600250f0000d000640240f0230f000600220f0000d000640007c0210f0200f0006001f0f0000d0006401e0f01d0f0006001c0f0000d000640007c0009c000cc0008c0006c000ac0ef130ee0f0006c0e8130e70f0006c0007c0e1130e00f0006c0da130d90f0006c0007c0008c0021a0009c01b1301a0f0006c019130180f0006c0007c017130160f0006c015130140f0006c0007c0008c013130120f0006c011130100f0006c0007c00f1300e0f0006c00d1300c0f0006c0007c0008c0009c000cc0001e0d3130d20f0006c0021a0009c00b1300a0f0006c009130080f0006c0009c000cc0007c0cc130cb0f0006c0c5130c40f0006c0007c0021a0009c007130060f0006c005130040f0006c0007c003130020f0006c001130000f0006c0007c0009c000cc0008c000ac0030d0020d00078000bc0081900719006150051100411000900011e0031e13313132130008c13113130130008c0009c0002212f130008c12e1312d130008c0009c000bc12c1312b130008c12a13129130008c0009c00022128130008c12713126130008c0009c000bc000cc000dc0007c0121d0111d0101d00f1d
def iz4 : Nat := 0x830f0820f000600810f0000d000640800f07f0f0006007e0f0000d000640007c0009c000cc0008c0006c000ac1201311f0f0006c119131180f0006c0007c112131110f0006c10b1310a0f0006c0007c0008c0021a0009c07d1307c0f0006c07b1307a0f0006c0007c079130780f0006c077130760f0006c0007c0008c075130740f0006c073130720f0006c0007c071130700f0006c06f1306e0f0006c0007c0008c0009c000cc0001e104131030f0006c0021a0009c06d1306c0f0006c06b1306a0f0006c0009c000cc0007c0fd130fc0f0006c0f6130f50f0006c0007c0021a0009c069130680f0006c067130660f0006c0007c065130640f0006c063130620f0006c0007c0009c000cc0008c000ac0030d0020d000780011a0f40f0ed0f0007c0e60f0df0f0007c0008c0021a0009c0610f0600f0007c05f0f05e0f0007c0008c05d0f05c0f0007c05b0f05a0f0007c0008c0009c000cc000600f30f0ec0f0007c0e50f0de0f0007c0008c0021a0009c0530f0520f0007c0510f0500f0007c0008c04f0f04e0f0007c04d0f04c0f0007c0008c0009c000cc0010d000640f20f0f10f000600f00f0000d000640eb0f0ea0f000600e90f0000d000640007c0e40f0e30f000600e20f0000d000640dd0f0dc0f000600db0f0000d000640007c0008c0021a0009c0450f0440f000600430f0000d000640420f0410f000600400f0000d000640007c03f0f03e0f0006003d0f0000d0006403c0f03b0f0006003a0f0000d000640007c0008c0390f0380f000600370f0000d000640360f0350f000600340f0000d000640007c0330f0320f000600310f0000d000640300f02f0f0006002e0f0000d000640007c0008c0009c000cc0006c0011a0001e0d80f0021a
def iz5 : Nat := 0x34110041100a0d0090d00090000bc01f1900e1901d190501901c1504f1500094004220011a1250f11e0f0007c1170f1100f0007c0008c0021a0009c0c30f0c20f0007c0c10f0c00f0007c0008c0bf0f0be0f0007c0bd0f0bc0f0007c0008c0009c000cc000601240f11d0f0007c1160f10f0f0007c0008c0021a0009c0b50f0b40f0007c0b30f0b20f0007c0008c0b10f0b00f0007c0af0f0ae0f0007c0008c0009c000cc0010d000641230f1220f000601210f0000d0006411c0f11b0f0006011a0f0000d000640007c1150f1140f000601130f0000d0006410e0f10d0f0006010c0f0000d000640007c0008c0021a0009c0a70f0a60f000600a50f0000d000640a40f0a30f000600a20f0000d000640007c0a10f0a00f0006009f0f0000d0006409e0f09d0f0006009c0f0000d000640007c0008c09b0f09a0f000600990f0000d000640980f0970f000600960f0000d000640007c0950f0940f000600930f0000d000640920f0910f000600900f0000d000640007c0008c0009c000cc0006c0011a0001e1090f0021a0009c0bb0f0b80f0009c000cc0007c1020f0fb0f0007c0021a0009c0ba0f0b90f0007c0b70f0b60f0007c0009c000cc0008c000600001e1080f0021a0009c0ad0f0aa0f0009c000cc0007c1010f0fa0f0007c0021a0009c0ac0f0ab0f0007c0a90f0a80f0007c0009c000cc0008c0010d000640001e1070f1060f000601050f0000d000640021a0009c08f0f08e0f0006008d0f0000d0006408c0f08b0f0006008a0f0000d000640009c000cc0007c1000f0ff0f000600fe0f0000d000640f90f0f80f000600f70f0000d000640007c0021a0009c0890f0880f000600870f0000d000640860f0850f000600840f0000d000640007c
def iz6 : Nat := 0x19a1b1991b19817000fc0008c0009c000ac1971b1961b19517000fc0008c1941b1931b19217000fc0008c0009c1911b1901b18f17000fc0008c18e1b18d1b18c17000fc0008c0009c000ac000dc01a2d000ec01f2901e2901d2901c25000e0000cc0031a0022218b1b18a1b000fc1891718817000fc0008c1871b1861b000fc1851718417000fc0008c0009c1831b1821b000fc1811718017000fc0008c17f1b17e1b000fc17d1717c17000fc0008c0009c000ac17b1b17a1b000fc1791717817000fc0008c1771b1761b000fc1751717417000fc0008c0009c1731b1721b000fc1711717017000fc0008c16f1b16e1b000fc16d1716c17000fc0008c0009c000ac000dc000e416b1b16a1716917000fc0008c1681b1671716617000fc0008c0009c1651b1641716317000fc0008c1621b1611716017000fc0008c0009c000ac15f1b15e1715d17000fc0008c15c1b15b1715a17000fc0008c0009c1591b1581715717000fc0008c1561b1551715417000fc0008c0009c000ac000dc1531b1521b000fc1511715017000fc0008c14f1b14e1b000fc14d1714c17000fc0008c0009c14b1b14a1b000fc1491714817000fc0008c1471b1461b000fc1451714417000fc0008c0009c000ac1431b1421b000fc1411714017000fc0008c13f1b13e1b000fc13d1713c17000fc0008c0009c13b1b13a1b000fc1391713817000fc0008c1371b1361b000fc1351713417000fc0008c0009c000ac000dc000e4000ec000cc0252902429023290222902125000f40331d0321d0311d0301d02f1d000d40031a0011a12c0f12b0f0007c12a0f1290f0007c0008c0001e1280f0007c1270f1260f0007c0008c000ac0006c000cc0121901119010190361900d190351500b11
def iz7 : Nat := 0x9c000cc000dc000ac02b1102a11002110290d0280d000880081d0161d02e1902d1902c19000c00031a007262031b2021b0009c2011b2001b0009c000ac0062a1ff1f1fe1f000ac0010c000dc1fd1b1fc1b0009c1fb1b1fa1b0009c000ac0062a1f91f1f81f000ac0010c000dc000ec1f71f1f61f000ac1f51f1f41f000ac000dc1f31f1f21f000ac1f11f1f01f000ac000dc0010c1ef1f1ee1f000ac1ed1f1ec1f000ac000dc1eb1f1ea1f000ac1e91f1e81f000ac000dc0010c000ec000fc019290182901729000e4019250172501b2502025000c40072a007261e71b1e61b0009c1e51b1e41b0009c000ac1e31b1e21b0009c1e11b1e01b0009c000ac000dc1df1b1de1b0009c1dd1b1dc1b0009c000ac1db1b1da1b0009c1d91b1d81b0009c000ac000dc000ec1d71f1d61f000ac1d51f1d41f000ac000dc1d31f1d21f000ac1d11f1d01f000ac000dc0010c1cf1f1ce1f000ac1cd1f1cc1f000ac000dc1cb1f1ca1f000ac1c91f1c81f000ac000dc0010c000ec000fc019290182901729000e4019250172501b25000c41c71b1c61b1c517000fc0008c1c41b1c31b1c217000fc0008c0009c1c11b1c01b1bf17000fc0008c1be1b1bd1b1bc17000fc0008c0009c000ac1bb1b1ba1b1b917000fc0008c1b81b1b71b1b617000fc0008c0009c1b51b1b41b1b317000fc0008c1b21b1b11b1b017000fc0008c0009c000ac000dc1af1b1ae1b0009c1ad1b1ac1b0009c000ac0062a1ab1f1aa1f000ac0010c000dc0052e1a9231a823000dc0011c1a71f1a61f000ac1a51f1a41f000ac000dc0010c000fc0122d0112d0102d019290182901729000e41a31b1a21b1a117000fc0008c1a01b19f1b19e17000fc0008c0009c19d1b19c1b19b17000fc0008c
def iz8 : Nat := 0x91a26b0f26a0f0008c2690f2680f0008c000cc0006c0009c0021e26713266130008c26513264130008c0009c26313262130008c26113260130008c0009c000cc000dc000ac02711001110210d0260d0007425f1325e130007025d13000110007425c1325b130007025a1300011000740008c2591325813000702571300011000742561325513000702541300011000740008c0009c0021e000ac2531325213000702511300011000742501324f130007024e1300011000740008c24d1324c130007024b13000110007424a1324913000702481300011000740008c0009c0021e000ac000cc2471324613000702451300011000742441324313000702421300011000740008c24113240130007023f13000110007423e1323d130007023c1300011000740008c0009c23b1323a13000702391300011000742381323713000702361300011000740008c2351323413000702331300011000742321323113000702301300011000740008c0009c000ac22f1322e130007022d13000110007422c1322b130007022a1300011000740008c2291322813000702271300011000742261322513000702241300011000740008c0009c2231322213000702211300011000742201321f130007021e1300011000740008c21d1321c130007021b13000110007421a1321913000702181300011000740008c0009c000ac000cc000dc0007c21717216130007c21517214130007c000cc21317212130007c21117210130007c000cc000dc008160008c0091a20f0f20e0f0007c20d0f20c0f0007c000cc008160008c0006c0009c0021e20b1720a130007c008160008c20917208130007c008160008c0009c20717206130007c008160008c20517204130007c008160008c
def iz9 : Nat := 0x2b4130007c008160008c2b3172b2130007c008160008c0009c0021e000ac2b1172b0130007c008160008c2af172ae130007c008160008c0009c2ad172ac130007c008160008c2ab172aa130007c008160008c0009c000ac000dc0081d0071d0161d000c02a9172a80f0006c2a7132a60f0006c0007c008160008c0091a2a50f2a40f0007c008160008c0006c0009c2a3172a20f0006c2a1132a00f0006c0007c008160008c0091a29f0f29e0f0007c008160008c0006c0009c000ac03719000c429d1729c130007c008160008c29b1729a130007c008160008c0009c0021e000ac29917298130007c008160008c29717296130007c008160008c0009c29517294130007c008160008c29317292130007c008160008c0009c000ac000dc03c1d03b1d03a1d0391903819000c8000cc0631502b1102a11002110290d0280d000880051a0011a1330f1320f0007c1310f1300f0007c0008c0001e12f0f0007c12e0f12d0f0007c0008c000ac0006c000cc0121901119010190361900d190351500b11034110041100a0d0090d00090008220011e0031e291131a9130008c290131a8130008c0009c28f1328e130008c28d1328c130008c0009c000cc000dc0007c0121d0101d019190181900d1d00b1500a1100911000a40011e28b1328a130008c28913288130008c0009c0021e000ac28713286130008c28513284130008c0009c0021e000ac000cc28313282130008c28113280130008c0009c27f1327e130008c27d1327c130008c0009c000ac27b1327a130008c27913278130008c0009c27713276130008c27513274130008c0009c000ac000cc000dc0007027313272130008c27113270130008c000cc26f1326e130008c26d1326c130008c000cc000dc
def iz10 : Nat := 0x6c03719000c40021e2f813000dc03c1d03b1d03a1d0391903819000c8000cc004122f70b2f6070004c2f50b2f4070004c0005c2f30b2f2070004c2f10b2f0070004c0005c0006c0005003e0d0060903d090050500405000700007c03f0d02f0d000600091a0031a2ef0f2ee0f0007c000c02ed0f2ec0f0007c03719000c42eb0f2ea0f0007c0391903819000c82e90f2e80f0007c2e70f2e60f0007c000c02e50f2e40f0007c03719000c42e30f2e20f0007c0391903819000c8000cc0006c02711001110210d0260d000740009c0008c01a1d000ac0031a2e1172e0130007c008160008c0091a2dd0f2dc0f0007c008160008c0006c0009c0021e000ac2df172de130007c008160008c0091a2dd0f2dc0f0007c008160008c0006c0009c2db172da130007c008160008c0091a2d90f2d80f0007c008160008c0006c0009c000ac000dc0081d0071d0161d000c02d7172d60f0006c2d5132d40f0006c0007c008160008c0091a2d30f2d20f0007c008160008c0006c0009c2d1172d00f0006c2cf132ce0f0006c0007c008160008c0091a2cd0f2cc0f0007c008160008c0006c0009c000ac03719000c42cb172ca130007c008160008c0091a2c70f2c60f0007c008160008c0006c0009c0021e000ac2c9172c8130007c008160008c0091a2c70f2c60f0007c008160008c0006c0009c2c5172c4130007c008160008c0091a2c30f2c20f0007c008160008c0006c0009c000ac000dc03c1d03b1d03a1d0391903819000c82c1172c00f0006c2bf132be0f0006c0007c008160008c0091a2bd0f2bc0f0007c008160008c0006c0009c2bb172ba0f0006c2b9132b80f0006c0007c008160008c0091a2b70f2b60f0007c008160008c0006c0009c000ac2b517
def iz11 : Nat := 0x33c130007033b130001100074000c40321d0311d0301d000d433a1333913000703381300011000740461d0451d0441d043250421d000d80007c0009c000dc000cc008160011e004123370b336070004c3350b334070004c0005c3330b332070004c3310b330070004c0005c0006c0005003e0d0060903d090050500405000700031a0021e32f13000dc0081d0071d0161d000c032e0f32d0f0006c03719000c40021e32c13000dc03c1d03b1d03a1d0391903819000c832b0f32a0f0006c0021e32913000dc0081d0071d0161d000c03280f3270f0006c03719000c40021e32613000dc03c1d03b1d03a1d0391903819000c8000cc004123250b324070004c3230b322070004c0005c3210b320070004c31f0b31e070004c0005c0006c0005003e0d0060903d090050500405000700007c03f0d02f0d000600031a0021e31d1331c130007c000dc0081d0071d0161d000c031b1331a0f0006c319133180f0006c0007c03719000c40021e31713316130007c000dc03c1d03b1d03a1d0391903819000c8315133140f0006c313133120f0006c0007c0021e31113310130007c000dc0081d0071d0161d000c030f1330e0f0006c30d1330c0f0006c0007c03719000c40021e30b1330a130007c000dc03c1d03b1d03a1d0391903819000c8000cc02711001110210d0260d00074008160011e004123090b308070004c3070b306070004c0005c3050b304070004c3030b302070004c0005c0006c0005003e0d0060903d090050500405000700031a0021e30113000dc0081d0071d0161d000c03000f2ff0f0006c03719000c40021e2fe13000dc03c1d03b1d03a1d0391903819000c82fd0f2fc0f0006c0021e2fb13000dc0081d0071d0161d000c02fa0f2f90f
def iz12 : Nat := 0x7438c1338b130007038a1300011000740009c0461d0451d0441d043250421d000d80007c0011e3891338813000c03871303719000c4386130391903819000c83851338413000c40411d0401d000d03831338213000c40321d0311d0301d000d4381130461d0451d0441d043250421d000d8000703801337f0f0006c37e130081d0071d0161d000c037d1337c0f0006c03719000c437b1303c1d03b1d03a1d0391903819000c802711001110210d0260d0007437a133791300070378130001100074377133761300070375130001100074000c037413373130007037213000110007403719000c437113370130007036f1300011000740391903819000c836e1336d130007036c13000110007436b1336a1300070369130001100074000c40411d0401d000d0368133671300070366130001100074365133641300070363130001100074000c40321d0311d0301d000d43621336113000703601300011000740461d0451d0441d043250421d000d80007c0011e35f1335e13000c035d1303719000c435c130391903819000c835b1335a13000c40411d0401d000d03591335813000c40321d0311d0301d000d4357130461d0451d0441d043250421d000d8000700091a3560f355130081d0071d0161d000c03540f03719000c43531303c1d03b1d03a1d0391903819000c80006c02711001110210d0260d0007435213351130007035013000110007434f1334e130007034d130001100074000c034c1334b130007034a13000110007403719000c43491334813000703471300011000740391903819000c8346133451300070344130001100074343133421300070341130001100074000c40411d0401d000d03401333f130007033e13000110007433d13
def iz13 : Nat := 0x3ce1b000fc3cd1b3cc1b000fc0009c0092e000ec01829019250182501725000d40011e3cb13000703c41300111000743c3133ca13000703c11300011000740007c0011e3c013000703bf1300111000743be133bd13000703bc1300011000740007c0009c3c91b3c81b000fc3c71b3c61b000fc0009c019250182501725000d40011e3c513000703c41300111000743c3133c213000703c11300011000740007c0011e3c013000703bf1300111000743be133bd13000703bc1300011000740007c0009c0092e01829000d4000ec000dc02525024250232502225000e403719000c40021e0011e3bb13000703ba1300111000743b9133b813000703b71300011000740007c0011e3b613000703b51300111000743b4133b313000703b21300011000740007c0009c000dc03c1d03b1d03a1d0391903819000c80011e0021e3b1133b0130009c3af133ae130009c000c40411d0401d000d03ad133ac130009c3ab133aa130009c000c40321d0311d0301d000d43a9133a8130009c0461d0451d0441d043250421d000d8000703801337f0f0006c0091a3560f0006c0009c0021e0081d0071d0161d000c037d1337c0f0006c0091a3540f0006c0009c03719000c40021e03c1d03b1d03a1d000c802711001110210d0260d000740021e3a7133a613000703a51300011000743a4133a313000703a21300011000740009c3a1133a0130007039f13000110007439e1339d130007039c1300011000740009c000c40411d0401d000d039b1339a13000703991300011000743981339713000703961300011000740009c3951339413000703931300011000743921339113000703901300011000740009c000c40321d0311d0301d000d438f1338e130007038d1300011
def iz14 : Nat := 0x41240c0b40b070004c000500005c0060903d0900505004050007004c0d01a0d000600031a40a0f000c04090f03719000c44080f0391903819000c84070f4060f000c04050f03719000c44040f0391903819000c8000cc000110210d0260d000740006c0008c00a120031a40313000c04021303719000c4401130391903819000c8400133ff13000c03fe1303719000c43fd130391903819000c8000cc0031a40313000c04021303719000c4401130391903819000c8400133ff13000c03fe1303719000c43fd130391903819000c8000cc0005c0080e3fc073fb070004c04b0504a05000400080e3fa073f9070004c04a050004004c090005c0006c008160008c04e0904d090005005711056110550d0540d000780009c0031e3f8133f7130008c0061a0009c3f6133f5130008c3f4133f3130008c0009c000cc000dc0121d0111d0101d01919018190171900a1100911000a40007c0031a0021e0011e3f213000703f11300111000743f0133ef13000703ee1300011000740007c0011e3ed13000703ec1300111000743eb133ea13000703e91300011000740007c0009c000dc0081d0071d0161d000c00011e007263e8133e713000ec3e6130009c3e5133e413000ec3e3130009c000dc01f2501e250491d0481d000d0000703e2133e10f0006c0091a3e00f0006c0009c02711001110210d0260d00074007263df133de13000ec3dd133dc13000ec000703d4133d30f0006c04711000110210d0260d000743db133da13000703d91300011000740009c3d8133d713000ec3d6133d513000ec000703d4133d30f0006c04711000110210d0260d000743d2133d113000703d01300011000740009c000dc01f2501e250491d0481d000d00007c0051e3cf1b
def iz15 : Nat := 0x604500f0000d000640006c0091a44f0f0006044e0f0520d0006444d0f44c0f0006044b0f0000d000640006c0007003719000c444a134491300070448134471300070000dc03c1d03b1d03a1d0391903819000c80091a0031a4460f000c04450f03719000c44440f0391903819000c80006c000110210d0260d000740091a4430f4420f000704410f4301342f1300070000dc0081d0071d0161d000c04400f43f0f0007003719000c40510d0006043e0f43d0f0007043c0f4301342f1300070000dc0081d0071d0161d000c043b0f43a0f0007003719000c40530d0520d000644390f4380f000604370f0000d000644360f4350f000604340f0000d00064000704330f000110210d0260d0007443213431130007042e0f000110210d0260d000744301342f130007042e0f000110210d0260d00074000dc0081d0071d0161d000c042d0f42c0f0006042b0f0000d0006442a0f4290f000604280f0000d00064000704270f000110210d0260d0007403719000c40006c426134251300070424130001100074423134221300070421130001100074000dc03c1d03b1d03a1d0391903819000c8000cc0091a0031a4200f000c041f0f03719000c441e0f0391903819000c841d0f41c0f000c041b0f03719000c441a0f0391903819000c8000cc004124190b418070004c00050004124170b416070004c000500005c03e0d0060903d090050500405000700510d00060008160530d0520d000640081600b160040e41507000400040e41407000400004c03e0903d05000501b40b4130b412070004c000500500901c0504f05000544110b0040e41007000400040e40f07000400004c04c0903d05000501b10b00009000540005c0041240e0b40d070004c00050
def iz16 : Nat := 0x3c1d03b1d03a1d0391903819000c8000cc05711056110550d0540d0007800b16008160040e48507000400040e48407000400004c0040e48307000400040e48207000400004c0006c4810b480070004c47f0b47e070004c0006c004050007003f0d0140903e0903d05000600031a46613000c04651303719000c4464130391903819000c84631346213000c04611303719000c4460130391903819000c8000cc0080e47d0747c070004c04b0502f05000400006c04711000110210d0260d0007400050008161c60b47b0b47a070004c000501c00b4790b478070004c000500006c01f0901e0902f0d0500901c0504f05000604770b4760b475070004c000504740b4730b472070004c000500006c02509024090210d022090270902105026050007400054008164710b0040e47007000400040e46f07000400004c04c0903d05000501c30b000090005446e0b0040e46d07000400040e46c07000400004c04c0903d05000501bd0b00009000540006c0041246b0b46a070004c00050004124690b468070004c000500006c0060903d0900505004050007003f0d02f0d000604670b0031a46613000c04651303719000c4464130391903819000c84631346213000c04611303719000c4460130391903819000c8000cc0005045f0b000090005445e0b0080e45d0745c070004c02f050004004c090005045b0b00009000540006c04711000110210d0260d000740005c008160040e05c0d05b0905a050006045a0f0040a05801000504590b059090005c0080e0006c05f0d05e0d0210d05d0d02a09029050280500074000680008c0031a458134571300070456134551300070000dc0081d0071d0161d000c00091a4540f000604530f0520d000644520f4510f
def iz17 : Nat := 0x640006c000704c5134c413000ec4c3134c20f000604c10f0520d000644c00f4bf0f000604be0f0000d000640006c4c3134c20f000604c10f0520d000644c00f4bf0f000604be0f0000d000640006c000ec0007001f2500e2501e25000d0007264bd13000e4007260092e01829000e4000ec007264bc1b4bb1b000fc000e4007260092e01829000e4000ec0007001925018250172501b25020250321d000d44ba134b90f000604b80f0520d000644b70f4b60f000604b50f0000d000640006c4b4134b30f000604b20f0520d000644b10f4b00f000604af0f0000d000640006c000704ae134ad13000ec4ac134ab0f000604aa0f0520d000644a90f4a80f000604a70f0000d000640006c4ac134ab0f000604aa0f0520d000644a90f4a80f000604a70f0000d000640006c000ec0007001f2500e2501e25000d0007264a613000e4007260092e01829000e4000ec007264a51b4a41b000fc000e4007260092e01829000e4000ec0007001925018250172501b25020250321d000d4000dc0602503719000c4487134a31300070486134a21300070000dc03c1d03b1d03a1d0391903819000c8000cc0031a4a113000c04a01303719000c449f130391903819000c849e1349d13000c049c1303719000c449b130391903819000c8000cc0031a49a0f000c04990f03719000c44980f0391903819000c84970f4960f000c04950f03719000c44940f0391903819000c8000cc0006c000110210d0260d000740031a49313000c04921303719000c4491130391903819000c80031a4900f000c048f0f03719000c448e0f0391903819000c80006c48d1348c0f0006c48b1348a13000dc0081d0071d0161d000c0489134880f0006c03719000c44871348613000dc
def iz18 : Nat := 0x451d000d8000dc0051e4f60f000d04f50f0321d000d400726061250451d000d84f40f4f30f000d04f20f0321d000d400726061250451d000d8000dc0005c0520d000640051e4f10f000d04f00f0321d000d400726061250451d000d84ef0f4ee0f000d04ed0f0321d000d400726061250451d000d8000dc004124ec0b4eb070004c00050004120020a00401000500005c04c0d0060903d090050500405000600051e4ea0f000d04e90f0321d000d400726061250451d000d84e80f4e70f000d04e60f0321d000d400726061250451d000d8000dc0051e4ea0f000d04e90f0321d000d400726061250451d000d84e80f4e70f000d04e60f0321d000d400726061250451d000d8000dc0005c0000d000640006c0007003719000c44e5134e413000704e3134e21300070000dc03c1d03b1d03a1d0391903819000c84e1134e00f000604df0f0520d000644de0f4dd0f000604dc0f0000d000640006c4d8134d713000d04d6130321d000d44d5130461d0451d000d84d4134d313000d04d2130321d000d44d1130461d0451d000d8000dc004124db0b00050004120020a00401000500005c03e0d03d09000604da0f4d90b0005c0500d0520d01c0904f09000644d8134d713000d04d6130321d000d44d5130461d0451d000d84d4134d313000d04d2130321d000d44d1130461d0451d000d8000dc004124d00b00050004120020a00401000500005c04c0d03d09000604cf0f4ce0b0005c0470d0000d01c0904f09000640006c0007048b134cd130007048a134cc1300070000dc0081d0071d0161d000c04ba134b90f000604b80f0520d000644b70f4b60f000604b50f0000d000640006c4cb134ca0f000604c90f0520d000644c80f4c70f000604c60f0000d
def iz19 : Nat := 0x5311303c1d03b1d03a1d0391903819000c8000cc0031a5370b000c05360b03719000c45350b0391903819000c85340b533130081d0071d0161d000c05320b03719000c45311303c1d03b1d03a1d0391903819000c8000cc0005c0006c008160008c0009c01d0d0500d0520d01c0904f0900064000dc04811000700031a5301352f130008c52e1352d130008c000dc0081d0071d0161d000c052c1352b0f0006c52a135290f0006c0008c03719000c452813527130008c52613525130008c000dc03c1d03b1d03a1d0391903819000c8524135230f0006c522135210f0006c0008c5201351f130008c51e1351d130008c000dc0081d0071d0161d000c051c1351b0f0006c51a135190f0006c0008c03719000c451813517130008c51613515130008c000dc03c1d03b1d03a1d0391903819000c8000cc0091a0080e51407513070004c0050a0005051207511070004c0050a000500005c00b165100750f070004c0005050e0b50d0750c070004c000500005c0008c0310503f0502f05000400030a50b0b50a0b509070004c000505080b000090005c0008c02309027090210502605000540006c0009c02d1102711001110210d0260d000740031a507135061300070505135041300070000dc0081d0071d0161d000c0503135020f000605010f0520d000645000f4ff0f000604fe0f0000d000640006c0051e4fd13000d04fc130321d000d400726061250451d000d84fb134fa13000d04f9130321d000d400726061250451d000d8000dc004124f80b4f7070004c00050004120020a00401000500005c03e0d0060903d090050500405000600051e4f60f000d04f50f0321d000d400726061250451d000d84f40f4f30f000d04f20f0321d000d40072606125
def iz20 : Nat := 0xd05560f0321d000d40602503719000c45471303c1d03b1d03a1d0391903819000c8000cc0031a554130081d0071d0161d000c055b0f55a0f000d05590f0321d000d400726061250451d000d803719000c45501303c1d03b1d03a1d0391903819000c854f1354e13000d054d130321d000d454c130461d0451d000d854b130081d0071d0161d000c05580f5570f000d05560f0321d000d40602503719000c45471303c1d03b1d03a1d0391903819000c8000cc0005c0031a554130081d0071d0161d000c05530f5520f000d05510f0321d000d400726061250451d000d803719000c45501303c1d03b1d03a1d0391903819000c85550f54b130081d0071d0161d000c054a0f5490f000d05480f0321d000d40602503719000c45471303c1d03b1d03a1d0391903819000c8000cc0031a554130081d0071d0161d000c05530f5520f000d05510f0321d000d400726061250451d000d803719000c45501303c1d03b1d03a1d0391903819000c854f1354e13000d054d130321d000d454c130461d0451d000d854b130081d0071d0161d000c054a0f5490f000d05480f0321d000d40602503719000c45471303c1d03b1d03a1d0391903819000c8000cc0005c0006c008160008c0031a5460f000c05450f03719000c45440f0391903819000c85430f533130081d0071d0161d000c05420f03719000c45311303c1d03b1d03a1d0391903819000c8000cc0031a5410b000c05400b03719000c453f0b0391903819000c853e0b533130081d0071d0161d000c053d0b03719000c45311303c1d03b1d03a1d0391903819000c8000cc0005c0031a53c0f000c053b0f03719000c453a0f0391903819000c85390f533130081d0071d0161d000c05380f03719000c4
def iz21 : Nat := 0x451d000d803719000c45501303c1d03b1d03a1d0391903819000c854f1354e13000d054d130321d000d454c130461d0451d000d854b130081d0071d0161d000c05720f5710f000d05700f0321d000d40602503719000c45471303c1d03b1d03a1d0391903819000c8000cc0031a554130081d0071d0161d000c05750f5740f000d05730f0321d000d400726061250451d000d803719000c45501303c1d03b1d03a1d0391903819000c854f1354e13000d054d130321d000d454c130461d0451d000d854b130081d0071d0161d000c05720f5710f000d05700f0321d000d40602503719000c45471303c1d03b1d03a1d0391903819000c8000cc0005c0000e56f030003c56e0756d030003c0004c0020a0005c03e090060503d05004050050100401000600081656c0b56b070004c56a0b569070004c0005c03e0903d0500405000600008c0031a5660f000c05680b03719000c45640f0391903819000c85630f533130081d0071d0161d000c05670b03719000c45311303c1d03b1d03a1d0391903819000c8000cc0031a5660f000c05650b03719000c45640f0391903819000c85630f533130081d0071d0161d000c05620b03719000c45311303c1d03b1d03a1d0391903819000c8000cc0005c5610b560070004c0020a0005c03e0903d050040500401000600081655f0b55e070004c55d0b55c070004c0005c03e0903d0500405000600008c0009c0006c015090620901309000500031a554130081d0071d0161d000c055b0f55a0f000d05590f0321d000d400726061250451d000d803719000c45501303c1d03b1d03a1d0391903819000c854f1354e13000d054d130321d000d454c130461d0451d000d854b130081d0071d0161d000c05580f5570f
def iz22 : Nat := 0x81d0071d0161d000c05890f5880f000d05870f0321d000d40602503719000c45861303c1d03b1d03a1d0391903819000c8000cc0031a592130081d0071d0161d000c00051e5910f000d05900f0321d000d400726061250451d000d803719000c458f1303c1d03b1d03a1d0391903819000c858e1358d13000d058c130321d000d458b130461d0451d000d858a130081d0071d0161d000c05890f5880f000d05870f0321d000d40602503719000c45861303c1d03b1d03a1d0391903819000c8000cc0005c0006c008160008c0031a5460f000c05450f03719000c45440f0391903819000c85430f585130081d0071d0161d000c05420f03719000c45841303c1d03b1d03a1d0391903819000c8000cc0031a5410b000c05400b03719000c453f0b0391903819000c853e0b585130081d0071d0161d000c053d0b03719000c45841303c1d03b1d03a1d0391903819000c8000cc0005c0031a53c0f000c053b0f03719000c453a0f0391903819000c85390f585130081d0071d0161d000c05380f03719000c45841303c1d03b1d03a1d0391903819000c8000cc0031a5370b000c05360b03719000c45350b0391903819000c85340b585130081d0071d0161d000c05320b03719000c45841303c1d03b1d03a1d0391903819000c8000cc0005c0006c008160008c0009c01d0d0500d0520d01c0904f09000640041200c1a5830b582030003c58107580030003c0004c0020a0005c57f0b57e070004c57d0b57c070004c0005c0008c57b0b57a070004c0020a0005c5790b578070004c5770b576070004c0005c0008c0009c03e090060503d05004050050100401000600031a554130081d0071d0161d000c05750f5740f000d05730f0321d000d40072606125
def iz23 : Nat := 0x5c0000e56f030003c56e0756d030003c0004c0020a0005c03e090060503d05004050050100401000600081656c0b56b070004c56a0b569070004c0005c03e0903d0500405000600008c0031a5660f000c05680b03719000c45640f0391903819000c85630f585130081d0071d0161d000c05670b03719000c45841303c1d03b1d03a1d0391903819000c8000cc0031a5660f000c05650b03719000c45640f0391903819000c85630f585130081d0071d0161d000c05620b03719000c45841303c1d03b1d03a1d0391903819000c8000cc0005c5610b560070004c0020a0005c03e0903d050040500401000600081655f0b55e070004c55d0b55c070004c0005c03e0903d0500405000600008c0009c0006c015090620901309000500031a592130081d0071d0161d000c00051e5970f000d05960f0321d000d400726061250451d000d803719000c458f1303c1d03b1d03a1d0391903819000c858e1358d13000d058c130321d000d458b130461d0451d000d858a130081d0071d0161d000c05950f5940f000d05930f0321d000d40602503719000c45861303c1d03b1d03a1d0391903819000c8000cc0031a592130081d0071d0161d000c00051e5970f000d05960f0321d000d400726061250451d000d803719000c458f1303c1d03b1d03a1d0391903819000c858e1358d13000d058c130321d000d458b130461d0451d000d858a130081d0071d0161d000c05950f5940f000d05930f0321d000d40602503719000c45861303c1d03b1d03a1d0391903819000c8000cc0005c0031a592130081d0071d0161d000c00051e5910f000d05900f0321d000d400726061250451d000d803719000c458f1303c1d03b1d03a1d0391903819000c85550f58a13
def iz24 : Nat := 0x6c0007c000ac000bc0008c0001a1040f1030b0005c0d30f0d20b0005c000ac06d0f06c0b0005c00b0f00a0b0005c000ac000bc0021606b0f06a0b0005c0090f0080b0005c000ac000bc0008c0006c0fd0f0fc0b0005c0f60f0f50b0005c0006c0cc0f0cb0b0005c0c50f0c40b0005c0006c000ac0690f0680b0005c0670f0660b0005c0006c0070f0060b0005c0050f0040b0005c0006c000ac000bc002160650f0640b0005c0630f0620b0005c0006c0030f0020b0005c0010f0000b0005c0006c000ac000bc0008c0007c0009c000400030900209000680141903e150061103d11004110050d0040d000900081500715015150621501315000800011e0041200c1a5830b582030003c58107580030003c0004c0020a0005c57f0b57e070004c57d0b57c070004c0005c0008c57b0b57a070004c0020a0005c5790b578070004c5770b576070004c0005c0008c0009c03e090060503d05004050050100401000600031a592130081d0071d0161d000c00051e59c0f000d059b0f0321d000d400726061250451d000d803719000c458f1303c1d03b1d03a1d0391903819000c858e1358d13000d058c130321d000d458b130461d0451d000d858a130081d0071d0161d000c059a0f5990f000d05980f0321d000d40602503719000c45861303c1d03b1d03a1d0391903819000c8000cc0031a592130081d0071d0161d000c00051e59c0f000d059b0f0321d000d400726061250451d000d803719000c458f1303c1d03b1d03a1d0391903819000c858e1358d13000d058c130321d000d458b130461d0451d000d858a130081d0071d0161d000c059a0f5990f000d05980f0321d000d40602503719000c45861303c1d03b1d03a1d0391903819000c8000cc
def iz25 : Nat := 0x610b0600b0006c05f0b05e0b0006c0007c05d0b05c0b0006c05b0b05a0b0006c0007c0008c0001a0590b0560b0008c0006c0580b0570b0006c0550b0540b0006c0008c0007c0009c000500530b0520b0006c0510b0500b0006c0007c04f0b04e0b0006c04d0b04c0b0006c0007c0008c0001a04b0b0480b0008c0006c04a0b0490b0006c0470b0460b0006c0008c0007c0009c00109000540450b0440b000500430b00009000540420b0410b000500400b00009000540006c03f0b03e0b0005003d0b000090005403c0b03b0b0005003a0b00009000540006c0007c0390b0380b000500370b00009000540360b0350b000500340b00009000540006c0330b0320b000500310b00009000540300b02f0b0005002e0b00009000540006c0007c0008c0001a02d0b02c0b0005002b0b000090005402a0b0290b000500280b00009000540008c0006c0270b0260b000500250b00009000540240b0230b000500220b00009000540006c0210b0200b0005001f0b000090005401e0b01d0b0005001c0b00009000540006c0008c0007c0009c0005c000ac000bc00a0e1200f11f0b0005c1190f1180b0005c0006c1120f1110b0005c10b0f10a0b0005c0006c0007c0ef0f0ee0b0005c0e80f0e70b0005c0006c0e10f0e00b0005c0da0f0d90b0005c0006c0007c000ac07d0f07c0b0005c07b0f07a0b0005c0006c0790f0780b0005c0770f0760b0005c0006c0007c01b0f01a0b0005c0190f0180b0005c0006c0170f0160b0005c0150f0140b0005c0006c0007c000ac000bc002160750f0740b0005c0730f0720b0005c0006c0710f0700b0005c06f0f06e0b0005c0006c0007c0130f0120b0005c0110f0100b0005c0006c00f0f00e0b0005c00d0f00c0b0005c
def iz26 : Nat := 0x6c0007c002160008c000500f30b0ec0b0006c0e50b0de0b0006c0007c002160008c00109000540f20b0f10b000500f00b00009000540eb0b0ea0b000500e90b00009000540006c0e40b0e30b000500e20b00009000540dd0b0dc0b000500db0b00009000540006c0007c002160008c0005c0001a001160d80b000500d70b00109000540d60b0d50b000500d40b00009000540005c0006c001160d10b000500d00b00109000540cf0b0ce0b000500cd0b00009000540005c001160ca0b000500c90b00109000540c80b0c70b000500c60b00009000540005c0006c0007c002160008c0009c000ac001160c30b0c20b0006c0c10b0c00b0006c0007c0bf0b0be0b0006c0bd0b0bc0b0006c0007c0008c0001a0bb0b0b80b0008c0006c0ba0b0b90b0006c0b70b0b60b0006c0008c0007c0009c000500b50b0b40b0006c0b30b0b20b0006c0007c0b10b0b00b0006c0af0b0ae0b0006c0007c0008c0001a0ad0b0aa0b0008c0006c0ac0b0ab0b0006c0a90b0a80b0006c0008c0007c0009c00109000540a70b0a60b000500a50b00009000540a40b0a30b000500a20b00009000540006c0a10b0a00b0005009f0b000090005409e0b09d0b0005009c0b00009000540006c0007c09b0b09a0b000500990b00009000540980b0970b000500960b00009000540006c0950b0940b000500930b00009000540920b0910b000500900b00009000540006c0007c0008c0001a08f0b08e0b0005008d0b000090005408c0b08b0b0005008a0b00009000540008c0006c0890b0880b000500870b00009000540860b0850b000500840b00009000540006c0830b0820b000500810b00009000540800b07f0b0005007e0b00009000540006c0008c0007c0009c0005c00116
def iz27 : Nat := 0x6c0007c0008c5c8130080e0006c5c7130080e0006c0007c5c6130080e0006c5c5130080e0006c0007c0008c000ac5c4130080e0006c5c3130080e0006c0007c5c2130080e0006c5c1130080e0006c0007c0008c5c0130080e0006c5bf130080e0006c0007c5be130080e0006c5bd130080e0006c0007c0008c000ac000dc000c45bc135bb130007c5ba135b9130007c0008c5b8135b7130007c5b6135b5130007c0008c000ac5b4130080e0006c5b3130080e0006c0007c5b2130080e0006c5b1130080e0006c0007c0008c5b0135af130007c5ae135ad130007c0008c000ac000c45ac135ab130007c5aa135a9130007c0008c5a8135a7130007c5a6135a5130007c0008c000ac5a4130080e0006c5a3130080e0006c0007c5a2130080e0006c5a1130080e0006c0007c0008c5a01359f130007c59e1359d130007c0008c000ac000c4000dc000cc0331d0321d0311d0301d000d4000bc0009c02b0902a090020902905028050006802d1101d11050110011101c0d04f0d00074001161250b11e0b0006c1170b1100b0006c0007c002160008c000501240b11d0b0006c1160b10f0b0006c0007c002160008c00109000541230b1220b000501210b000090005411c0b11b0b0005011a0b00009000540006c1150b1140b000501130b000090005410e0b10d0b0005010c0b00009000540006c0007c002160008c0005c0001a001161090b000501080b00109000541070b1060b000501050b00009000540005c0006c001161020b000501010b00109000541000b0ff0b000500fe0b00009000540005c001160fb0b000500fa0b00109000540f90b0f80b000500f70b00009000540005c0006c0007c002160008c0009c001160f40b0ed0b0006c0e60b0df0b
def iz28 : Nat := 0x8c000ac000c4000cc614130080e0006c613130080e0006c0007c612130080e0006c611130080e0006c0007c0008c6101360f130007c60e1360d130007c0008c000ac00c2660c130080e0006c60b130080e0006c0007c60a130080e0006c609130080e0006c0007c0008c000ac000c4608130080e0006c607130080e0006c0007c606130080e0006c605130080e0006c0007c0008c60413603130007c60213601130007c0008c000ac00c26600130080e0006c5ff130080e0006c0007c5fe130080e0006c5fd130080e0006c0007c0008c000ac000c4000cc000dc0331d0321d0311d0301d000d4000bc2170f2160b0005c0080e0006c0091220f0720e070005c0080e0006c0004c0007c002160008c2150f2140b0005c0080e0006c0091220d0720c070005c0080e0006c0004c0007c002160008c000ac008225fc135fb130007c5fa135f9130007c0008c5f8135f7130007c5f6135f5130007c0008c000ac5f4130080e0006c5f3130080e0006c0007c5f2130080e0006c5f1130080e0006c0007c0008c5f0135ef130007c5ee135ed130007c0008c000ac000c45ec135eb130007c5ea135e9130007c0008c5e8135e7130007c5e6135e5130007c0008c000ac01a25000cc5e4135e3130007c5e2135e1130007c0008c5e0135df130007c5de135dd130007c0008c000ac5dc130080e0006c5db130080e0006c0007c5da130080e0006c5d9130080e0006c0007c0008c5d8135d7130007c5d6135d5130007c0008c000ac000c45d4135d3130007c5d2135d1130007c0008c5d0135cf130007c5ce135cd130007c0008c000ac01a25000cc000dc0081d0161d0151d000c00021a5cc130080e0006c5cb130080e0006c0007c5ca130080e0006c5c9130080e
def iz29 : Nat := 0x8c0009c60c136450f0006c60b136440f0006c0007c60a136430f0006c609136420f0006c0007c0008c5c0136410f0006c5bf136400f0006c0007c5be1363f0f0006c5bd1363e0f0006c0007c0008c0009c000ac000c46081363d0b63c0b0005063b0b00009000540006c6071363a0b6390b000506380b00009000540006c0007c6061332f0b6370b0005031c0b00009000540006c605133010b6360b000506350b00009000540006c0007c0008c5ac135ab130007c5aa135a9130007c0008c0009c60413603130007c60213601130007c0008c5a8135a7130007c5a6135a5130007c0008c0009c000ac00c265a4136340f0006c5a3136330f0006c0007c5a2136320f0006c5a1136310f0006c0007c0008c0009c600136300f0006c5ff1362f0f0006c0007c5fe1362e0f0006c5fd1362d0f0006c0007c0008c5a01359f130007c59e1359d130007c0008c0009c000ac000c4000cc000dc0331d0321d0311d0301d000d4000bc0005c2e10f2e00b0005c0080e0006c009122dd072dc070005c0080e0006c0004c0007c002160008c2b50f2b40b0005c0080e0006c2b30f2b20b0005c0080e0006c0007c002160008c000ac0082200126000c062c130080e0006c62b130080e0006c0007c62a130080e0006c629130080e0006c0007c0008c62813627130007c62613625130007c0008c000ac00c26624130080e0006c623130080e0006c0007c622130080e0006c621130080e0006c0007c0008c000ac000c4620130080e0006c61f130080e0006c0007c61e130080e0006c61d130080e0006c0007c0008c61c1361b130007c61a13619130007c0008c000ac00c26618130080e0006c617130080e0006c0007c616130080e0006c615130080e0006c0007c
def iz30 : Nat := 0x9000540006c62b1363a0b6390b000506380b00009000540006c0007c62a1332f0b6370b0005031c0b00009000540006c629133010b6360b000506350b00009000540006c0007c0008c0021a0009c62813627130007c62613625130007c0008c0021a0009c000ac00c265cc1365d0f0006c5cb1365c0f0006c0007c5ca1365b0f0006c5c91365a0f0006c0007c0008c0009c624136590f0006c623136580f0006c0007c622136570f0006c621136560f0006c0007c0008c5c8136550f0006c5c7136540f0006c0007c5c6136530f0006c5c5136520f0006c0007c0008c0009c000ac000c46201363d0b63c0b0005063b0b00009000540006c61f1363a0b6390b000506380b00009000540006c0007c61e1332f0b6370b0005031c0b00009000540006c61d133010b6360b000506350b00009000540006c0007c0008c5bc135bb130007c5ba135b9130007c0008c0009c61c1361b130007c61a13619130007c0008c5b8135b7130007c5b6135b5130007c0008c0009c000ac00c265b4136510f0006c5b3136500f0006c0007c5b21364f0f0006c5b11364e0f0006c0007c0008c0009c6181364d0f0006c6171364c0f0006c0007c6161364b0f0006c6151364a0f0006c0007c0008c5b0135af130007c5ae135ad130007c0008c0009c000ac000c4000cc6141363d0b63c0b0005063b0b00009000540006c6131363a0b6390b000506380b00009000540006c0007c6121332f0b6370b0005031c0b00009000540006c611133010b6360b000506350b00009000540006c0007c0008c0021a0009c6101360f130007c60e1360d130007c0008c0021a0009c000ac00c265c4136490f0006c5c3136480f0006c0007c5c2136470f0006c5c1136460f0006c0007c
def iz31 : Nat := 0x7c0008c0009c000ac0331d0321d0311d0301d000d4000bc00109000545070b5060b000506750b00009000546740b6730b000506720b00009000540006c4580b4570b000506710b00009000546700b66f0b0005066e0b00009000540006c0007c002160008c25f0b25e0b0005025d0b000090005425c0b25b0b0005025a0b00009000540006c2590b2580b000502570b00009000542560b2550b000502540b00009000540006c0007c002160008c0009c48b0b4cd0b0005066d0b000090005466c0b66b0b0005066a0b00009000540006c4320b4310b000506690b00009000546680b6670b000506660b00009000540006c0007c002160008c2530b2520b000502510b00009000542500b24f0b0005024e0b00009000540006c24d0b24c0b0005024b0b000090005424a0b2490b000502480b00009000540006c0007c002160008c0009c000ac00822001265fc135fb130007c5fa135f9130007c0008c5f8135f7130007c5f6135f5130007c0008c000ac5f4136650f0006c5f3136640f0006c0007c5f2136630f0006c5f1136620f0006c0007c0008c5f0135ef130007c5ee135ed130007c0008c000ac000c45ec135eb130007c5ea135e9130007c0008c5e8135e7130007c5e6135e5130007c0008c000ac01a25000cc5e4135e3130007c5e2135e1130007c0008c5e0135df130007c5de135dd130007c0008c000ac5dc136610f0006c5db136600f0006c0007c5da1365f0f0006c5d91365e0f0006c0007c0008c5d8135d7130007c5d6135d5130007c0008c000ac000c45d4135d3130007c5d2135d1130007c0008c5d0135cf130007c5ce135cd130007c0008c000ac01a25000cc000dc0009c0081d0161d0151d000c062c1363d0b63c0b0005063b0b
def iz32 : Nat := 0x7c0008c000ac000c45ec135eb130007c5ea135e9130007c0008c5e8135e7130007c5e6135e5130007c0008c000ac01a25000cc0009c001265e4135e3130007c5e2135e1130007c0008c5e0135df130007c5de135dd130007c0008c000ac26f0b26e0b0006c5db136600f0006c0007c2670b2660b0006c2650b2640b0006c0007c0008c5d8135d7130007c5d6135d5130007c0008c000ac000c45d4135d3130007c5d2135d1130007c0008c5d0135cf130007c5ce135cd130007c0008c000ac01a25000cc0009c000dc0081d0161d0151d000c052e0b52d0b0006c6790b6780b0006c0007c3f10b31d0b0006c3ec0b6770b0006c0007c0008c0021a26f0b26e0b0006c000c40021a5cb1365c0f0006c000c40007c5bc1326f0b26e0b0006c000c45bb135b3136500f0006c000c40007c000cc0021a26f0b26e0b0006c000c40021a5c3136480f0006c000c40007c5ac1326f0b26e0b0006c000c45ab135a3136330f0006c000c40007c000cc000dc2670b2660b0006c2650b2640b0006c0007c0008c0009c6281351e0b51d0b0006c000c462713623136580f0006c000c40007c61c1351e0b51d0b0006c000c461b136171364c0f0006c000c40007c000cc6101351e0b51d0b0006c000c460f1360b136440f0006c000c40007c6041351e0b51d0b0006c000c4603135ff1362f0f0006c000c40007c000cc000dc37e0b3110b0006c3550b6760b0006c0007c0008c0021a26d0b26c0b0006c000c40021a5c7136540f0006c000c40007c5b8135b013000c45b7135af13000c40007c000cc0021a26d0b26c0b0006c000c40021a5bf136400f0006c000c40007c5a8135a013000c45a71359f13000c40007c000cc000dc2630b2620b0006c2610b2600b0006c
def iz33 : Nat := 0x2810b2800b0006c0007c27f0b27e0b0006c27d0b27c0b0006c0007c0008c27b0b27a0b0006c2790b2780b0006c0007c2770b2760b0006c2750b2740b0006c0007c0008c000ac0009c000c05540b6860b0006c6850b6840b0006c0007c3f20b6830b0006c3ed0b6820b0006c0007c0008c2830b2820b0006c2810b2800b0006c0007c27f0b27e0b0006c27d0b27c0b0006c0007c0008c0009c6281354b0b6590f0006c000c4627135330b6580f0006c000c40007c626133880b6570f0006c000c46251335e0b6560f0006c000c40007c0008c61c1354b0b64d0f0006c000c461b135330b64c0f0006c000c40007c61a133880b64b0f0006c000c46191335e0b64a0f0006c000c40007c0008c000cc6101354b0b6450f0006c000c460f135330b6440f0006c000c40007c60e133880b6430f0006c000c460d1335e0b6420f0006c000c40007c0008c6041354b0b6300f0006c000c4603135330b62f0f0006c000c40007c602133880b62e0f0006c000c46011335e0b62d0f0006c000c40007c0008c000cc000dc27b0b27a0b0006c2790b2780b0006c0007c2770b2760b0006c2750b2740b0006c0007c0008c0009c000ac0331d0321d0311d0301d000d4000bc000505300b52f0b0006c6810b6800b0006c0007c002160008c2730b2720b0006c67f0b67e0b0006c0007c002160008c0009c5200b51f0b0006c67d0b67c0b0006c0007c002160008c2710b2700b0006c67b0b67a0b0006c0007c002160008c0009c000ac00822001265fc135fb130007c5fa135f9130007c0008c5f8135f7130007c5f6135f5130007c0008c000ac26f0b26e0b0006c5f3136640f0006c0007c2670b2660b0006c2650b2640b0006c0007c0008c5f0135ef130007c5ee135ed13
def iz34 : Nat := 0x5ef0b0005c5ee0b5ed0b0005c0006c0008c000a45ec0b5eb0b0005c5ea0b5e90b0005c0006c5e80b5e70b0005c5e60b5e50b0005c0006c0008c01a1d000ac5e40b5e30b0005c5e20b5e10b0005c0006c5e00b5df0b0005c5de0b5dd0b0005c0006c0008c5dc0b661070004c5db0b660070004c0005c5da0b65f070004c5d90b65e070004c0005c0006c5d80b5d70b0005c5d60b5d50b0005c0006c0008c000a45d40b5d30b0005c5d20b5d10b0005c0006c5d00b5cf0b0005c5ce0b5cd0b0005c0006c0008c01a1d000ac000bc0009c01d09050090010901c0504f0500054000126b4070020e0006c6b3070020e0006c0008c0004c6b20b0020e0006c6b10b0020e0006c0008c6b00b0020e0006c6af0b0020e0006c0008c000bc0005c6ae0f6ad0b0005c6ac0f6ab0b0005c0006c00b166aa0b6a90b0006c0005c0008c6a80f6a70b0005c6a60f6a50b0005c0006c6a40f6a30b0005c6a20f6a10b0005c0006c0008c000bc0009c6a00f69f0b0005c0020e0006c00b1669e0b0020e0006c0005c0008c69d0f69c0b0005c0020e0006c69b0f69a0b0005c0020e0006c0008c000bc6990f6980b0005c6970f6960b0005c0006c00b166950b6940b0006c0005c0008c6930f6920b0005c6910f6900b0005c0006c68f0f68e0b0005c68d0f68c0b0005c0006c0008c000bc0009c000ac0481103e0d0060903d09004090050500405000700007c0150d0620d0130d00060001165920b68b0b0006c68a0b6890b0006c0007c002160008c28b0b28a0b0006c2890b2880b0006c0007c002160008c0009c58a0b6880b0006c5850b6870b0006c0007c002160008c2870b2860b0006c2850b2840b0006c0007c002160008c0009c000ac00822001262830b2820b0006c
def iz35 : Nat := 0xbc0005c0011670607705030003c70407703030003c0004c70207701030003c700076ff030003c0004c0006c6fe076fd030003c6fc076fb030003c0004c6fa076f9030003c6f8076f7030003c0004c0006c0008c03e0503d0100401000506f60b6f50b000506f40b6f30b000500006c6f20b6f10b000506f00b6ef0b000500006c0008c0071e0031e6ee136ed130008c6ec136eb130008c000cc000dc000c40121d0111d0101d00f1d0641d000a46ea0b6e90b000506e80b6e70b000500006c6e60b6e50b000506e40b6e30b000500006c0008c01a1d000ac6e20b6e10b000506e00b6df0b000500006c6de0b6dd0b000506dc0b6db0b000500006c0008c0071e0031e6da136d9130008c6d8136d7130008c000cc000dc000c40121d0111d0101d00f1d0641d000a46d60b6d50b000506d40b6d30b000500006c6d20b6d10b000506d00b6cf0b000500006c0008c01a1d000ac000bc0005c0009c015050620501305000406ce0b6cd0b0005c0020e0006c6cc0b6cb0b0005c0020e0006c0008c6ca0b6c9070004c6c80b6c7070004c0005c0020e0006c6c60b6c50b0005c0020e0006c0008c000a46c40b6c30b0005c0020e0006c6c20b6c10b0005c0020e0006c0008c01a1d000ac6c00b6bf0b0005c0020e0006c6be0b6bd0b0005c0020e0006c0008c0071e0031e6bc136bb130008c6ba136b9130008c000cc000dc000c40121d0111d0101d00f1d0641d000a46b80b6b70b0005c0020e0006c6b60b6b50b0005c0020e0006c0008c01a1d000ac000bc5fc0b5fb0b0005c5fa0b5f90b0005c0006c5f80b5f70b0005c5f60b5f50b0005c0006c0008c5f40b665070004c5f30b664070004c0005c5f20b663070004c5f10b662070004c0005c0006c5f00b
def iz36 : Nat := 0x8c0009c000ac000c4000cc74a0f7490b0005c0020e0006c7480f7470b0005c0020e0006c0008c75813757130008c0009c75613755130008c75413753130008c0009c000ac00c267520f7510f0006c7500f74f0f0006c0008c0009c73c0f73b0b0005c0020e0006c73a0f7390b0005c0020e0006c0008c74e0f74d0f0006c74c0f74b0f0006c0008c0009c000ac000c474a0f7490b0005c0020e0006c7480f7470b0005c0020e0006c0008c74613745130008c0009c74413743130008c74213741130008c0009c000ac00c267400f73f0f0006c73e0f73d0f0006c0008c0009c73c0f73b0b0005c0020e0006c73a0f7390b0005c0020e0006c0008c73813737130008c0009c000ac000c4000cc000dc0331d0321d0311d0301d000d4000bc0481103e0d03d090040900405000700040e0011673607735030003c73407733030003c0004c00b0e732030003c00b0e731030003c0004c0006c7300772f030003c72e0772d030003c0004c00b0e72c030003c00b0e72b030003c0004c0006c0008c03e0503d01004010005072a0b7290b000507280b7270b000500006c7260b7250b000507240b7230b000500006c0008c0071e0031e72213721130008c7201371f130008c000cc000dc000c40121d0111d0101d00f1d0641d000a471e0b71d0b0005071c0b71b0b000500006c71a0b7190b000507180b7170b000500006c0008c01a1d000ac7160b7150b000507140b7130b000500006c7120b7110b000507100b70f0b000500006c0008c0071e0031e6bc136bb130008c6ba136b9130008c000cc000dc000c40121d0111d0101d00f1d0641d000a470e0b70d0b0005070c0b70b0b000500006c70a0b7090b000507080b7070b000500006c0008c01a1d000ac
def iz37 : Nat := 0x41e004160011e7940f7930b0005c0020e0006c00b167920b0020e0006c0005c0008c7360f7350b0005c7340f7330b0005c0006c00b167320b7310b0006c0005c0008c0009c7910f7900b0005c0020e0006c00b1678f0b0020e0006c0005c0008c7300f72f0b0005c72e0f72d0b0005c0006c00b1672c0b72b0b0006c0005c0008c0009c000ac008220012678e1378d130008c78c1378b130008c000ac78a0f7890f0006c7880f7870f0006c0008c78613785130008c000ac000c478413783130008c78213781130008c000ac01a25000cc7801377f130008c77e1377d130008c000ac77c0f77b0f0006c77a0f7790f0006c0008c77813777130008c000ac000c477613775130008c77413773130008c000ac01a25000cc000dc0009c0081d0161d0151d000c074a0f7490b0005c0020e0006c7480f7470b0005c0020e0006c0008c77213771130008c0009c7701376f130008c76e1376d130008c0009c000ac00c2676c0f76b0f0006c76a0f7690f0006c0008c0009c73c0f73b0b0005c0020e0006c73a0f7390b0005c0020e0006c0008c7680f7670f0006c7660f7650f0006c0008c0009c000ac000c474a0f7490b0005c0020e0006c7480f7470b0005c0020e0006c0008c76413763130008c0009c76213761130008c7601375f130008c0009c000ac00c2675e0f75d0f0006c75c0f75b0f0006c0008c0009c73c0f73b0b0005c0020e0006c73a0f7390b0005c0020e0006c0008c75a1375913
def sz1 : List (Nat × Nat) := [(2693254000672768,69364338695077888),(2693253732237312,69364338963513344),(2692703976423424,69364834226929664),(2551966488068096,69496225866448896),
(300166674382848,71607288191778816),(18691697672192,391851341250560),(1099511627776,17592186044416)]
def sz2 : List (Nat × Nat) := [(168845918601216,4334753624883200),(168296162787328,4335303380697088),(168294015303680,2082955958681600),(168293998526464,2082919468236800),
(159497905504256,2091715376709632),(18760417148928,2223655698300928),(18691697672192,394119083982848),(1099511627776,17592186044416)]
def sz3 : List (Nat × Nat) := [(142043158413312,127831967268864),(141974438936576,127899831107584),(1236950581248,268568599986176),(1099511627776,17729624997888)]
def sz4 : List (Nat × Nat) := [(38713409277001728,33344148035600384),(38712859521187840,33344697791414272),(36461059707502592,35595947849285632),(432262688538624,69372945054564352),
(423466595516416,33352944128622592),(423449415647232,33344163286089728),(141974438936576,9416574062559232),(1236950581248,268568599986176),
(1099511627776,17729624997888)]
def sz5 : List (Nat × Nat) := [(2534528920846336,69523064898977792),(2253053944135680,2241163109072896),(1254130450432,2522638085783552),(1236950581248,268654499332096),
(1099511627776,17729624997888)]
def sz6 : List (Nat × Nat) := [(47861330987712512,24196261708038144),(47298381034291200,24759210856153088),(38291181779550208,27292485646548992),(38291179632066560,270890029809664),
(38290629876252672,271437638139904),(2261832857288704,36299684901289984),(10033043603456,2522687696011264),(1236950581248,277450592354304),
(1099511627776,17729624997888)]
def sz7 : List (Nat × Nat) := [(153695370327621632,55186536846506065920),(144688171072880640,431772027179761664),(572982997024768,148045250655420416),
(10033043603456,4211537556275200),(1236950581248,277450592354304),(1099511627776,17729624997888)]
def sz8 : List (Nat × Nat) := [(564738958295040,3938860585189376),(564738941517824,3938860601966592),(564738807300096,3938860685852672),(1788853878784,4220335259910144),
(1239098064896,280199371423744),(1236950581248,277452739837952),(1099511627776,17729624997888)]
def sz9 : List (Nat × Nat) := [(2815989301379072,69241604635885568),(2815989267824640,69241604669440000),(2815989133606912,69241604770103296),(2815988865171456,69241604904321024),
(2253038911750144,1969085202038784),(1239098064896,2532035155460096),(1236950581248,277452739837952),(1099511627776,17729624997888)]
def sz10 : List (Nat × Nat) := [(38282383975251968,1405587735707648),(36030584161566720,2531487642550272),(36030584027348992,279687954694144),(36030034271535104,280203216551936),
(36030034237980672,279652333518848),(1237219016704,36308449318928384),(1236950581248,277453545144320),(1099511627776,17729624997888)]
def sz11 : List (Nat × Nat) := [(54607382836150272,8443011941793792),(36592984326668288,21953810823905280),(36030034373246976,4220887291133952),(36030034239029248,279653610684416),
(36030034237980672,279652334567424),(1237219016704,36308449318928384),(1236950581248,277453545144320),(1099511627776,17729624997888)]
def sz12 : List (Nat × Nat) := [(1237362671616,36309034627760128),(1237354283008,36309034636148736),(1237220065280,36308450629648384),(1237219016704,36308449353531392),
(1236950581248,277453545144320),(1099511627776,17729624997888)]
def sz13 : List (Nat × Nat) := [(150706107449344,130182466764800),(141910014427136,138978548252672),(1172526071808,270919943585792),(1103806595072,128032975093760),
(1099511627776,17733919965184)]
def sz14 : List (Nat × Nat) := [(9712577504346112,62345016524341248),(9712577370128384,62345016658558976),(9712575222644736,62345018671824896),(9712540862906368,62345050884079616),
(9149590909485056,26870373365776384),(142391654744064,9137449833005056),(1654166388736,270988066619392),(1104410574848,130800334077952),
(1104343465984,130250637836288),(1103806595072,128033511964672),(1099511627776,17733919965184)]
def sz15 : List (Nat × Nat) := [(45741372182888448,26316219564949504),(45741337823150080,26316253924687872),(45740788067336192,26316769320763392),
(45177838113914880,26870373425348608),(9149041094950912,60084420677206016),(141841840209920,9137449892577280),(1104351854592,270988126191616),
(1104343465984,130250646224896),(1103806595072,128033511964672),(1099511627776,17733919965184)]
def sz16 : List (Nat × Nat) := [(9158423444717568,24055623667679232),(9158421297233920,24055625815162880),(9158386937495552,24055658027417600),(9157837181681664,24056173423493120),
(9149041088659456,24064419760701440),(141841833918464,9137449902014464),(1104345563136,270988135628800),(1104343465984,130250648322048),
(1103806595072,128033511964672),(1099511627776,17733919965184)]
def sz17 : List (Nat × Nat) := [(423866565394432,9146282503307264),(423316809580544,9137999658876928),(141841832869888,9418924879773696),(1104344514560,270988136677376),
(1104343465984,130250649370624),(1103806595072,128033511964672),(1099511627776,17733919965184)]
def sz18 : List (Nat × Nat) := [(141843467665408,128601896910848),(1105979310080,269339385266176),(1105970921472,128601905299456),(1105970855936,128052069728256),
(1103823372288,128053946613760),(1103806595072,128033528741888),(1099511627776,17733919965184)]
def rz : List Nat := [iz0, iz1]
def gz : List Seg := [([iz2, iz3], sz1),([iz4, iz5], sz2),([iz6, iz7], sz3),([iz8, iz9], sz4),([iz10, iz11], sz5),([iz12, iz13], sz6),([iz14, iz15], sz7),
([iz16, iz17], sz8),([iz18, iz19], sz9),([iz20, iz21], sz10),([iz22, iz23], sz11),([iz24, iz25], sz12),([iz26, iz27], sz13),([iz28, iz29], sz14),
([iz30, iz31], sz15),([iz32, iz33], sz16),([iz34, iz35], sz17),([iz36, iz37], sz18)]
theorem treez : SV 0 11 (2 ^ 40) (0) :=
  tree_seg _ _ _ _ _ _ csz hcsz oz rz gz _ _ (by decide +kernel)

theorem long_n (n : ℕ) (h11 : 11 ≤ n) (F : Finset (Finset (Fin n))) (h1 : ∃ B ∈ F, B.Nonempty) (h2 : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2 * frequency F x :=
  from_tree n 0 11 10 (fun h => absurd rfl h) h11 (Or.inr treez) F h1 h2

end U551

theorem solution (n : ℕ) (hn : 11 ≤ n) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by
  exact U551.long_n n hn F hNonempty hSpan
