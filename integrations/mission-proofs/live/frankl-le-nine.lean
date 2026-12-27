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

def de : List (Nat × List Nat) := [(3, [3, 5, 7, 4, 6]),
(3, [5, 3, 6, 4, 7])]
def pe : List (Nat × Nat) := [(3, 6), (4, 5), (3, 4)]
def De : Nat := 0x49035e70c
def Pe : Nat := 0x4000000c000000000000400e000000000102000c
theorem oe : (Tab.mk 5 5 0 De 2 Pe 3).Ok where
  Y := fun i hi => absurd (by change yd 0 i = 0; rw [yd_eq, Nat.zero_div, Nat.zero_mod]) hi
  D := tbl_sound 18 (ckD 5 5 cfgs) (fun y => DV 5 5 (y % 64) (y / 64 % 64) (y / 4096 % 64))
    (ckD_sound _ _ _ cfgs_ok) de _ (by decide +kernel)
  P := tbl_sound 64 (ckQ 5) (fun y => PV 5 5 (y % 256) (y / 256))
    (fun a y h => ckP_sound _ _ _ _ _ _ h) pe _ (by decide +kernel)
def cse : List (List Nat) := []
theorem hcse : ∀ c ∈ cse, CK 5 5 (pk c) := by
  intro c hc
  simp only [cse, List.mem_cons, List.not_mem_nil, or_false] at hc

def ie0 : Nat := 0x20a001120000a001050000d0000800028
def re : List Nat := [ie0]
def ge : List Seg := []
theorem treee : SV 5 5 (2 ^ 0) (0) :=
  tree_seg _ _ _ _ _ _ cse hcse oe re ge _ _ (by decide +kernel)

def cu0 : List Nat := [
0x80000176543150000110401000,0x80000176543150000240401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,
0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000,0x80000176543150000110401000]
theorem ku0 : CK 6 6 (pk cu0) := CK_of4 _ _ cu0 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def du : List (Nat × List Nat) := [(3, [5, 7, 6, 3, 8]),
(4, [5, 4, 3, 8, 6, 7]),
(4, [4, 3, 6, 5, 7, 8]),
(3, [6, 4, 5, 3, 7]),
(4, [4, 3, 5, 6, 7, 8]),
(4, [3, 4, 6, 5, 7, 8]),
(4, [3, 4, 6, 7, 5, 8]),
(3, [3, 7, 6, 5, 8]),
(4, [3, 4, 5, 8, 6, 7]),
(4, [6, 4, 3, 7, 5, 8]),
(3, [6, 7, 3, 5, 8]),
(4, [5, 3, 4, 7, 6, 8]),
(4, [5, 6, 3, 8, 4, 7]),
(3, [5, 7, 4, 3, 8]),
(3, [6, 4, 3, 5, 7]),
(4, [4, 5, 3, 6, 7, 8]),
(4, [4, 5, 3, 6, 7, 8]),
(4, [3, 6, 4, 7, 5, 8]),
(4, [3, 6, 5, 8, 4, 7]),
(3, [3, 7, 4, 5, 8]),
(4, [6, 4, 3, 8, 5, 7]),
(3, [6, 7, 5, 3, 8]),
(4, [5, 3, 4, 6, 7, 8]),
(4, [6, 3, 4, 7, 5, 8]),
(4, [3, 5, 4, 6, 7, 8]),
(3, [6, 5, 4, 3, 7]),
(3, [5, 4, 3, 6, 8]),
(3, [4, 7, 5, 3, 8]),
(3, [3, 4, 6, 5, 8]),
(3, [3, 6, 4, 5, 8]),
(4, [5, 3, 6, 8, 4, 7]),
(3, [4, 6, 3, 5, 7])]
def pu : List (Nat × Nat) := [(6, 4), (5, 6), (5, 3), (4, 6), (3, 4), (4, 5), (6, 4), (3, 6), (4, 6), (6, 3), (3, 5), (3, 6), (5, 3), (5, 3)]
def Du : Nat := 0x40c39440d80c3a030d89039438d61231e30e51131548e65635958c81d3a074d81d31c38c70c39630d8103a040d51039850d61432060e81836060c78c35c48e61235c48c8163a058d
def Pu : Nat := 0x200100e000000040200000d000000002102100f000000040200100f000000002102100f000000000001400c000000000102100c000000000001400c0000000f00004b0f00000004f000000f000000002001400f000000040200100f000000000004f00f000000002001400f
theorem ou : (Tab.mk 6 6 0 Du 32 Pu 14).Ok where
  Y := fun i hi => absurd (by change yd 0 i = 0; rw [yd_eq, Nat.zero_div, Nat.zero_mod]) hi
  D := tbl_sound 18 (ckD 6 6 cfgs) (fun y => DV 6 6 (y % 64) (y / 64 % 64) (y / 4096 % 64))
    (ckD_sound _ _ _ cfgs_ok) du _ (by decide +kernel)
  P := tbl_sound 64 (ckQ 6) (fun y => PV 6 6 (y % 256) (y / 256))
    (fun a y h => ckP_sound _ _ _ _ _ _ h) pu _ (by decide +kernel)
def csu : List (List Nat) := [cu0]
theorem hcsu : ∀ c ∈ csu, CK 6 6 (pk c) := by
  intro c hc
  simp only [csu, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · exact ku0
def iu0 : Nat := 0x80e00d060070e0001700a0e0000c001120001c005160002c004020003c000060004c0030a0005c00010010050080100f1500e1500d1100c110002000c0a0010f00a0e0000c00b120001c003160002c00a020003c009060004c0030a0005c00028017050160101515014150131101211011110005401b0901a0500301019010180d0050d000480080a0070e000130010e0000c005120001c004160002c000020003c002060004c0020a0005c0001000509004150031500215001110001100038006060000f0050e0000c004120001c003160002c000020003c002060004c0010a000020003c0005c0002800c0900b0100a15009150081100711006110004001f0900b0501e0500a010090101d0d01c0d00050
def ru : List Nat := [iu0]
def gu : List Seg := []
theorem treeu : SV 6 6 (2 ^ 0) (0) :=
  tree_seg _ _ _ _ _ _ csu hcsu ou ru gu _ _ (by decide +kernel)

def cs0 : List Nat := [
0x9860110754334000889809a000,0x9860110754334000881809a000,0x9860110754334000889801a000,0x9860110754334000881801a000,0x9860110754334000889009a000,
0x9860110754334000881009a000,0x9860110754334000889001a000,0x9860110754334000881001a000,0x98600107543340009898098000,0x98600107543340009818098000,
0x98600107543340001898098000,0x98600107543340001818098000,0x98600107543340009898018000,0x98600107543340009818018000,0x98600107543340001898018000,
0x98600107543340001818018000,0x98600107543340009890098000,0x98600107543340009810098000,0x98600107543340001890098000,0x98600107543340001810098000,
0x98600107543340009890018000,0x98600107543340009810018000,0x98600107543340001890018000,0x98600107543340001810018000,0x98600107543340008a8809a000,
0x98600107543340008a8801a000,0x98600107543340008a8009a000,0x98600107543340008a8001a000,0x9860010754334000828809a000,0x9860010754334000828801a000,
0x9860010754334000828009a000,0x9860010754334000828001a000,0x98600107543340008a88092000,0x98600107543340008a88012000,0x98600107543340008a80092000,
0x98600107543340008a80012000,0x98600107543340008288092000,0x98600107543340008288012000,0x98600107543340008280092000,0x98600107543340008280012000,
0x98601107543340008898092000,0x98601107543340008898012000,0x98601107543340008890092000,0x98601107543340008890012000,0x980000176543250008999809000,
0x980000176543250008999801000,0x980000176543250008919809000,0x980000176543250008919801000,0x980000176543250008199809000,0x980000176543250008199801000,
0x980000176543250008119809000,0x980000176543250008119801000,0x98600107543340001288098000,0x98600107543340001280098000,0x98600107543340001288018000,
0x98600107543340001280018000,0x98600107543340001288090000,0x98600107543340001280090000,0x98710006543340008088999000,0x98700116543340008088919000,
0x98710006543340008088199000,0x98700116543340008088119000,0x980010076543250008098991000,0x980000176543250008098911000]
theorem ks0 : CK 7 7 (pk cs0) := CK_of4 _ _ cs0 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cs1 : List Nat := [
0x980010076543250008098191000,0x980000176543250008098111000,0x98710006543340008088991000,0x98700116543340008088911000,0x98710006543340008088191000,
0x98700116543340008088111000,0x980010076543250008018991000,0x980000176543250008018911000,0x980010076543250008018191000,0x980000176543250008018111000,
0x98400107653340009080c09000,0x98400107653340001080c09000,0x98400107653340009080c01000,0x98400107653340001080c01000,0x98700106543340001808899000,
0x98700106543340001808891000,0x98700106543340001808819000,0x98700106543340001808811000,0x980000176543250001009011000,0x98700106543340000080111000,
0x986001075433400080908a4000,0x986001075433400080108a4000,0x98600017543340008090824000,0x98600017543340008010824000,0x98700116543340001208098000,
0x98700116543340001208018000,0x980000176543250000124809000,0x980000176543250000124801000,0x980000176543250000124009000,0x90000176543150004001012000,
0x98600107543340009808899000,0x98600107543340009808819000,0x98600107543340001808899000,0x98600107543340001808819000,0x98600107543340009808891000,
0x98600107543340009808811000,0x90000176543150001001011000,0x987001065433400012080c0000,0x98600107543340004808012000,0x980000176543250002400801000,
0x98601107543340008818092000,0x98601107543340008810092000,0x98601107543340008818012000,0x98601107543340008810012000,0x9876110543430000980a0c000,
0x9876110543430000180a0c000,0x9870110654334000a080128000,0x98600107543340008a08012000,0x9800001765432500020a0c01000,0x98700106543340002080c01000,
0x98600107543340001208098000,0x98600107543340009810090000,0x98700106543340002080981000,0x98600107543340001208090000,0x98700106543340002080901000,
0x9800001765432500020a0801000,0x98700016543340002080801000,0x9800001765432500020a0401000,0x98700106543340002080401000,0x98600107543340001208018000,
0x98600107543340001810090000,0x98700106543340002080181000,0x98700106543340002080101000,0x98701106543340002080128000]
theorem ks1 : CK 7 7 (pk cs1) := CK_of4 _ _ cs1 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cs2 : List Nat := [
0x98600107543340008208012000,0x980000176543250002020c01000,0x98600107543340000208012000,0x90000176543150002020401000,0x98600107543340001208010000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,
0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000,0x9860110754334000889809a000]
theorem ks2 : CK 7 7 (pk cs2) := CK_of4 _ _ cs2 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ds : List (Nat × List Nat) := [(3, [6, 4, 3, 5, 8]),
(4, [4, 5, 3, 6, 8, 9]),
(5, [3, 4, 6, 5, 9, 7, 8]),
(4, [3, 4, 5, 9, 7, 8]),
(4, [4, 3, 6, 7, 8, 9]),
(4, [6, 3, 5, 8, 4, 7]),
(5, [4, 3, 5, 6, 7, 8, 9]),
(4, [3, 4, 6, 5, 7, 8]),
(4, [3, 4, 5, 6, 7, 8]),
(0, []),
(4, [3, 4, 6, 5, 7, 8]),
(4, [3, 5, 4, 6, 7, 8]),
(3, [3, 8, 4, 5, 9]),
(4, [4, 3, 6, 7, 5, 9]),
(5, [6, 3, 5, 4, 7, 8, 9]),
(4, [4, 3, 5, 9, 6, 7]),
(3, [3, 6, 5, 4, 8]),
(4, [5, 3, 4, 9, 6, 8]),
(5, [5, 3, 6, 4, 9, 7, 8]),
(4, [3, 4, 6, 5, 7, 9]),
(4, [3, 4, 5, 6, 7, 9]),
(4, [6, 4, 3, 5, 8, 9]),
(4, [6, 4, 3, 5, 7, 9]),
(4, [5, 4, 3, 9, 6, 8]),
(5, [4, 3, 6, 5, 7, 8, 9]),
(4, [4, 3, 5, 7, 8, 9]),
(4, [3, 4, 6, 5, 7, 9]),
(4, [5, 4, 3, 6, 7, 8]),
(5, [6, 3, 4, 5, 8, 7, 9]),
(4, [6, 3, 5, 8, 7, 9]),
(4, [6, 4, 3, 5, 7, 9]),
(4, [5, 3, 6, 8, 4, 9]),
(3, [4, 7, 5, 3, 8]),
(4, [3, 5, 4, 6, 7, 9]),
(4, [5, 3, 6, 8, 4, 7]),
(4, [5, 3, 4, 7, 6, 8]),
(3, [4, 6, 3, 5, 7]),
(4, [3, 8, 7, 9, 5, 6]),
(4, [6, 7, 9, 8, 3, 4]),
(4, [6, 7, 9, 8, 3, 5]),
(4, [5, 6, 8, 7, 3, 4]),
(3, [3, 4, 6, 5, 9]),
(4, [3, 6, 5, 9, 7, 8]),
(4, [3, 5, 4, 6, 7, 8]),
(4, [3, 4, 5, 6, 7, 8]),
(4, [3, 5, 4, 9, 7, 8]),
(3, [3, 6, 4, 5, 9]),
(3, [5, 7, 4, 3, 9]),
(3, [4, 6, 3, 5, 9]),
(4, [3, 6, 4, 8, 5, 9]),
(4, [3, 6, 5, 9, 4, 8]),
(4, [6, 3, 4, 7, 5, 8]),
(3, [5, 6, 3, 4, 7]),
(4, [5, 6, 3, 9, 4, 7]),
(5, [6, 3, 4, 5, 7, 8, 9]),
(4, [5, 3, 6, 4, 7, 8]),
(3, [3, 6, 5, 4, 9]),
(4, [4, 6, 3, 8, 5, 7]),
(0, []),
(4, [4, 5, 3, 6, 8, 9]),
(0, []),
(4, [6, 4, 3, 5, 7, 8]),
(4, [3, 4, 5, 6, 7, 9]),
(3, [6, 4, 3, 5, 7]),
(0, []),
(4, [5, 4, 3, 6, 7, 8]),
(0, []),
(4, [3, 4, 5, 6, 8, 9]),
(4, [5, 6, 3, 9, 7, 8]),
(4, [5, 4, 3, 9, 7, 8]),
(4, [6, 4, 3, 5, 8, 9]),
(4, [5, 3, 4, 9, 7, 8]),
(4, [6, 3, 4, 7, 8, 9]),
(4, [3, 4, 6, 5, 8, 9]),
(4, [6, 3, 5, 7, 8, 9]),
(4, [6, 3, 4, 5, 7, 9]),
(4, [6, 3, 5, 4, 7, 9]),
(4, [5, 3, 4, 6, 7, 8]),
(4, [3, 8, 7, 9, 4, 6]),
(3, [5, 7, 6, 3, 9]),
(4, [5, 4, 3, 9, 6, 7]),
(4, [4, 3, 6, 5, 8, 9]),
(4, [4, 3, 5, 6, 8, 9])]
def ps : List (Nat × Nat) := [(6, 3), (6, 4), (5, 3), (6, 3), (3, 6), (3, 5), (4, 6), (3, 6), (4, 3), (3, 5), (6, 4), (5, 3), (5, 6), (3, 5), (3, 4), (6, 3), (5, 3), (3, 4), (3, 6), (4, 5), (5, 6), (4, 6), (3, 4), (5, 4), (4, 5), (6, 5), (6, 5), (5, 4)]
def Ds : Nat := 0x2048e81232458e91635d70c55239848d61231958d88c35944c95539930d9153a454d88d38d3ce54e34e3cc58c35d38d68c34e3cd80e30c3cd85032634e55235958c91035034e51132484d92132530e9103a430e99c39c38d70e32470d90c35550e65835960c75c35030e51039440d74c3a140e95435834c61435850c54d39d30d8103a040c91439830d64d31d34e74d32554d9543a134e95139944d95132484e70c39c30d96739c34e70d32044e51136044c91c3a470c80c39430d
def Ps : Nat := 0xf00004b0f000000000004fb0f000000000004eb0d0000000000004b0e0000000000004b0e00000000f000000e0000000020014b0f000000000004fb0f0000000f00004b0f000000000102100c0000000fd000000c000000000200100e000000002102000d0000000ff000000f000000000200100e000000000004eb0d0000000f0200100f0000000020014b0f0000000f0200100f0000000ff000000f000000002102000d0000000000014b0c0000000f0200000d000000002102100f000000000102100c0000000f0200000d0000000000014b0c000000002102100f
theorem os : (Tab.mk 7 7 0 Ds 83 Ps 28).Ok where
  Y := fun i hi => absurd (by change yd 0 i = 0; rw [yd_eq, Nat.zero_div, Nat.zero_mod]) hi
  D := tbl_sound 18 (ckD 7 7 cfgs) (fun y => DV 7 7 (y % 64) (y / 64 % 64) (y / 4096 % 64))
    (ckD_sound _ _ _ cfgs_ok) ds _ (by decide +kernel)
  P := tbl_sound 64 (ckQ 7) (fun y => PV 7 7 (y % 256) (y / 256))
    (fun a y h => ckP_sound _ _ _ _ _ _ h) ps _ (by decide +kernel)
def css : List (List Nat) := [cs0, cs1, cs2]
theorem hcss : ∀ c ∈ css, CK 7 7 (pk c) := by
  intro c hc
  simp only [css, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ks0
  · exact ks1
  · exact ks2
def is0 : Nat := 0x71a009020160f00e0f0002c0120f00a0f0002c0000c004160001c0140f00c0f0002c0100f0080f0002c0000c004160001c0005c0006c01919016110003000a06004160001c00d0101b1901a11000440004c0071a01d0501c010006002109020050110101f0101e19000240030a009020080e004160001c03313032130000c03113030130000c0004c004160001c02f1302e130000c02d1302c130000c0004c004160001c0005c0002c0006c01919000300180d017090240501605023010220101d1901c1900a110004002f0d000090031502a15002150011100050004020071a006120051a02b0f02a0f0000c0290f0280f0000c0002c004160001c0060f0040f0000c0020f0000f0000c0002c004160001c0006c0005c0004c0060900c0500b0100a01000300051a0270f0260f0000c0250f0240f0000c0002c004160001c0230f0220f0000c0210f0200f0000c0002c004160001c0004c01f0f01e0f0000c01d0f01c0f0000c0002c004160001c01b0f01a0f0000c0190f0180f0000c0002c004160001c0004c0006c0005c011090100500f0100e0100d01000440150d01419013190121100024003060010601703016030000c01503014030000c0002c01303012030000c01103010030000c0002c0004c0000a0005c00f0300e030000c00d0300c030000c0002c00b0300a030000c00903008030000c0002c0004c0000a0005c0006c0001c0010500301002010011900019000200020e0010600703006030000c00503004030000c0004c00303002030000c00103000030000c0004c0006c0000a0005c0001c0002c009050080100701006190051900419000340180d017090160500a11000400340d005090330900c15032150311503011000640003c
def is1 : Nat := 0x21110004402c0102b0105219051190501504f1503d1100038012120121600612000060004c028090270502605025010000400e020100a000580000a00f06000440005c02a010020100011000200530f0521300b01000300070200034014120000c013160001c00e1a0002c00d06000480000600702000340004c00a0a05113050130000c04f1304e130000c0001c0410f0400f0000c03f0f03e0f0000c0001c003050003000702000340002c04d1704c170000c04b1704a170000c0001c0450f0440f0000c0430f0420f0000c0001c0002c02d0502c0102b01000380000600702000340004c0005c0230901d0501c050031902a190021902911000600121600612000060004c02809027050260502501000040061204913033070000c04813031070000c0001c0471302f070000c0461302d070000c0001c0002c00b05000400111a0080501e05000440451303d130000c0441303c130000c0001c0431303b130000c0421303a130000c0001c0002c04113032070000c04013030070000c0001c03f1302e070000c03e1302c070000c0001c0002c00b050004000f06000440004c0100a000580000a00f06000440005c0030102a01002010011902919000110002000b0e00e1a00d06000480000600702000340004c03d0f03c0f0000c03b0f03a0f0000c0001c03203030030000c02e0302c030000c0001c00b0100030007020003400d06000480000600702000340004c0005c0002c0230901d0501c050031902a190021902911000600006c0230d01d0902e15029150241100010004020061200c1a0390f0380f0002c0000c004160001c0370f0360f0002c0350f0340f0002c0000c004160001c0006c00b0a004160001c0005c00d0101b1901a1100044
def is2 : Nat := 0x3215031150301100064012120111606413014120000c013160001c00e1a0002c00a0a0490f0480f0000c0470f0460f0000c0001c0002c0005c00b0e00e1a03303031030000c02f0302d030000c0001c0005c0002c0006c00a010003000d06000480000600702000340004c0031902a190021902e150291500010011120640f013120000c00e160001c00a060490b0470b0000c0001c0004c00b0a00e160331b02f1b0000c0004c0001c0005c0140e00a060480b0460b0000c0311b02d1b0000c0005c0001c0004c0006c01619000200010a02c1903b19000280530b0520f00020013120000c00e160001c0161a000280071a0002400a060510f0410b0002004f0f03f0b000200000c0001c04d1304b130000c0450b0430b0000c0001c03b19000280071a000240004c00b0a00e160630f0620f0000c0321b02e1b0000c03a190002003d0b03b0b0000c03c1903b19000280004c0001c0005c0140e00a060610f0600f0000c0400b03e0b0000c03a190002005f0f05e0f0000c0301b02c1b0000c03a19000200005c0001c04c1304a130000c0440b0420b0000c0001c00b0a03c0b03a0b0000c0001c0005c03c1903b19000280004c0006c0002c0230501d0101c010031502a1500215000500060e03309028050270102601000640240d023090220901d0501c0502e11029110006000d02012160060e0006001c0902d05000100160205d0705c130000c05b1305a130000c0002c004160001c0130e0590f0580f0000c004160001c0002c0006c00a06004160001c0004c0350d0005000b0a004160001c0020e05703056030000c05503054030000c0004c004160001c0150e0006c0002c03309000640005c0200d0390d0110901f090380501e050371903615
def is3 : Nat := 0x420501e0500044009120000c0001c01a19000110002007a130030600040079130430501e0500044009120000c004160001c03e1903b1903f1100028078130030600040077130420501e05000440051200004009120000c004160051200004009120000c0001c076130010600040075170420501e0500044009120000c07413073030010500040072170420501e0500044009120000c0001c00011000200051a00024071130030600040070130430501e0500044009120000c004160001c03c1903b1903f11000280002c0000a0051200004011120190601a19000200140a0411903b190002806f0f0381703a190002006e0b03c1903b19000280002c009120000c0041603617034170002c0011901a1900020009120000c0001c0420501e0501a11000440005c0150e00d060180606d0706c070002c0000a0005c0001c0011903f19000110002003c0504005000480006c012020051a06b0f06a0f0002c0690f0680f0002c0000c004160001c0070f0030f0002c0050f0010f0002c0000c004160001c0006c0005c000240030600040045050440501919018190161100030007020071a000240020e001060690302a030000c06803028030000c0006c0001c0000a0005c0002c0051900040047050120500701006190041904611000340004c0111205d0f05b1b0004c009120000c00e16059170004c009120000c0001c03d19000200170a03e1903b19000280671305c1b00020009120000c00e160001c0161a000280071a000240660f05a1b03a19000200651703c1903b1900028009120000c0041605817009120000c0011903a19000200001c0004c0002c0000a0005c0150e0006c04d0504c0504b0504a010360104911000580340d005090330900c15
def is4 : Nat := 0x22190004000b0f0400302219000400000c004160001c00d0f0460302219000400090f03e0302219000400000c004160001c0005c0006c0002c0004c0010902f0500a010191901819016110003001112019060061a01717015170000c00f1700d170000c0004c01617014170000c00e1700c170000c0004c0005c0006c0001c01619000200010a0411903b19000280840f0750f0000c004160001c0061a000200181a0002800a06004160061a000200001c0181a000280004c00b0a004160061a000200001c0005c07b0f0720f0000c004160001c07c17073170000c01317011170000c0001c03a190002007d0b0740b0000c004160001c03c1903b190002800a060041600b17009170000c03a19000200001c06d1b06c1b0000c004160001c03c1903b19000280004c00b0a0041601217010170000c00a17008170000c0004c0011903a19000200001c0005c0006c0002c011090340501e05005010330101a110004402f0d000090031502a15002150011100050006120030600c0e0010500201000200020e0010606b0302b030000c0000a0005c06a03029030000c0000a0005c0006c0001c0002c03005007010061900519004190003400a110004001112019060111a03717009120000c0005c0001c01a190002008313009120000c004160001c0140a0005c0411903b19000280820f009120000c004160001c0111a0002008113009120000c004160001c03c1903b19000280800f0391703a190002007f0b03c1903b1900028009120000c004160351703a19000200041603b1900028009120000c0001c0005c0002c0150e0006c01b0501e0500e010480101a11000440111207e1300106000400190600044009120000c07d1307c03001050004007b17
def is5 : Nat := 0x121201216005120250104e01000040061206417009120000c014160001c0131a0002c0150e0006c00b05000400111a0080501e0500044053130521700b050004000f0600044009120000c014160001c0131a0002c0150e04d1b04b1b0002c009120000c04c1b04a1b0002c009120000c0001c02c0502b05000480006c0004c0000a00f06000440005c0100a0005802a0100201001190291900011000200230d01d0902e150291502411000100030a0061206407052070000c004160001c0151a0002c01b0a004160001c0151a0002c0005c0080e004160001c04903041030000c004160001c0470303f030000c004160001c0005c0002c0006c02219000400120200c1a07c0f0730f0005c0000c004160001c0170f0150f0005c0130f0110f0005c0000c004160001c0006c0002401a06004160001c02219000400151a00f0f04803
def ss1 : List (Nat × Nat) := [(147457,46438),(16385,177506),(1,49152)]
def ss2 : List (Nat × Nat) := [(34210177,234225278),(34079105,234028670),(34078977,233897718),(34078721,233897332),(33554433,91799668),(1,50380800)]
def rs : List Nat := [is0, is1]
def gs : List Seg := [([is2, is3], ss1),([is4, is5], ss2)]
theorem trees : SV 7 7 (2 ^ 0) (0) :=
  tree_seg _ _ _ _ _ _ css hcss os rs gs _ _ (by decide +kernel)

def cq0 : List Nat := [
0xa98700116543440099800989000,0xa98700116543440099800981000,0xa98700116543440099800189000,0xa98700116543440099800181000,0xa98700116543440091800989000,
0xa98700116543440091800981000,0xa98700116543440091800189000,0xa98700116543440091800181000,0xa9871001654344000c008199000,0xa9871001654344000c008191000,
0xa98700116543440019800989000,0xa98700116543440019800981000,0xa98700116543440019800189000,0xa98700116543440019800181000,0xa94300118765440000098119000,
0xa94300118765440000018119000,0xa98700116543440011800989000,0xa98700116543440011800981000,0xa98700116543440011800189000,0xa98700116543440011800181000,
0xa94300118765440000098111000,0xa94300118765440000018111000,0xa98710006543440080908999000,0xa98710006543440080908199000,0xa98700116543440080908919000,
0xa98700116543440080908119000,0xa98710006543440080908991000,0xa98710006543440080908191000,0xa98710006543440080900991000,0xa98710006543440080900191000,
0xa98700116543440080908911000,0xa98700116543440080908111000,0xa98700116543440080900911000,0xa98700116543440080900111000,0xa98710006543440080108999000,
0xa98710006543440080108199000,0xa98710006543440080108991000,0xa98710006543440080108191000,0xa98710006543440080100991000,0xa98710006543440080100191000,
0xa98700116543440080108919000,0xa98700116543440080108119000,0xa98700116543440080108911000,0xa98700116543440080108111000,0xa98700116543440080100911000,
0xa98700116543440080100111000,0xa94300118765440000098199000,0xa94300118765440000018199000,0xa94300118765440000098191000,0xa94300118765440000018191000,
0xa98701006543440080900924000,0xa98701006543440080900124000,0xa9870110654344008c008999000,0xa9871001654344008c008991000,0xa9870110654344008c008919000,
0xa9871001654344008c008911000,0xa9870110654344008c008199000,0xa9871001654344008c008191000,0xa9870110654344008c008119000,0xa9871001654344008c008111000,
0xa98701106543440084008999000,0xa98710016543440084008991000,0xa98701106543440084008919000,0xa98710016543440084008911000]
theorem kq0 : CK 8 8 (pk cq0) := CK_of4 _ _ cq0 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cq1 : List Nat := [
0xa98701106543440084008199000,0xa98710016543440084008191000,0xa98701106543440084008119000,0xa98710016543440084008111000,0xa9871001654344000c008119000,
0xa9871001654344000c008111000,0xa98300107654440000098111000,0xa98300107654440000018111000,0xa9870101654344008a809a8a000,0xa9870101654344008a801a8a000,
0xa987011065434400a88089a8000,0xa987011065434400a88081a8000,0xa9870101654344008a80928a000,0xa9870101654344008a80128a000,0xa987011065434400a8808928000,
0xa987011065434400a8808128000,0xa987011065434400a4800928000,0xa987011065434400a4800128000,0xa987011065434400a0a00928000,0xa987011065434400a0a00128000,
0xa987110065434400a0900928000,0xa987110065434400a0900128000,0xa987011065434400a0800928000,0xa987011065434400a0800128000,0xa987100165434400a880a889000,
0xa987100165434400a880a881000,0xa9871001654344002880a889000,0xa9871001654344002880a881000,0xa987011065434400a8808989000,0xa987100165434400a8808981000,
0xa987011065434400a8808189000,0xa987100165434400a8808181000,0xa98701106543440028808989000,0xa98710016543440028808981000,0xa98701106543440028808189000,
0xa98710016543440028808181000,0xa98711006543440020900928000,0xa987110065434400a0100928000,0xa98711006543440020100928000,0xa987110065434400a080aa89000,
0xa987110065434400a080a289000,0xa987201165434400a080aa81000,0xa987201165434400a080a281000,0xa987010065434400a090082a000,0xa9870100654344002090082a000,
0xa987010065434400a010082a000,0xa9870100654344002010082a000,0xa9871000654344002080aa89000,0xa9871000654344002080a289000,0xa9871000654344002080aa81000,
0xa9871000654344002080a281000,0xa9870101654344008a80981a000,0xa9870101654344008a80181a000,0xa987001065434400a4800981000,0xa987001065434400a0a00981000,
0xa987001165434400a0900981000,0xa987001065434400a0800981000,0xa987001065434400a4800181000,0xa987001065434400a0a00181000,0xa987001165434400a0900181000,
0xa987001065434400a0800181000,0xa98710016543440001a09209000,0xa9870010654344008980a889000,0xa9871001654344008980a881000]
theorem kq1 : CK 8 8 (pk cq1) := CK_of4 _ _ cq1 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cq2 : List Nat := [
0xa9870010654344008180a889000,0xa9871001654344008180a881000,0xa9870010654344000980a089000,0xa9871010654344000980a081000,0xa9870010654344000180a089000,
0xa9871010654344000180a081000,0xa98700106543440089808989000,0xa98700106543440089808981000,0xa98700106543440089808189000,0xa98700106543440089808181000,
0xa98700106543440081808989000,0xa98700106543440081808981000,0xa98700106543440081808189000,0xa98700106543440081808181000,0xa9870101654344008a809a82000,
0xa9870101654344008a801a82000,0xa987011065434400288089a8000,0xa987011065434400288081a8000,0xa9870101654344008a809282000,0xa9870101654344008a801282000,
0xa98701106543440028808928000,0xa98701106543440028808128000,0xa98701106543440024800928000,0xa98701106543440024800128000,0xa98701106543440020a00928000,
0xa98701106543440020a00128000,0xa98711006543440020900128000,0xa98701106543440020800928000,0xa98701106543440020800128000,0xa98710016543440028a08909000,
0xa98710016543440028a08109000,0xa9870101654344008a809812000,0xa9870101654344008a801812000,0xa98700106543440024800981000,0xa98700106543440020a00981000,
0xa98710006543440020900981000,0xa98700106543440020800981000,0xa98700106543440024800181000,0xa98700106543440020a00181000,0xa98710006543440020900181000,
0xa98700106543440020800181000,0xa98400117653440008209012000,0xa98000017654335000120a009000,0xa980001076543350012080090000,
0xa9000017654325000a001012000,0xa9800107543340012080010000,0xa987110065434400a0100128000,0xa98711006543440020100128000,0xa98701006543440080100924000,
0xa98701006543440080100124000,0xa9870101654344009a808288000,0xa9870101654344001a808288000,0xa98701016543440092808288000,0xa98701016543440012808288000,
0xa87011065433400a0200928000,0xa8701106543340020200928000,0xa87011065433400a0200128000,0xa8701106543340020200128000,0xa987001065434400a8802889000,
0xa987100165434400a8802881000,0xa98700106543440028802889000,0xa98710016543440028802881000,0xa987110065434400a0802a89000,0xa987110065434400a0802289000]
theorem kq2 : CK 8 8 (pk cq2) := CK_of4 _ _ cq2 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cq3 : List Nat := [
0xa987201165434400a0802a81000,0xa987201165434400a0802281000,0xa987010165434400a0900822000,0xa98701016543440020900822000,0xa987010165434400a0100822000,
0xa98701016543440020100822000,0xa98710006543440020802a89000,0xa98710006543440020802289000,0xa98710006543440020802a81000,0xa98710006543440020802281000,
0xa9871010654344008980a828000,0xa9871010654344008180a828000,0xa9871010654344000980a028000,0xa9871010654344000180a028000,0xa98710106543440089808928000,
0xa98710106543440081808928000,0xa98710106543440089808128000,0xa98710106543440081808128000,0xa98710106543440089802828000,0xa98710106543440081802828000,
0xa8700106543340020200981000,0xa8700106543340020200181000,0xa8700016543340020200901000,0xa800016543240020200101000,0xa9870110654344001a00c098000,
0xa9870110654344001a00c018000,0xa94300108765440000098124000,0xa94300108765440000018124000,0xa98711016543440024801a09000,0xa98720116543440024801a01000,
0xa98711106543440024801209000,0xa943011087654400000128a4000,0xa9800101765433500a0801a09000,0xa9800101765433500a0801209000,
0xa9801010765433500a0801a01000,0xa9801010765433500a0801201000,0xa98710016543440009a0981a000,0xa987001165434400a0100981000,
0xa98710016543440009a09812000,0xa98710006543440020100981000,0xa9870010654344001a0020c0000,0xa9860130754344000920801a000,0xa98710016543440028901809000,
0xa98710016543440028901801000,0xa98710016543440020901809000,0xa98710016543440020901801000,0xa98710016543440028a01a09000,0xa98710016543440028a01a01000,
0xa980100076543350020801a09000,0xa980100176543350020a01a01000,0xa980100076543350020901a01000,0xa980100076543350020801a01000,
0xa980010176543350020a01209000,0xa980010176543350020801209000,0xa9840101765344000020a012000,0xa98601007543440012010090000,
0xa980101076543350020801201000,0xa9860010754344000a008012000,0xa98700106543440020800c01000,0xa98700106543440020800901000,0xa98700106543440020800801000,
0xa9800016543340020a00101000,0xa9810006543340020900101000,0xa9800106543340020800101000]
theorem kq3 : CK 8 8 (pk cq3) := CK_of4 _ _ cq3 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cq4 : List Nat := [
0xa94301108765440000012824000,0x98600107543340002008012000,0xa987001165434400a0100181000,0xa9860130754344000120801a000,0xa98710006543440020100181000,
0xa98710016543440009a0181a000,0xa9871001654344000920181a000,0xa98710016543440009a01812000,0xa98710016543440009201812000,0xa98700116543440081a00c09000,
0xa98700116543440081a00c01000,0xa98700116543440081200c09000,0xa98700116543440081200c01000,0xa54300119876440000409812000,0xa54300119876440000401812000,
0xa98710016543440081a01a09000,0xa98710016543440081201a09000,0xa98710016543440081a01a01000,0xa98710016543440081201a01000,0xa98710016543440081a01209000,
0xa98710016543440081201209000,0xa98710016543440081a01201000,0xa98710016543440081201201000,0xa98710016543440001a01209000,0xa98710016543440001201209000,
0xa98700116543440081900c09000,0xa98700116543440081900c01000,0xa98700116543440081100c09000,0xa98700116543440081100c01000,0xa54300119876440000409811000,
0xa54300119876440000401811000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,
0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,
0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,
0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,
0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,
0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,
0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000,0xa98700116543440099800989000]
theorem kq4 : CK 8 8 (pk cq4) := CK_of4 _ _ cq4 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def dq : List (Nat × List Nat) := [(3, [6, 4, 3, 5, 7]),
(4, [4, 5, 3, 6, 9, 10]),
(4, [3, 4, 5, 10, 8, 9]),
(4, [3, 4, 6, 5, 8, 9]),
(4, [3, 4, 6, 5, 8, 9]),
(5, [4, 3, 6, 5, 7, 9, 10]),
(4, [6, 3, 4, 5, 7, 9]),
(4, [6, 3, 5, 4, 7, 9]),
(4, [3, 5, 4, 6, 8, 9]),
(3, [3, 4, 6, 5, 10]),
(3, [3, 6, 4, 5, 10]),
(5, [3, 4, 6, 5, 10, 8, 9]),
(4, [3, 6, 5, 10, 8, 9]),
(5, [6, 3, 4, 5, 8, 7, 9]),
(4, [6, 3, 5, 8, 7, 9]),
(4, [5, 3, 4, 7, 6, 8]),
(4, [3, 9, 8, 10, 4, 6]),
(4, [3, 9, 8, 10, 5, 6]),
(4, [3, 9, 8, 10, 4, 5]),
(4, [6, 7, 9, 8, 3, 4]),
(4, [6, 7, 9, 8, 3, 5]),
(4, [5, 6, 8, 7, 3, 4]),
(4, [6, 3, 4, 7, 5, 8]),
(3, [3, 9, 4, 5, 10]),
(4, [3, 4, 6, 5, 8, 10]),
(3, [5, 8, 6, 3, 10]),
(4, [5, 4, 3, 10, 6, 8]),
(4, [4, 3, 5, 7, 9, 10]),
(3, [5, 6, 4, 3, 10]),
(4, [4, 5, 3, 6, 9, 10]),
(4, [3, 6, 4, 9, 5, 10]),
(4, [3, 6, 5, 10, 4, 9]),
(5, [6, 3, 4, 5, 7, 8, 9]),
(4, [6, 3, 5, 7, 8, 9]),
(4, [5, 3, 4, 6, 7, 8]),
(5, [4, 3, 5, 6, 7, 9, 10]),
(4, [4, 3, 6, 7, 9, 10]),
(5, [6, 3, 5, 4, 7, 8, 9]),
(4, [3, 4, 5, 6, 8, 9]),
(0, []),
(4, [6, 4, 3, 5, 8, 9]),
(0, []),
(0, []),
(3, [6, 4, 3, 5, 8]),
(4, [6, 3, 5, 8, 4, 7]),
(4, [5, 3, 6, 8, 4, 7]),
(3, [4, 6, 3, 5, 7]),
(5, [3, 4, 9, 5, 6, 8, 10]),
(4, [5, 4, 3, 10, 7, 8]),
(4, [3, 4, 6, 5, 8, 10]),
(4, [6, 3, 4, 7, 8, 9]),
(4, [6, 4, 3, 5, 7, 9]),
(0, []),
(4, [5, 3, 6, 8, 4, 10]),
(5, [5, 3, 6, 4, 10, 7, 8]),
(4, [5, 4, 3, 6, 7, 8]),
(4, [4, 3, 6, 7, 5, 10]),
(4, [4, 3, 5, 10, 6, 7]),
(3, [3, 6, 5, 4, 9]),
(4, [6, 4, 3, 5, 8, 9]),
(4, [5, 3, 4, 10, 7, 8]),
(5, [3, 4, 10, 5, 6, 8, 9]),
(4, [3, 5, 4, 6, 9, 10]),
(3, [5, 7, 4, 3, 10]),
(4, [6, 4, 3, 5, 7, 9]),
(3, [4, 6, 3, 5, 10]),
(3, [5, 6, 3, 4, 7]),
(4, [4, 5, 3, 9, 6, 7]),
(4, [3, 4, 5, 6, 8, 10]),
(4, [5, 3, 4, 10, 6, 8]),
(3, [4, 7, 5, 3, 9]),
(4, [3, 5, 4, 6, 8, 10]),
(4, [3, 4, 6, 5, 9, 10]),
(3, [5, 4, 3, 6, 8]),
(3, [4, 7, 5, 3, 10]),
(4, [4, 7, 5, 10, 3, 6]),
(4, [5, 3, 6, 4, 7, 8]),
(3, [3, 5, 6, 4, 10]),
(3, [3, 6, 5, 4, 10]),
(4, [4, 6, 3, 9, 5, 10]),
(3, [5, 6, 3, 4, 10]),
(3, [4, 9, 3, 5, 10]),
(4, [5, 3, 6, 7, 4, 10]),
(4, [4, 6, 3, 9, 5, 7]),
(4, [6, 3, 4, 5, 7, 8]),
(4, [3, 6, 4, 10, 8, 9]),
(4, [3, 5, 4, 6, 9, 10]),
(4, [3, 4, 5, 6, 9, 10]),
(4, [5, 4, 3, 6, 7, 8]),
(0, []),
(0, []),
(0, []),
(4, [5, 6, 3, 10, 7, 8]),
(4, [6, 3, 4, 5, 8, 9]),
(4, [6, 3, 5, 4, 8, 9]),
(0, []),
(0, []),
(4, [3, 4, 5, 6, 8, 10]),
(4, [6, 4, 3, 5, 7, 8]),
(3, [5, 7, 6, 3, 10]),
(4, [5, 4, 3, 10, 6, 7]),
(4, [4, 3, 6, 5, 9, 10]),
(4, [4, 3, 5, 6, 9, 10]),
(4, [3, 5, 4, 6, 8, 9]),
(4, [3, 4, 5, 6, 8, 9])]
def pq : List (Nat × Nat) := [(3, 6), (3, 6), (4, 6), (5, 3), (4, 5), (5, 6), (4, 5), (3, 5), (5, 3), (3, 5), (3, 6), (6, 4), (6, 3), (4, 6), (5, 3), (3, 5), (6, 3), (6, 4), (5, 6), (6, 3), (5, 4), (3, 4), (3, 4), (5, 4), (3, 4), (6, 5)]
def Dq : Nat := 0x2038d80e32448e91232858ea1635a30d84e34c3ce38f31948d65232854d38f34c3cd34f31538d98e36638caa031a48c95032958da653a934ea6532a34ea8d31548da5032a40e50e36630d84c3a540ea543a134e95139034ea4c39830da103a630eaa036954e64d32534ea513a944c54d3a954da5434d3ce60d31944c84c36854e96135030e51035444d50c3523cd48f31930da6b3a034e65136444c91139548e65635958ca2536894c90e32848e9103a850ea1436134ca2539444c55439960d65832180e86036180c51039850d61432880da2032830ea0c36030e61235848c91032034c80c36880e90c39630d
def Pq : Nat := 0x4fb0f0000000ff000000f0000000f00004b0f0000000fd000000c00000000f000000e0000000000004b0e000000002102000d000000000004eb0d0000000020014b0f000000000102100c0000000f0200100f000000000200100e0000000020014b0f000000002102100f0000000000014b0c000000000102100c0000000f0200000d0000000f0200100f000000000200100e0000000000004b0e000000000004fb0f0000000f00004b0f0000000f0200000d0000000000014b0c000000002102100f000000002102000d
theorem oq : (Tab.mk 8 8 0 Dq 105 Pq 26).Ok where
  Y := fun i hi => absurd (by change yd 0 i = 0; rw [yd_eq, Nat.zero_div, Nat.zero_mod]) hi
  D := tbl_sound 18 (ckD 8 8 cfgs) (fun y => DV 8 8 (y % 64) (y / 64 % 64) (y / 4096 % 64))
    (ckD_sound _ _ _ cfgs_ok) dq _ (by decide +kernel)
  P := tbl_sound 64 (ckQ 8) (fun y => PV 8 8 (y % 256) (y / 256))
    (fun a y h => ckP_sound _ _ _ _ _ _ h) pq _ (by decide +kernel)
def csq : List (List Nat) := [cq0, cq1, cq2, cq3, cq4]
theorem hcsq : ∀ c ∈ csq, CK 8 8 (pk c) := by
  intro c hc
  simp only [csq, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact kq0
  · exact kq1
  · exact kq2
  · exact kq3
  · exact kq4
def iq0 : Nat := 0x31130000c0041a0001c01413030130000c0041a0001c0003c0131b0071b0000c0121b0061b0000c0001c0111b0051b0000c0101b0041b0000c0001c0003c0006c001060004c00f1302f130000c0041a0001c00e1302e130000c0041a0001c0003c00d1b0031b0000c00c1b0021b0000c0001c00b1b0011b0000c00a1b0001b0000c0001c0003c0006c001060004c0007c0002c002050080100301000300070500605000580021d00c1d00b1d00a19009190001000b0e00a020091e02d0f02c0f0000c02b0f02a0f0000c0001c0080e0290f0280f0000c0001c0006c0270f0260f0000c0250f0240f0000c0001c0080e0230f0220f0000c0001c0006c0007c001060004c0005c000240051d00030000020001e000240040100034001020001e0091e0210f0200f0000c01f0f01e0f0000c0001c01d0f01c0f0000c01b0f01a0f0000c0001c0007c0080e0190f0180f0000c0170f0160f0000c0007c0001c0006c001060004c0005c00301000300041d000240003c00706006060150f004160000c0140f004160000c0002c01317012170000c01117010170000c0002c0005c001020003c00f0f004160000c00e0f004160000c0002c00d1700c170000c00b1700a170000c0002c0005c001020003c0006c005120090f004160000c0080f004160000c0006c001020003c0004c00717006170000c00517004170000c0002c001020003c00317002170000c00117000170000c0002c001020003c0006c0005c0007c0001c002010011d0001d0002000701006010004800f0900e0500d050021900c1900b190006000312002120010600002000340004c0002c0160d0150901405013050121d0111d0101d0007402e1100f0d02d0d00e0900d0900a150091500070
def iq1 : Nat := 0x270502601004010231d0251d0241d000340004c00d120010600d0604b0f04a0f0000c0001c0230500b010011d00020003120490b0480b0000c0002c0270502601004010231d0251d0241d000340004c0007c0340903309025050320503115000540006c0421102c0d0160d0171901f1901e1904115000740005c00e0e00a1600a1a047170041e0002c0051a0001c00f170041e0002c0051a0001c0000c046170041e0002c0051a0001c00e170041e0002c0051a0001c0000c0004c04517044170000c00917008170000c0001c0041e0002c0006c04317042170000c04117040170000c0001c03f1703e170000c03d1703c170000c0001c0002c03b1703a170000c03917038170000c0001c03717036170000c03517034170000c0001c0002c0006c0007c00c0a0005c00c01000200080501b010050101a1d0191d00a19009190001001d0d01c090000500040001020001e0091e0330f0320f0000c0011a0001c00c0e0006c00d120007c001060004c0005c0170500301000300181d000240160d0220902105020050171901f1901e190007404a110490d007090060903e1504815000680003c00a160021200a060090202d1302b130002c02713025130002c0000c02c1302a130002c02613024130002c0000c0001c00c0a0005c00812029130002c00812023130002c0000c00812028130002c00812022130002c0000c0001c00c0a0005c0007c0006c00034005010004000006000020003400405000440010600002009020211301d130000c0201301c130000c0001c01f1301b130000c01e1301a130000c0001c0002c0081201913017130000c01813016130000c0001c0002c0007c00c0a0005c0006c003050004000401000340004c0070a0060a01513
def iq2 : Nat := 0x80e0011a00f1a023050281d0002000f1a027050251d000340001c0080e0011a05e0f05c0f0000c0230500b01000200110a04a070002c0270502601004010231d0251d0241d000340001c0004c0006c0007c034090330902c0501605031150005403f1102b0d0021900c1900b19001150006000f02001020000606e0306d030002c07217071170002c0001c06c0306b030002c0701706f170002c0001c0000c00d0607217071170002c0001c00d060701706f170002c0001c0000c0004c06e0306d030002c06a17069170002c0001c06c0306b030002c06817067170002c0001c0000c00d0606a17069170002c0001c00d0606817067170002c0001c0000c0004c0007c0003406603065030002c06403054030002c0000c0011a0001c06603065030002c06403054030002c0000c0011a0001c0007c00d060011a0001c0004c035010005003a0503901038010371d0181d036150002403c090360903b050004400c0e0010202f1d0000400a060020606317062170000c06117060170000c0002c05f1705e170000c05d1705c170000c0002c0007c0001c0020100b010011d02b1d02b1500020003120020605b1705a170000c05917058170000c0007c0001c0002c02601004010231d02c1d0241d02815000340100a0031202803018030000c0011a0001c02203016030000c0011a0001c0004c0002c01b1d0003002e0500f0102d0100e1d00d1d00315000500300902805000400570f0560f0000c0550f0540f0000c000300530f0520f0000c00401000340510f0500f0000c02a0102901000480011a00f1a023050281d0002000f1a027050251d000340001c0010600d0604f0f04e0f0000c0001c0230500b010011d000200031204d0b04c0b0000c0002c
def iq3 : Nat := 0x251d0241d000340004c0007c0160d0370902505032050171901f1901e19000740006c046110350d0330904715031150005400a1600a1a00c0a00006000440130901101010010000400c0a000060090601f17019170000c01b17017170000c0001c01e17018170000c01a17016170000c0001c0002c00c0e0006c0007c040090005000405000440020100c0100b010011d0091d02b150002000f1100e0d00a190091902e15000100100e002060011a00a0601309000040021e08d1708c170000c08b1708a170000c0002c08917088170000c08717086170000c0002c0006c0007c00b090020102b1d02b150002008517084170000c00d1e0002c08317082170000c00d1e0002c0006c0081208117080170000c07f1707e170000c0006c0002c0007c01e090260102c1d0241d02815000340001c0061e00a060070f0011a0001c0050f0011a0001c0000c0030f0011a0001c0010f0011a0001c0000c0004c0060f0011a0001c0040f0011a0001c0000c0020f0011a0001c0000f0011a0001c0000c0004c0006c000500007c03e0503d0101d1d000150002800a0600509003010051d0003003f0902b05000400110a0021e000200121e0001e07d170011a0001c0080e0011a0001c0006c01b1d000300000c0360103b1d0002400d1e0002c007020003807c0f07b0f0003007a0f00401000340790f02a0102901000480780f0770f000300760f00401000340750f02a0102901000480000c00f1a0011a0360103b1d000240011a02a010201d0004800f1a0011a0360103b1d000240011a02a010201d000480000c0001c0010600d0605f0f05d0f0000c0001c0230500b010011d000200110a0740b0730b0000c0002c0270502601004010251d0241d000340004c
def iq4 : Nat := 0x3400702000380ab1300a02000300aa1702705004010003400702000380000c0011a00f1a02705000340011a00f1a02705000340000c0001c0021e000200121e0a90b0000c0011a0001c0430503c010360103b1d000240061e00028004060011a05707027050260100401000340011a05707027050260100401000340000c0021e000200011a0360103b1d000240001c0061e000280004c00d1e0002c0a80f0a70f000300a60f00401000340a50f02a0102901000480a40f0a30f000300a20f00401000340a10f02a0102901000480000c00f1a0011a0360103b1d000240011a02a010201d0004800f1a0011a0360103b1d000240011a02a010201d000480000c0001c0010600d060630f0610f0000c0001c0230500b010011d00020008120a00b09f0b0000c0002c0270502601004010231d0251d0241d000340004c0007c0420902c05016050021900c1900b190006000f020160d0250501e190007400a1600a1a0130a000060004400c0100020000100080e0011a00f1a0021e0620f0600f0000c0007c0004c0230500b010281d0002000f1a09e0f09d0f0000c0081204e070002c0007c0004c0270502601004010231d0251d0241d000340001c0420902c05016050021900c1900b190006009c0f09b0f0000c09a0f0640f0000c000300990f0980f0000c00401000340970f0960f0000c02a0102901000480011a00f1a023050281d0002000f1a027050251d000340001c0010600d060950f0940f0000c0001c0230500b010011d00020003120930b0920b0000c0002c0270502601004010231d0251d0241d000340004c00d120010600d060910f0900f0000c0001c0230500b010011d000200031208f0b08e0b0000c0002c0270502601004010231d
def iq5 : Nat := 0x450d03a09033090390502505038050251d000540002c0006c0421102c0d0160d01e190411500074004010231d0241d0301905c1902815000340070200a1a0001000a160000602b0d04b090006000312000060b1030b0030005c03303032030005c0000c0011a0001c00c0e0006c00d060011a0001c0004c0b1030b0030005c03303032030005c0000c0011a0001c00c0e0006c00d060011a0001c0004c0007c000500002c0430d02c0d0160d03c09036090007404e0504d0504c1d020190004406801067010661d0651d064190631906215000380021600a1600a1a0100a0090602b17029170000c02517023170000c0001c02a17028170000c02417022170000c0001c0002c00c0e0006c0007c00044005050020100c0100b010011d0091d0002000a1900919000100100e002060011a0001c0061e0002800d1d000400100e0130f0110f0000c0011a0001c00d0f00b0f0000c0011a0001c0004c0120f0100f0000c0011a0001c00c0f00a0f0000c0011a0001c0004c0006c00d1d000400007c02e0900f0502d0500e0100d010021900c1900b190006000102012120af030ae030002c09a03055030002c0000c0011a0001c00c0e0006c0af030ae030002c09a03055030002c0000c0011a0001c00c0e0006c0007c038010004400f0200d060011a0001c038010004400c0e0006c0004c047090460504501035010441d0331d0002400f020100a0031202903019030000c0011a0001c02303017030000c0011a0001c0004c0002c01b1d000300006c00a0902e050280500f0102d0100e1d00d1d000400160d0171901f1901e190007401b110190d00815003150005000a1600a1a0130a000060004400c0100020000100ad1300a02000300ac0b0270500401
def iq6 : Nat := 0x6c0004c0007c0001c0011d0001d000200540100048022090070900609021050200504815000680421102c0d0160d0171901f1901e19041150007400a1600a1a00010002160d70f0d60f0000c00f1a0001c0d50f0d40f0000c00f1a0001c0007c0080e00f1a0001c0006c00d0609c0709b070006c09c0709b070006c0000c008120007c0001c00d1e00d060d31f0d21f0000c0001c0007c0002c0004c038050251d000540100e002060a8070a4070006c008120007c0a8070a4070006c008120007c0000c00d1e0d11f0007c00d1e0d01f0007c0000c0002c00f06008120007c00f06008120007c0000c00d1e0cf1f0007c00d1e0ce1f0007c0000c0002c0004c0001c02c1d000400110a00d1e0cd1f0cc1f0000c00f1a0001c0007c0002c0110a00d1e00d060cb1f0ca1f0000c0001c0007c0002c0004c038050251d000540005c03f110470d02b0d0460905309045050350500b1900115000600090200216000020c5030c4030002c0c9170c8170002c0001c0c3030c2030002c0c7170c6170002c0001c0000c00d060c9170c8170002c0001c00d060c7170c6170002c0001c0000c0004c0c5030c4030002c0c1170c0170002c0001c0c3030c2030002c0bf170be170002c0001c0000c00d060c1170c0170002c0001c00d060bf170be170002c0001c0000c0004c0007c000240005c051090360904f090500503b0500044000020001e00024007090520502005000680031200c0e02f0904f050002400c0e00206002160bd170bc170000c0bb170ba170000c0007c0005c0001c0230d01e0902c1d000400b90f0b80f0005c0b70f0b60f0005c0000c00f1a0001c00d060b51b0b41b0000c0001c0004c00d1200d060b31b0b21b0000c0001c0004c0007c
def iq7 : Nat := 0x2a030006c0200301e030006c0000c0011a0001c0002c01b1d0003000e1d00d1d003150005005c09000400000601616012060401d0002000b0a0581d01d1d000280e91307d1f05a1d000200e81b05b1d01d1d000280002c00f160000c0011a07b17077170002c00f160000c0011d0401d000200001c00c0e0006c0160100315000500360903b05000440010600d0607c1700f160000c0781700f160000c0002c07a17076170002c00f160000c000540110e0006c0001c00b010011d0311d02b15000200100a003120e70300c0e0006c0e61f0000c0011a0001c01e050002400a020e50300c0e0006c0e41f0000c0011a0001c0002402603024030006c01c0301a030006c0000c0011a0001c02d1d000400002c01b1d0051d0003000d0600b0a0e00b0002c0581d01d1d0002800f160000c0011a07b17077170002c00f160000c0011d0401d000200001c00c0e0006c0590501601000440400900315000500004c0070a00a020e3170e2170002c0011a0001c0e1170e0170002c0011a0001c0000c001060004c00c0e0006c0002401b1d0051d040150003005b0905f0905e0505d05000580007c01506006060011a00916010010000400c0e03d0901d0502b15000200001c007060df070011a0001c00f160000c001060004c00d12001060004c0007c04e09033090005405705056050550101d1d00015000280006c000480005c0140e00a020091e0b10f001060004c0de170000c0011a0001c0dd170dc170000c0011a0001c0002c00c0e0006c00d12001060004c0007c0005c0002401b1d0051d0003000706006060db0f0a5170005c00f160000c0da0f0a1170005c00f160000c0002c00c0e0006c00d120d91b00f160000c0d81b00f160000c0002c00c0e
def iq8 : Nat := 0x1c02b15000200001e000060004400f160000c0011a0001c0591d03615000240fa1700f160000c0011a0001c05b1d01d1d00015000280100a0f50b0f40b000240a91305a1d000200f50b05b1d01d1d0002800f160000c0011a0a31705a1d000200011a01d1d0002800f160000c0001c00d060e10b05b1d01d1d0002800f160000c0011a0a31705a1d000200011a01d1d0002800f160000c0001c0004c03b05000440600900315000500f9130aa1f05a1d000200151e0002800f160000c0181a0001c00d060010601d1d0002800f160000c0011a0a21705a1d000200011a01d1d0002800f160000c0001c0004c0340903309025050320503115000540170e0011a00916000040110e00c0e04009005050005002b15000200001c0006c0002c003120f8170f70704709000500f61f0440903309000540f5170a91f04709000500f41703309000540000c0011a0001c001060e7030470900050001060330900054001060a30304709000500010603309000540000c0011a0001c0004c00c0e0ae0f001060004c0650f001060004c0000c0011a0001c0440903309000540006c01f0501e050002400a020f3170f217000500f11703309000540f01707d0b04709000500e91f0440903309000540000c0011a0001c001060e5030470900050001060330900054001060770304709000500010603309000540000c0011a0001c0004c00c0e0ef170ee170000c0011a0001c03309000540006c01f050002400a060ed170ec170000c0011a0001c0eb170ea170000c0011a0001c0006c0005005c0902d1d000400002c01b1d0051d040150003000d1200a060020607c17078170002c00f160000c0110e0006c0001c00b010011d02b1d02b15000200100a0031202c03
def iq9 : Nat := 0x10903f0501b1d0051d0003001616012060401d0002000b0a0581d01d1d000280f80b0f613000240f71b05a1d000200f80b05b1d01d1d000280002c00f160000c0011a104170e7170002c0011d0401d0002000f160000c0001c00d0600b0a0e30b0002c0581d01d1d0002800f160000c0011a104170e7170002c0011d0401d0002000f160000c0001c0004c00c0e0006c01616012060401d0002000b0a0581d01d1d00028103130f20b05a1d000200e81b05b1d01d1d000280002c00f160000c0011a102170e5170002c0011d0401d0002000f160000c0001c00d0600b0a0e20b0002c0581d01d1d0002800f160000c0011a102170e5170002c0011d0401d0002000f160000c0001c0004c00c0e0006c0007c041090420503b0501601000440031500050016160d7170281d000200151e00028101130d61705a1d000200151e000280002c00f160000c0181a0001c01506000480010600d060d5170d4170002c00f160000c0001c0011d0281d000200004c0110e1000700f160000c0011a0001c001060004c0201d000480006c00a02016020af0f0011a0001c0660f0011a0001c0000c001060004c0006c01705000240051d0003000d120010600d060cd070cc070002c00f160000c0110e0006c0001c0230500b010011d0281d000200004c0007c037090330902505032050311500054016160ff1700f160000c0a81700f160000c0001c0fe1700f160000c0a71700f160000c0001c000500fd1700f160000c0a61700f160000c0001c03309000540170e0110e00c0e0400900505000500001c0006c0311d02b15000200190a0611d01d1d000280fc17009160000400f160000c0011a009160000400f160000c0001c0fb1700f160000c0a41700f160000c
def iq10 : Nat := 0xf160000c01c1700f160000c0001c0002c00c0e0006c0007c040090005000405000440005c00e0e0140e00805000400006800b010011d0091d02b150002000f1100e0d00a190091902e15000100100e00a0600b0e0010500b0100020000400100e0161600d1e002060011a0001c0007c0002c0061e11e0b11d0b0000c0011a0001c11c1711b170000c0011a0001c0002c0190a11a17119170000c0011a0001c0002c0005c0170e0011a0001c0006c0007c0002800e1d00d1d0004001a0d00f0502d0500d01003150005000b0e00a020121e11817117170005c0011a0001c00d1e0002c0080e0011a0001c00d1e0002c0006c0000c11617115170005c11417113170005c0000c0011a0001c11217111170005c1101710f170005c0000c0011a0001c0002c0080e0011a0001c0006c0007c0002401b1d0051d00030006060011a0001c0061e10e0b10d0b0000c0011a0001c10c1710b170000c0011a0001c0002c0110a10a17109170000c0011a0001c0002c0005c0080e0011a0001c0006c0007c00028006010211d0201d000480450d0330902c0501605031150005403f1102b0d0021900c1900b190011500060002160100a00312012121040300c0e0006c1081f0000c0011a0001c1040300c0e0006c1071f0000c0011a0001c0007c0004c01e05000240121202d0302b030006c0210301f030006c0000c0011a0001c02d0302b030006c0210301f030006c0000c0011a0001c0007c02d1d0004000a021020300c0e0006c1061f0000c0011a0001c1020300c0e0006c1051f0000c0011a0001c0007c0002402703025030006c01d0301b030006c0000c0011a0001c02703025030006c01d0301b030006c0000c0011a0001c0007c02d1d000400004c0002c
def iq11 : Nat := 0xa1600a1a009160100100004002160100a0090602d1700f160000c0271700f160000c0001c02c1700f160000c0261700f160000c0001c0002c00c0e0006c0007c0004400505000500130a0000600044033090005400c0a00006009060211700f160000c01d1700f160000c0001c02017
def sq1 : List (Nat × Nat) := [(682139649,3612825462),(682131457,3612549238),(681607169,3613065334),(679510017,1461715060),(545292289,1593835636),(8421377,872415232),
(32769,343932928),(1,268468224)]
def sq2 : List (Nat × Nat) := [(2821234689,1473446774),(2821226497,1473454198),(2820702209,1473970294),(673218561,3620929654),(136347649,1989148678),(2129921,1586495494),
(32769,346030080),(1,268468224)]
def sq3 : List (Nat × Nat) := [(673196033,1465374582),(671098881,1394660726),(671096833,1392565622),(536879105,1526781302),(8193,805360994),(1,268492800)]
def sq4 : List (Nat × Nat) := [(2693863425,1601103870),(2693861377,1466888054),(2693857281,1466889078),(2692808705,1467932788),(2692743169,1464852596),(545259521,3607421044),
(536870913,1468063860),(1,805363712)]
def sq5 : List (Nat × Nat) := [(537923585,1474749814),(537919489,1470296182),(536870913,1471209588),(1,805363712)]
def rq : List Nat := [iq0, iq1]
def gq : List Seg := [([iq2, iq3], sq1),([iq4, iq5], sq2),([iq6, iq7], sq3),([iq8, iq9], sq4),([iq10, iq11], sq5)]
theorem treeq : SV 8 8 (2 ^ 0) (0) :=
  tree_seg _ _ _ _ _ _ csq hcsq oq rq gq _ _ (by decide +kernel)

def ch0 : List Nat := [
0xba980010076543450883088938000,0xba980010076543450883088138000,0xba980100076543450083088938000,0xba980100076543450083088138000,
0xba54300119876540000989998000,0xba54300119876540000981998000,0xba54300119876540000989918000,0xba54300119876540000981918000,
0xba98710016543540809008999000,0xba98710016543540809008199000,0xba98710016543540801008999000,0xba98710016543540801008199000,
0xba98710016543540809008991000,0xba98710016543540809008191000,0xba98710016543540801008991000,0xba98710016543540801008191000,
0xba9871001654354098800a899000,0xba9871001654354098800a819000,0xba94310018765540000a89998000,0xba94310018765540000a81998000,
0xba9871001654354018800a899000,0xba9871001654354018800a819000,0xba9870011654354018800a099000,0xba9870011654354018800a019000,
0xba94310018765540000a89918000,0xba94310018765540000a81918000,0xba94300118765540000a09918000,0xba94300118765540000a01918000,
0xba98710016543540998002889000,0xba98710016543540998002881000,0xba98710016543540918002889000,0xba98710016543540918002881000,
0xba98711116543540998002a89000,0xba98711116543540918002a89000,0xba98711116543540998001a89000,0xba98720216543540998001a81000,
0xba98710016543540998001889000,0xba98710016543540998001881000,0xba98711116543540918001a89000,0xba980011076543450918001a81000,
0xba980010176543450918001a09000,0xba980100176543450918001a01000,0xba98710016543540918001889000,0xba98710016543540918001881000,
0xba98710016543540918001809000,0xba98710016543540918001801000,0xba98710016543540988002899000,0xba98710016543540988002819000,
0xba98710016543540188002899000,0xba98710016543540188002819000,0xba98700116543540188002099000,0xba98700116543540188002019000,
0xa94300108765440000489998000,0xa94300108765440000481998000,0xba94310018765540000289998000,0xba94310018765540000281998000,
0xba94300108765540000189998000,0xba94300108765540000181998000,0xa94300108765440000489918000,0xa94300108765440000481918000,
0xa94300108765440000409918000,0xa94300108765440000401918000,0xba94310018765540000289918000,0xba94310018765540000281918000]
theorem kh0 : CK 9 9 (pk ch0) := CK_of4 _ _ ch0 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch1 : List Nat := [
0xba94300118765540000209918000,0xba94300118765540000201918000,0xba94300108765540000189918000,0xba94300108765540000181918000,
0xb94300108765440000109918000,0xb94300108765440000101918000,0xba9871001654354008a008999000,0xba9871001654354008a008199000,
0xba98710016543540082008999000,0xba98710016543540082008199000,0xba9871001654354008a008991000,0xba9871001654354008a008191000,
0xba5430011987654000099108a000,0xba5430011987654000019108a000,0xba98710016543540082008991000,0xba98710016543540082008191000,
0xba54300119876540000991082000,0xba54300119876540000191082000,0xba9871001654354090800a899000,0xba9871001654354090800a819000,
0xba98710016543540908002899000,0xba98710016543540908002819000,0xba9871001654354010800a899000,0xba9871001654354010800a819000,
0xba9870011654354010800a099000,0xba9870011654354010800a019000,0xba98710016543540108002899000,0xba98710016543540108002819000,
0xba98700116543540108002099000,0xba98700116543540108002019000,0xba9430110876554000089198c000,0xba9430110876554000081198c000,
0xba94301108765540000891984000,0xba94301108765540000811984000,0xba9431001876554000089190c000,0xba9431001876554000081190c000,
0xba94310018765540000891904000,0xba94310018765540000811904000,0xba9431001876554000089118c000,0xba9431001876554000081118c000,
0xa9430011876544000009118c000,0xa9430011876544000001118c000,0xba94310018765540000891184000,0xba94310018765540000811184000,
0xa94300118765440000091184000,0xa94300118765440000011184000,0xba9431001876554000089110c000,0xba9431001876554000081110c000,
0xa9430011876544000009110c000,0xa9430011876544000001110c000,0xba94310018765540000891104000,0xba94310018765540000811104000,
0xa94300118765440000091104000,0xa94300118765440000011104000,0xba9870110654354088a008919000,0xba9870110654354088a008119000,
0xba98710016543540889008919000,0xba98710016543540889008119000,0xba98701106543540888008919000,0xba98701106543540888008119000,
0xba9870110654354080a008919000,0xba9870110654354080a008119000,0xba98710016543540809008919000,0xba98710016543540809008119000]
theorem kh1 : CK 9 9 (pk ch1) := CK_of4 _ _ ch1 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch2 : List Nat := [
0xba98701106543540808008919000,0xba98701106543540808008119000,0xba9871001654354008a008919000,0xba9871001654354008a008119000,
0xba9871001654354000a008919000,0xba9871001654354000a008119000,0xba94301108765540000898919000,0xba94310018765540000898119000,
0xba94301108765540000818919000,0xba94310018765540000818119000,0xa94300118765440000098119000,0xa94300118765440000018119000,
0xba98701106543540882008919000,0xba98701106543540882008119000,0xb98701106543440802008919000,0xb98701106543440802008119000,
0xba98710016543540082008919000,0xba98710016543540082008119000,0xb98710016543440002008919000,0xb98710016543440002008119000,
0xba98710016543540881008919000,0xba98710016543540881008119000,0xba98710016543540801008919000,0xba98710016543540801008119000,
0xba98710016543540081008919000,0xba98710016543540081008119000,0xa98710016543440001008919000,0xa98710016543440001008119000,
0xba9871001654354088a008911000,0xba9871001654354088a008111000,0xba9871001654354080a008911000,0xba9871001654354080a008111000,
0xba98710016543540809008911000,0xba98710016543540809008111000,0xba98710016543540808008911000,0xba98710016543540808008111000,
0xba98710016543540882008911000,0xba98710016543540882008111000,0xba54300119876540000911882000,0xba54300119876540000111882000,
0xb98710016543440802008911000,0xb98710016543440802008111000,0xba5300119876440000911802000,0xba5300119876440000111802000,0xba98710016543540881008911000,
0xba98710016543540881008111000,0xba54300119876540000911881000,0xba54300119876540000111881000,0xba98710016543540801008911000,
0xba98710016543540801008111000,0xba54300119876540000911801000,0xba54300119876540000111801000,0xba9871001654354008a008911000,
0xba9871001654354008a008111000,0xba9871001654354000a008911000,0xba9871001654354000a008111000,0xba94301108765540000898911000,
0xba94310018765540000898111000,0xba94301108765540000818911000,0xba94310018765540000818111000,0xa94300118765440000098111000,
0xa94300118765440000018111000,0xba98710016543540082008911000,0xba98710016543540082008111000]
theorem kh2 : CK 9 9 (pk ch2) := CK_of4 _ _ ch2 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch3 : List Nat := [
0xba54300119876540000911082000,0xba54300119876540000111082000,0xb98710016543440002008911000,0xb98710016543440002008111000,
0xba5300119876440000911002000,0xba5300119876440000111002000,0xba98710016543540081008911000,0xba98710016543540081008111000,
0xba54300119876540000911081000,0xba54300119876540000111081000,0xa98710016543440001008911000,0xa98710016543440001008111000,
0xba4300119876440000911001000,0xba4300119876440000111001000,0xba9871001654354098800a891000,0xba9871001654354098800a811000,
0xba98710016543540988002891000,0xba98710016543540988002811000,0xba94310018765540000a89198000,0xba94310018765540000a81198000,
0xba94310018765540000289198000,0xba94310018765540000281198000,0xba9871001654354090800a891000,0xba9871001654354090800a811000,
0xba98710016543540908002891000,0xba98710016543540908002811000,0xa983100176544400000a8919000,0xa983100176544400000a8119000,
0xa98310017654440000028919000,0xa98310017654440000028119000,0xba9870110654354088a008999000,0xba9870110654354088a008199000,
0xba9870110654354080a008999000,0xba9870110654354080a008199000,0xba98701106543540808008999000,0xba98701106543540808008199000,
0xba98701106543540882008999000,0xba98701106543540882008199000,0xb98701106543440802008999000,0xb98701106543440802008199000,
0xba98710016543540881008999000,0xba98710016543540881008199000,0xba98710016543540009008919000,0xba98710016543540008008919000,
0xba98710016543540009008119000,0xba98710016543540008008119000,0xba98710016543540081008999000,0xba98710016543540081008199000,
0xba9871001654354018800a891000,0xba9871001654354018800a811000,0xba9871001654354018800a091000,0xba9871001654354018800a011000,
0xba98710016543540188002891000,0xba98710016543540188002811000,0xba98710016543540188002091000,0xba98710016543540188002011000,
0xba94310018765540000a89118000,0xba94310018765540000a81118000,0xba94310018765540000a09118000,0xba94310018765540000a01118000,
0xba94310018765540000289118000,0xba94310018765540000281118000,0xba94310018765540000209118000,0xba94310018765540000201118000]
theorem kh3 : CK 9 9 (pk ch3) := CK_of4 _ _ ch3 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch4 : List Nat := [
0xba9871001654354010800a891000,0xba9871001654354010800a811000,0xba9871001654354010800a091000,0xba9871001654354010800a011000,
0xba98710016543540108002891000,0xba98710016543540108002811000,0xba98710016543540108002091000,0xba98710016543540108002011000,
0xa983100176544400000a8911000,0xa98310017654440000028911000,0xa983100176544400000a8111000,0xa98310017654440000028111000,0xa983100176544400000a0911000,
0xa98310017654440000020911000,0xa983100176544400000a0111000,0xa98310017654440000020111000,0xba94300108765540000989918000,
0xba94300108765540000989118000,0xba94300108765540000981918000,0xba94300108765540000981118000,0xba94300108765540000189118000,
0xba94300108765540000181118000,0xa98300107654440000098911000,0xa98300107654440000098111000,0xa98300107654440000018911000,0xa98300107654440000018111000,
0xba98710016543540882008991000,0xba54300119876540000991882000,0xba98710016543540882008191000,0xba54300119876540000191882000,
0xb98710016543440802008991000,0xba5300119876440000991802000,0xb98710016543440802008191000,0xba5300119876440000191802000,
0xba980110176543450a8a089a09000,0xba980110176543450a88089a09000,0xba980110176543450a8a081a09000,0xba980110176543450a88081a09000,
0xba980010176543450a48009a09000,0xba980010176543450a0a009a09000,0xba980010176543450a09009a09000,0xba980010176543450a08009a09000,
0xba980010176543450a48001a09000,0xba980010176543450a0a001a09000,0xba980010176543450a09001a09000,0xba980010176543450a08001a09000,
0xba98011017654345028a089a09000,0xba980110176543450288089a09000,0xba98011017654345028a081a09000,0xba980110176543450288081a09000,
0xba980010176543450248009a09000,0xba98010007654345020a009a09000,0xba980100076543450209009a09000,0xba980100076543450208009a09000,
0xba980010176543450248001a09000,0xba98010007654345020a001a09000,0xba980100076543450209001a09000,0xba980100076543450208001a09000,
0xba980201176543450a8a089a01000,0xba980201176543450a88089a01000,0xba980201176543450a8a081a01000,0xba980201176543450a88081a01000,
0xba980101076543450a48009a01000,0xba980101076543450a0a009a01000]
theorem kh4 : CK 9 9 (pk ch4) := CK_of4 _ _ ch4 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch5 : List Nat := [
0xba980201076543450a09009a01000,0xba980101076543450a08009a01000,0xba980101076543450a48001a01000,0xba980101076543450a0a001a01000,
0xba980201176543450a09001a01000,0xba980101076543450a08001a01000,0xba98020117654345028a089a01000,0xba980201176543450288089a01000,
0xba98020117654345028a081a01000,0xba980201176543450288081a01000,0xba980101076543450248009a01000,0xba98010007654345020a009a01000,
0xba980100076543450209009a01000,0xba980100076543450208009a01000,0xba980101076543450248001a01000,0xba98010007654345020a001a01000,
0xba980100076543450209001a01000,0xba980100076543450208001a01000,0xba980110176543450a8a089209000,0xba980110176543450a88089209000,
0xba980110176543450a8a081209000,0xba980110176543450a88081209000,0xba980010176543450a48009209000,0xba980010176543450a0a009209000,
0xba980010176543450a09009209000,0xba980010176543450a08009209000,0xba980010176543450a48001209000,0xba980010176543450a0a001209000,
0xba980010176543450a09001209000,0xba980010176543450a08001209000,0xba98011017654345028a089209000,0xba980110176543450288089209000,
0xba98011017654345028a081209000,0xba980110176543450288081209000,0xba980010176543450248009209000,0xba98001017654345020a009209000,
0xba980010176543450209009209000,0xba980010176543450208009209000,0xba980010176543450248001209000,0xba98001017654345020a001209000,
0xba980010176543450209001209000,0xba980010176543450208001209000,0xba943011087655400008a8892000,0xba543011098765400001a8898000,
0xba980100076543450201088189000,0xba943011087655400008a8812000,0xba980100076543450201088181000,0xba980101276543450a48009201000,
0xba980101076543450a0a009201000,0xba980101176543450a09009201000,0xba980101076543450a08009201000,0xba98001017654345048801201a000,
0xba980101076543450a0a001201000,0xba980201076543450201009a01000,0xba980010176543450201001a09000,0xba980101076543450a08001201000,
0xba54301109876540000128898000,0xba980102176543450248009201000,0xba98010107654345020a009201000,0xba980101076543450208009201000,
0xba980100176543450488012012000,0xba94310018765540000201248000,0xba98010107654345020a001201000,0xba980010176543450201001209000]
theorem kh5 : CK 9 9 (pk ch5) := CK_of4 _ _ ch5 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch6 : List Nat := [
0xba980101076543450208001201000,0xba98710016543540a0800a889000,0xba98710016543540a0800a881000,0xba98710016543540a0800a809000,
0xba98710016543540a0800a801000,0xba9871001654354020800a889000,0xba9871001654354020800a881000,0xba9871001654354020800a809000,
0xba9871001654354020800a801000,0xba9871001654354088a008991000,0xba9871001654354088a008191000,0xba9871001654354080a008991000,
0xba9871001654354080a008191000,0xba98710016543540a88009809000,0xba98710016543540a88009801000,0xba98710016543540a08009809000,
0xba98710016543540a08009801000,0xba98710016543540288009809000,0xba98710016543540288009801000,0xba98710016543540208009809000,
0xba98710016543540208009801000,0xba98710016543540a89008c09000,0xba98710016543540a81008c09000,0xba98710016543540a89008c01000,
0xba98710016543540a81008c01000,0xba98710016543540a89008409000,0xba98710016543540a81008409000,0xba98710016543540a89008401000,
0xba98710016543540a81008401000,0xba98710016543540a09008c09000,0xba98710016543540a01008c09000,0xba98710016543540a09008c01000,
0xba98710016543540a01008c01000,0xba98710016543540a09008409000,0xba98710016543540a01008409000,0xba98710016543540a09008401000,
0xba98710016543540a01008401000,0xba98710016543540289008c09000,0xba98710016543540281008c09000,0xba98710016543540289008c01000,
0xba98710016543540281008c01000,0xba98710016543540289008409000,0xba98710016543540281008409000,0xba98710016543540289008401000,
0xba98710016543540281008401000,0xba98710016543540209008c09000,0xba98710016543540201008c09000,0xba98710016543540209008c01000,
0xba98710016543540201008c01000,0xba98710016543540209008409000,0xba98710016543540201008409000,0xba98710016543540209008401000,
0xba98710016543540201008401000,0xba943011087655400009a889a000,0xba943011087655400009a881a000,0xba943011087655400001a889a000,
0xba943011087655400001a881a000,0xba9871001654354028a00a889000,0xba9871001654354028a00a881000,0xba9871001654354028200a889000,
0xba9871001654354028200a881000,0xba943011087655400009a8892000,0xba943011087655400009a8812000,0xba943011087655400001a8892000]
theorem kh6 : CK 9 9 (pk ch6) := CK_of4 _ _ ch6 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch7 : List Nat := [
0xba943011087655400001a8812000,0xba98701106543540a08008989000,0xba98710016543540a08008981000,0xba98701106543540a08008189000,
0xba98710016543540a08008181000,0xba9801001765434509a8083898000,0xba9801001765434501a8083898000,0xba9801001765434509a8083818000,
0xba9801001765434501a8083818000,0xba9800100765434509a0089898000,0xba9800100765434501a0089898000,0xba9800100765434509a0089818000,
0xba9800100765434501a0089818000,0xba986011075435409a0081898000,0xba986011075435401a0081898000,0xba986011075435409a0081818000,
0xba986011075435401a0081818000,0xba9870110654354028a008989000,0xba9871001654354028a008981000,0xba9870110654354028a008189000,
0xba9871001654354028a008181000,0xba98701106543540282008989000,0xba98710016543540282008981000,0xba98701106543540282008189000,
0xba98710016543540282008181000,0xba94301108765540000989892000,0xba94301108765540000989812000,0xba94301108765540000981892000,
0xba94301108765540000981812000,0xba94301108765540000189892000,0xba94301108765540000189812000,0xba94301108765540000181892000,
0xba94301108765540000181812000,0xba980010076543450a88038883000,0xba980000176543450a88038083000,0xba980010076543450288038883000,
0xba980000176543450288038083000,0xba9800101765434508aa089a48000,0xba9800101765434508aa081a48000,0xba9801010765434502480aaa89000,
0xba9801010765434502480aaa81000,0xba9801010765434502480aa289000,0xba9801010765434502480aa281000,0xba543010198765400008aaa89000,
0xba543010198765400008aaa81000,0xba543010198765400008aa289000,0xba543010198765400008aa281000,0xba9871101654354082a009a48000,
0xba9871101654354082a001a48000,0xba98010107654345024802aa89000,0xba98010107654345024802aa81000,0xba98010107654345024802aa09000,
0xba98010107654345024802aa01000,0xba98010107654345024802a289000,0xba98010107654345024802a281000,0xba98011017654345024802a209000,
0xa943010187654400004882a2000,0xba5430101987654000082aa89000,0xba5430101987654000082aa81000,0xba5430101987654000082aa09000,
0xba5430101987654000082aa01000,0xba5430101987654000082a289000,0xba5430101987654000082a281000,0xba5430101987654000082a209000]
theorem kh7 : CK 9 9 (pk ch7) := CK_of4 _ _ ch7 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch8 : List Nat := [
0xba5430101987654000082a201000,0xba9800101765434508a808a09a000,0xba9800101765434508a808a01a000,0xba9800010765434508a808209a000,
0xba9800010765434508a808201a000,0xba98001017654345082808a09a000,0xba98001017654345082808a01a000,0xba98000107654345082808209a000,
0xba98000107654345082808201a000,0xba98720116543540a88008a09000,0xba98720116543540a88008a01000,0xba981001276543450a88028209000,
0xba94301008765540000889282000,0xba94301008765540000881282000,0xba980110176543450a82089a09000,0xba980201176543450a82089a01000,
0xba980110176543450a82089209000,0xba94301108765540000828892000,0xb980010176543350a02009a09000,0xb980101076543350a02009a01000,
0xb980010176543350a02009209000,0xb980101076543350a02009201000,0xba9800101765434508a808a092000,0xba9800101765434508a808a012000,
0xba9800010765434508a8082092000,0xba9800010765434508a8082012000,0xba98001017654345082808a092000,0xba98001017654345082808a012000,
0xba980001076543450828082092000,0xba980001076543450828082012000,0xba98720116543540288008a09000,0xba98720116543540288008a01000,
0xba981002176543450288028209000,0xba9870101654354088900928a000,0xba9870101654354088900128a000,0xba98701016543540889009282000,
0xba98701016543540889001282000,0xb98711016543440202009a09000,0xb98720116543440202009a01000,0xb98711106543440202009209000,
0xba980010176543450028092012000,0xba543011098765400009a8898000,0xba543011098765400009a8818000,0xba543011098765400001a8818000,
0xba980010176543450909009a08000,0xba980010176543450901009a08000,0xba980010176543450109009a08000,0xba980010176543450101009a08000,
0xba980010176543450909001a08000,0xba980010176543450901001a08000,0xba980010176543450109001a08000,0xba980010176543450101001a08000,
0xba9871001654354089a008989000,0xba9871001654354089a008981000,0xba9871001654354089a008189000,0xba9871001654354089a008181000,
0xba98710016543540892008989000,0xba98710016543540892008981000,0xba98710016543540892008189000,0xba98710016543540892008181000,
0xba9871001654354081a008989000,0xba9871001654354081a008981000,0xba9871001654354081a008189000,0xba9871001654354081a008181000]
theorem kh8 : CK 9 9 (pk ch8) := CK_of4 _ _ ch8 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch9 : List Nat := [
0xba98710016543540812008989000,0xba98710016543540812008981000,0xba98710016543540812008189000,0xba98710016543540812008181000,
0xba980100176543450928083898000,0xba980100176543450928083818000,0xba987010165435408a800981a000,0xba987010165435408a800181a000,
0xba9870101654354082800981a000,0xba9870101654354082800181a000,0xba987010165435408a8009812000,0xba987010165435408a8001812000,
0xba98701016543540828009812000,0xba98701016543540828001812000,0xba987010165435408a800901a000,0xba9870101654354082800901a000,
0xba987010165435408a8009012000,0xba98701016543540828009012000,0xba9871102654354009800889a000,0xba9802011765434501810889a0000,
0xba98711026543540098008892000,0xba94301108765540000128892000,0xba98710016543540898009809000,0xba98710016543540898009801000,
0xba98710016543540818009809000,0xba98710016543540818009801000,0xba9800101765434508980a8a83000,0xba9800101765434508980a8283000,
0xba9800101765434508180a8a83000,0xba9800101765434508180a8283000,0xba54300109876540000989898000,0xba54300109876540000189898000,
0xba54300109876540000989818000,0xba54300109876540000189818000,0xba54300109876540000981898000,0xba54300109876540000181898000,
0xba54300109876540000981818000,0xba54300109876540000181818000,0xba98700016543540098009009000,0xba98700016543540018009009000,
0xba54300109876540000909898000,0xba987011065435401a8009098000,0xba54300109876540000909818000,0xba54300109876540000901898000,
0xba987011065435401a8009018000,0xba54300109876540000901818000,0xba9801001765434501a8083098000,0xba9801001765434501a8083018000,
0xba5430010987654000098128a000,0xba54300109876540000981282000,0xba5430010987654000018128a000,0xba54300109876540000181282000,
0xba54300119876540000989198000,0xba54300119876540000989118000,0xa94300118765440000098199000,0xa94300118765440000098191000,
0xba54300119876540000981198000,0xba54300119876540000981118000,0xba54300119876540000189998000,0xba54300119876540000189918000,
0xba54300119876540000189198000,0xba54300119876540000189118000,0xba54300119876540000181998000,0xa94300118765440000018199000]
theorem kh9 : CK 9 9 (pk ch9) := CK_of4 _ _ ch9 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch10 : List Nat := [
0xba54300119876540000181918000,0xa94300118765440000018191000,0xba54300119876540000181198000,0xba54300119876540000181118000,
0xba9430110876554000089998c000,0xba9431001876554000089918c000,0xba9430110876554000081998c000,0xba9431001876554000081918c000,
0xba94301108765540000899984000,0xba94310018765540000899184000,0xba94301108765540000819984000,0xba94310018765540000819184000,
0xba9431001876554000089990c000,0xba9431001876554000089910c000,0xba9431001876554000081990c000,0xba9431001876554000081910c000,
0xba9800101765434508a804809a000,0xba9800101765434508a804801a000,0xba9800101765434508a8048092000,0xba9800101765434508a8048012000,
0xba54310019876540004809a88000,0xba54310019876540004801a88000,0xba54310019876540004809288000,0xba54310019876540004801288000,
0xba980011076543450098089248000,0xba980011076543450018089248000,0xba980011076543450098081248000,0xba980011076543450090081248000,
0xba980011076543450018081248000,0xba980010076543450010081248000,0xba980031076543450090081240000,0xb54300119876440000109812000,
0xb54300119876440000101812000,0xba98001017654345082804809a000,0xba98001017654345082804801a000,0xba54310019876540004809282000,
0xba54310019876540004801282000,0xba54310019876540004809812000,0xba54310019876540004801812000,0xba54310019876540004809012000,
0xba54300119876540004009012000,0xba981003076543450128048010000,0xb5430010987644000010128a000,0xb54300109876440000101282000,
0xba98710016543540a09002889000,0xba98710016543540a09002881000,0xba98710016543540a09002809000,0xba98710016543540a09002801000,
0xba98710016543540a08002889000,0xba98710016543540a08002881000,0xba98710016543540a08002809000,0xba98710016543540a08002801000,
0xba98710016543540209002889000,0xba98710016543540209002881000,0xba98710016543540209002809000,0xba98710016543540209002801000,
0xba98710016543540208002889000,0xba98710016543540208002881000,0xba98710016543540208002809000,0xba98710016543540208002801000,
0xba98710016543540a01002889000,0xba98710016543540a01002881000,0xba98710016543540a01002809000,0xba98710016543540a01002801000]
theorem kh10 : CK 9 9 (pk ch10) := CK_of4 _ _ ch10 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch11 : List Nat := [
0xba98710016543540201002889000,0xba98710016543540201002881000,0xba98710016543540201002809000,0xba98710016543540201002801000,
0xba9430110876554000012889a000,0xba9430110876554000012881a000,0xba94301108765540000128812000,0xba98710016543540889008832000,
0xba98710016543540881008832000,0xba5430110987654000092889a000,0xba5430110987654000092881a000,0xba54301109876540000928892000,
0xba54301109876540000928812000,0xba54301109876540000328892000,0xba54301109876540000328812000,0xba5430110987654000012889a000,
0xba54301109876540000128892000,0xba5430110987654000012881a000,0xba54301109876540000128812000,0xba54301109876540000928898000,
0xba54301109876540000928818000,0xba54301109876540000128818000,0xba980010176543450909009208000,0xba980010176543450901009208000,
0xba980010176543450109009208000,0xba980010176543450101009208000,0xba980010176543450909001208000,0xba980010176543450901001208000,
0xba980010176543450109001208000,0xba980010176543450101001208000,0xba9871111654354089a008a2a000,0xba98711116543540892008a2a000,
0xba9871111654354081a008a2a000,0xba98711116543540812008a2a000,0xba9800110765434509a008a228000,0xba98001107654345092008a228000,
0xba9800110765434501a008a228000,0xba98001107654345012008a228000,0xba9871111654354089a00822a000,0xba9871111654354089200822a000,
0xba9871111654354081a00822a000,0xba9871111654354081200822a000,0xba9810010765434509a00822a0000,0xba9810010765434509200822a0000,
0xba9810100765434501a00822a0000,0xba9810100765434501200822a0000,0xba9800110765434509a0082228000,0xba980011076543450920082228000,
0xba9800110765434501a0082228000,0xba980011076543450120082228000,0xba9810010765434509a0082220000,0xba981001076543450920082220000,
0xba9821010765434501a0082220000,0xa94301018765440000488222000,0xb98400117653440002008222000,0xba54301019876540000a2a892000,
0xba54301019876540000a2a812000,0xba54301019876540000a22892000,0xba54301019876540000a22812000,0xba5430101987654000022a892000,
0xba5430101987654000022a812000,0xba5430111987654000022a092000,0xba43011009876545000022a012000,0xba54301019876540000222892000]
theorem kh11 : CK 9 9 (pk ch11) := CK_of4 _ _ ch11 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch12 : List Nat := [
0xba54301019876540000222812000,0xba431001098765450000222092000,0xb7530011a986440000222002000,0xba980110176543450a82081a09000,
0xba980201176543450a82081a01000,0xba4300101987654500001a09a4000,0xb980010176543350a02001a09000,0xba980010176543450a01001a09000,
0xba4301010987654500001a01a4000,0xb980101076543350a02001a01000,0xba980201176543450a01001a01000,0xba980110176543450282081a09000,
0xba980201176543450282081a01000,0xba943110187655400001a0924000,0xb980100076543350202001a09000,0xba4301010987654500001a0124000,
0xb980100076543350202001a01000,0xba980201176543450201001a01000,0xba9801010765434509a00c0120000,0xba9803010765434501a00c0120000,
0xba430010198765450000120924000,0xba54300119876540000c01201000,0xa54300119876440000401201000,0xba980110176543450a82081209000,
0xb980010176543350a02001209000,0xba980010176543450a01001209000,0xb980101076543350a02001201000,0xba980110176543450282081209000,
0xb980010176543350202001209000,0xb980101076543350202001201000,0xba981101176543450012012012000,0xba9870101654354040800a09a000,
0xba943010187655400001a8a8a000,0xba54300109876540000981a8a000,0xba643001198755400001a8a82000,0xba54300109876540000981a88000,
0xba543011098765400001a8892000,0xba9871001654354040800a092000,0xba543011098765400001a8812000,0xba943010187655400001a828a000,
0xba54300109876540000981a82000,0xba643001198755400001a8282000,0xba54300119876540000c01a81000,0xba54300119876540000c01a01000,
0xba9870101654354040800a01a000,0xba9871001654354040800a012000,0xba54300109876540000c0128a000,0xba54300119876540000c01289000,
0xba54300109876540000c01288000,0xba54300109876540000c01282000,0xba54300119876540000c01281000,0xba9800101765434508a800a012000,
0xba94310018765540000a0128a000,0xba5430010987654000090128a000,0xba5430010987654000080128a000,0xba98001017654345082800a012000,
0xba94310018765540000a01282000,0xba54300109876540000901282000,0xba54300109876540000801282000,0xba54300109876540000981288000,
0xba54300109876540000901288000,0xba54300109876540000801288000,0xba54300109876540000c01248000,0xba98001017654345048800a012000]
theorem kh12 : CK 9 9 (pk ch12) := CK_of4 _ _ ch12 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch13 : List Nat := [
0xba94310018765540000a01248000,0xba54300109876540000981248000,0xba54300109876540000901248000,0xba54300109876540000801248000,
0xa943001087654400000c0124000,0xa983100176544400000a0124000,0xa94300108765440000098124000,0xa94300108765440000090124000,0xa94300108765440000080124000,
0xba54300109876540000c0120a000,0xba54300119876540000c01209000,0xba54300109876540000c01208000,0xba5300109876440000c01202000,
0xba9800101765434500a800a012000,0xba94310018765540000a0120a000,0xba98010017654345009800a012000,0xba430011098765450000a01209000,
0xba98001017654345002800a012000,0xba9310018765440000a01202000,0xba5430010987654000098120a000,0xba54300119876540000981209000,
0xba54300109876540000981208000,0xba5300109876440000981202000,0xba54300119876540000981201000,0xba5430010987654000090120a000,
0xba54300119876540000901209000,0xba54300109876540000901208000,0xba5300109876440000901202000,0xba54300119876540000901201000,
0xba5430010987654000080120a000,0xba54300119876540000801209000,0xba54300109876540000801208000,0xba5300109876440000801202000,
0xba54300119876540000801201000,0xa54300109876440000401248000,0x94300108765340000040124000,0xa54300109876440000401a8a000,0xa54300119876440000401a89000,
0xa54300109876440000401a88000,0xa54300109876440000401a0a000,0xa54300119876440000401a09000,0xa54300109876440000401a08000,0xa5430010987644000040128a000,
0xa54300119876440000401289000,0xa54300109876440000401288000,0xa5430010987644000040120a000,0xa54300119876440000401209000,0xa54300109876440000401208000,
0xa54300109876440000401282000,0xa5300109876340000401202000,0xa54300119876440000401a81000,0xa54300119876440000401a01000,0xa54300119876440000401281000,
0xba54300109876540000181248000,0xb54300109876440000101248000,0xa94300108765440000018124000,0xa4300108765340000010124000,0xba54300109876540000181a8a000,
0xba54300119876540000181a89000,0xba54300109876540000181a88000,0xba54300109876540000181a82000,0xba54300119876540000181a81000,
0xb54300109876440000101a8a000,0xb54300119876440000101a89000]
theorem kh13 : CK 9 9 (pk ch13) := CK_of4 _ _ ch13 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch14 : List Nat := [
0xb54300109876440000101a88000,0xb54300109876440000101a82000,0xb54300119876440000101a81000,0xba54300109876540000181a0a000,
0xba54300119876540000181a09000,0xba54300109876540000181a08000,0xba5300109876440000181a02000,0xba54300119876540000181a01000,
0xb54300109876440000101a0a000,0xb54300119876440000101a09000,0xb54300109876440000101a08000,0xb5300109876340000101a02000,0xb54300119876440000101a01000,
0xba54300119876540000181289000,0xba54300109876540000181288000,0xba54300119876540000181281000,0xb54300119876440000101289000,
0xb54300109876440000101288000,0xb54300119876440000101281000,0xba5430010987654000018120a000,0xba54300119876540000181209000,
0xba54300109876540000181208000,0xba5300109876440000181202000,0xba54300119876540000181201000,0xb5430010987644000010120a000,
0xb54300119876440000101209000,0xb54300109876440000101208000,0xb5300109876340000101202000,0xb54300119876440000101201000,0xba9871102654354009800881a000,
0xba9802011765434501810881a0000,0xba98711026543540098008812000,0xba5430011987654000098989a000,0xba5430011987654000098189a000,
0xba54300119876540000989892000,0xba54300119876540000981892000,0xba5430011987654000098981a000,0xba5430011987654000098181a000,
0xba54300119876540000c09812000,0xba54300119876540000c01812000,0xba54301019876540000a09812000,0xba98010017654345012800a018000,
0xba430011098765450000a01812000,0xba54300119876540000989812000,0xba54300119876540000981812000,0xba54300119876540000909812000,
0xba54300119876540000901812000,0xba54300119876540000809812000,0xba54300119876540000801812000,0xba9430100876554000090128a000,
0xb9430100876544000010128a000,0xba94301008765540000901282000,0xb94301008765440000101282000,0xa54300119876440000409812000,0xa54300119876440000401812000,
0xba5430011987654000018989a000,0xba5430011987654000018189a000,0xba54301019876540000389892000,0xba980010076543450928003818000,
0xba54300119876540000189892000,0xba54300119876540000181892000,0xba5430011987654000018981a000,0xba5430011987654000018181a000,
0xba54301019876540000389812000]
theorem kh14 : CK 9 9 (pk ch14) := CK_of4 _ _ ch14 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ch15 : List Nat := [
0xba980010076543450128003818000,0xba54301019876540000309812000,0xba980100176543450128003018000,0xba54300119876540000189812000,
0xba54300119876540000181812000,0xba94300108765540000989998000,0xba94300108765540000981998000,0xba9430110876554000098989a000,
0xba9430110876554000018989a000,0xba9430110876554000098981a000,0xba9430110876554000018981a000,0xba9430110876554000098189a000,
0xba9430110876554000018189a000,0xba9430110876554000098181a000,0xba9430110876554000018181a000,0xba98710106543540898001a09000,
0xba98710106543540898001a01000,0xba98710016543540898001809000,0xba98710016543540898001801000,0xba98710106543540818001a09000,
0xba98710106543540818001a01000,0xba98710016543540818001809000,0xba98710016543540818001801000,0xba980101076543450898081209000,
0xba980101076543450898081201000,0xba980101076543450818081209000,0xba980101076543450818081201000,0xba980001076543450980089891000,
0xba980001076543450980081891000,0xba980001076543450980089811000,0xba980001076543450980081811000,0xba9430110876554000090981a000,
0xb9430110876544000010981a000,0xba94301108765540000909812000,0xb94301108765440000109812000,0xba9430110876554000090181a000,
0xb9430110876544000010181a000,0xba94301108765540000901812000,0xb94301108765440000101812000,0xba980101076543450098081209000,
0xba980101076543450018081209000,0xba9700016543440098001009000,0xba9700016543440018001009000,0xa9430011876544000009918c000,
0xa9430011876544000001918c000,0xa94300118765440000099184000,0xa94300118765440000019184000,0xa9430011876544000009910c000,0xa9430011876544000001910c000,
0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000,
0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000,
0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000,
0xba980010076543450883088938000,0xba980010076543450883088938000,0xba980010076543450883088938000]
theorem kh15 : CK 9 9 (pk ch15) := CK_of4 _ _ ch15 rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
def dh : List (Nat × List Nat) := [(0, []),
(4, [3, 4, 6, 5, 9, 10]),
(3, [4, 10, 3, 5, 11]),
(4, [3, 4, 6, 5, 9, 10]),
(0, []),
(4, [4, 5, 3, 6, 10, 11]),
(5, [3, 4, 6, 5, 11, 9, 10]),
(4, [3, 6, 5, 11, 9, 10]),
(4, [3, 4, 5, 11, 9, 10]),
(4, [4, 5, 3, 6, 10, 11]),
(5, [3, 4, 11, 5, 6, 9, 10]),
(5, [4, 3, 6, 5, 7, 10, 11]),
(0, []),
(0, []),
(4, [6, 4, 3, 5, 7, 9]),
(4, [5, 4, 3, 11, 6, 8]),
(4, [6, 3, 5, 8, 4, 7]),
(4, [3, 6, 4, 10, 5, 11]),
(4, [3, 6, 5, 11, 4, 10]),
(4, [4, 3, 5, 7, 10, 11]),
(4, [3, 5, 4, 6, 9, 10]),
(4, [4, 3, 6, 7, 10, 11]),
(5, [4, 3, 5, 6, 7, 10, 11]),
(4, [3, 4, 5, 6, 9, 10]),
(4, [6, 4, 3, 5, 7, 9]),
(4, [3, 4, 5, 6, 9, 10]),
(4, [5, 3, 4, 11, 6, 8]),
(4, [6, 3, 4, 5, 7, 9]),
(4, [6, 3, 5, 4, 7, 9]),
(3, [3, 4, 6, 5, 11]),
(3, [3, 6, 4, 5, 11]),
(4, [3, 5, 4, 6, 9, 10]),
(5, [6, 3, 4, 5, 8, 7, 9]),
(4, [6, 3, 5, 8, 7, 9]),
(4, [5, 3, 4, 7, 6, 8]),
(3, [3, 10, 4, 5, 11]),
(4, [3, 10, 9, 11, 4, 6]),
(4, [3, 10, 9, 11, 5, 6]),
(4, [3, 10, 9, 11, 4, 5]),
(4, [6, 7, 9, 8, 3, 4]),
(4, [6, 7, 9, 8, 3, 5]),
(4, [5, 6, 8, 7, 3, 4]),
(4, [6, 3, 4, 7, 5, 8]),
(0, []),
(5, [6, 3, 4, 5, 7, 8, 9]),
(0, []),
(0, []),
(4, [6, 4, 3, 5, 8, 9]),
(5, [6, 3, 5, 4, 7, 8, 9]),
(4, [6, 3, 5, 7, 8, 9]),
(0, []),
(4, [6, 4, 3, 5, 8, 9]),
(3, [6, 4, 3, 5, 8]),
(3, [4, 6, 3, 5, 7]),
(4, [5, 6, 3, 11, 7, 8]),
(4, [5, 4, 3, 11, 7, 8]),
(3, [4, 6, 3, 5, 11]),
(5, [5, 3, 6, 4, 11, 7, 8]),
(3, [5, 6, 3, 4, 7]),
(4, [3, 4, 6, 5, 9, 11]),
(4, [3, 5, 4, 6, 9, 11]),
(4, [6, 3, 4, 7, 8, 9]),
(5, [3, 4, 10, 5, 6, 9, 11]),
(3, [4, 7, 5, 3, 10]),
(3, [6, 5, 3, 4, 7]),
(4, [3, 6, 4, 10, 9, 11]),
(4, [3, 5, 4, 10, 9, 11]),
(4, [3, 5, 11, 9, 4, 6]),
(3, [6, 4, 3, 5, 8]),
(4, [5, 7, 4, 11, 3, 6]),
(4, [3, 5, 4, 6, 9, 11]),
(4, [3, 4, 5, 6, 9, 11]),
(4, [3, 5, 4, 11, 9, 10]),
(4, [5, 4, 3, 6, 7, 8]),
(3, [6, 4, 3, 5, 7]),
(3, [5, 4, 3, 6, 8]),
(4, [3, 4, 6, 5, 10, 11]),
(4, [5, 3, 6, 8, 4, 7]),
(4, [6, 4, 3, 5, 7, 8]),
(4, [3, 4, 5, 6, 9, 11]),
(4, [5, 3, 6, 7, 4, 11]),
(4, [5, 3, 4, 11, 6, 7]),
(3, [4, 6, 5, 3, 10]),
(4, [4, 3, 6, 7, 5, 11]),
(4, [4, 3, 5, 11, 6, 7]),
(3, [3, 6, 5, 4, 10]),
(4, [3, 4, 6, 5, 9, 11]),
(4, [6, 3, 5, 4, 7, 8]),
(4, [5, 3, 6, 8, 4, 11]),
(4, [5, 3, 4, 6, 7, 8]),
(4, [5, 4, 3, 6, 7, 8]),
(3, [4, 5, 3, 10, 11]),
(3, [5, 7, 4, 3, 11]),
(3, [5, 8, 6, 3, 11]),
(4, [3, 5, 4, 6, 10, 11]),
(4, [5, 3, 6, 4, 7, 8]),
(3, [3, 5, 6, 4, 11]),
(3, [3, 6, 5, 4, 11]),
(4, [4, 7, 5, 11, 3, 6]),
(4, [6, 4, 7, 9, 3, 5]),
(4, [4, 5, 3, 10, 6, 7]),
(3, [3, 5, 6, 4, 10]),
(4, [6, 7, 5, 8, 3, 4]),
(3, [4, 5, 3, 6, 7]),
(3, [4, 7, 5, 3, 11]),
(0, []),
(4, [6, 3, 4, 5, 8, 9]),
(0, []),
(4, [3, 4, 10, 11, 5, 6]),
(4, [6, 4, 3, 5, 7, 8]),
(3, [5, 7, 6, 3, 11]),
(4, [5, 4, 3, 11, 6, 7]),
(4, [4, 3, 6, 5, 10, 11]),
(4, [4, 3, 5, 6, 10, 11])]
def ph : List (Nat × Nat) := [(4, 6), (3, 5), (3, 6), (3, 6), (3, 6), (5, 3), (4, 5), (3, 5), (5, 3), (6, 4), (4, 5), (5, 6), (6, 4), (4, 6), (6, 3), (3, 5), (3, 4), (5, 4), (5, 4), (6, 3), (5, 6), (5, 3), (6, 3), (3, 4), (4, 3), (3, 4), (6, 5)]
def Dh : Nat := 0xa123a848cb163ac58d68c36aa4d38f35948c30f3ae40e44e31650ca4d32944e61136d40cb8d3ae34c55236a30eb1436c40ea6839534e5523ad50d69236534ca4d3ad44eb5132948eb563ad58d94d39a34c51036a30d50e35630d54e36e90e94e36538cb5035434cb2532994ea6531134ca503a994d65132530e94c35034eb5536d30eb153ac54d40c39430d64d3123ce65635944d64c3523cc48f35958cb6f39444c55439960d65832590e96436590cb2939440e61435850c90e32c30eb0c35848d61232d50e90e35834c90d3a844ea1132430ea103aca4db2931444db1439830d34f38d3cca1032e90da0e32c90eb2436c90ca0c38c3cd90c36da4e90d30d30f
def Ph : Nat := 0x4fb0f0000000fd000000c0000000ff000000f00000000f000000e000000002102000d000000000200100e000000000004eb0d000000000102100c0000000f00004b0f0000000000004b0e0000000ff000000f0000000f0200100f000000002102100f0000000020014b0f0000000000014b0c000000000004fb0f0000000f00004b0f0000000020014b0f0000000f0200100f000000000200100e0000000000004b0e0000000f0200000d000000002102100f000000000102100c000000002102000d0000000f0200000d0000000000014b0c
theorem oh : (Tab.mk 9 9 0 Dh 114 Ph 27).Ok where
  Y := fun i hi => absurd (by change yd 0 i = 0; rw [yd_eq, Nat.zero_div, Nat.zero_mod]) hi
  D := tbl_sound 18 (ckD 9 9 cfgs) (fun y => DV 9 9 (y % 64) (y / 64 % 64) (y / 4096 % 64))
    (ckD_sound _ _ _ cfgs_ok) dh _ (by decide +kernel)
  P := tbl_sound 64 (ckQ 9) (fun y => PV 9 9 (y % 256) (y / 256))
    (fun a y h => ckP_sound _ _ _ _ _ _ h) ph _ (by decide +kernel)
def csh : List (List Nat) := [ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8, ch9, ch10, ch11, ch12, ch13, ch14, ch15]
theorem hcsh : ∀ c ∈ csh, CK 9 9 (pk c) := by
  intro c hc
  simp only [csh, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kh0
  · exact kh1
  · exact kh2
  · exact kh3
  · exact kh4
  · exact kh5
  · exact kh6
  · exact kh7
  · exact kh8
  · exact kh9
  · exact kh10
  · exact kh11
  · exact kh12
  · exact kh13
  · exact kh14
  · exact kh15
def ih0 : Nat := 0xc0001c0081202f1702e170000c0001c0007c000240132100b2100030002060020203317032170000c03117030170000c0001c0081202f1702e170000c0001c0007c0002401621015210003401805000440005c0090e02d1b02c1b0000c02b1b02a1b0000c0001c0291b004060004c0281b004060004c0000c0271b004060004c0261b0000c0001c012050110500024008120251b0241b0000c0231b0221b0000c000240001c0007c014010132100b21000300020201b0f017170005c01a0f016170005c0000c0190f015170005c0211b0000c0001c008120130f011170005c0201b0000c0001c0007c000240000601f1b01e1b0000c01d1b01c1b0000c0007c0001c010210004001701001010162101521000340040201b0f01a0f0000c0190f0180f0000c0001c01717016170000c01517014170000c0001c0005c008120130f0120f0000c01117010170000c0005c0001c0007c00d2100c21000240000600f1300e130000c00d1300c130000c0004c0040a0005c00b1300a130000c00913008130000c0004c0040a0005c0007c0001c0030600a010092100028003060030100b210003000f0900e05000400003c00706006060070f0060f0000c004020003c0050f0040f0000c004020003c0007c0001c00905008010070100601005210042100020000480002c0006c0008c0220d02109020090081d0071d0061d0007000516000160040a00302003060004000301000300020600202001060000600313002130000c0001c0000600113000130000c0001c0006c0007c0000500040002090010100034000440005c0002c0001502a110290d02809027090262102521024210231d0121d0111d00084035150221104d110210d0200d01e1901d1900080
def ih1 : Nat := 0x90130000c0005c08f1308e130000c08d1308c130000c0005c0006c01805000440040608b1300a1a0000c08a1300a1a0000c0002c08913088130000c08713086130000c0002c0003c00801006010052100321000200010208513084130000c08313082130000c0005c00c05000440003408113080130000c07f1307e130000c0004007d1307c130000c00c050004407b1307a130000c07913078130000c0004007713076130000c00c05000440005c0006c0004c0001c0007c0070a003020750b0740b0000c0730b0720b0000c0001c0710b0700b0000c06f0b06e0b0000c0001c0005c06d0b06c0b0000c06b0b06a0b0000c0001c0690b0680b0000c0670b0660b0000c0001c0005c0006c004060004c008120650b0640b0000c0630b0620b0000c0005c0001c008120610b0600b0000c05f0b05e0b0000c0005c0001c0006c004060004c0007c000240030100b210003001c0501b050005800b160040a0030205d1705c170000c05b1705a170000c0001c05917058170000c05717056170000c0001c0002c0081205517054170000c05317052170000c0002c0001c0007c000240030600040003010132100b210003005107050070000c04f1304e130000c0001c04d0704c070000c04b1304a130000c0001c0004c0081204913048130000c04713046130000c0004c0001c0007c01a0901805000440005c00a160450f0440f0000c0430f0420f0000c0001c000200410f0400f0000c03f0f03e0f0000c0001c001210002403d0f03c0f0000c03b0f03a0f0000c0001c0192100921000280081200a160390f0380f0000c000200370f0360f0000c00121000240350f0340f0000c0192100921000280001c0007c0040a0081603317032170000c0311703017
def ih2 : Nat := 0xde170000c0001c00c09000540006c0005c0002c00821007210062101e1d01d1d000100007c0031a008160070e003060dd1700b1a0000c0dc1700b1a0000c0001c0db1700b1a0000c0da1700b1a0000c0001c0003c0d91b0551b0000c0d81b0541b0000c0001c0d71b0531b0000c0d61b0521b0000c0001c0003c0006c0d513037130000c0d413036130000c0001c0d313013130000c0d213012130000c0001c0003c0d11b02f1b0000c0d01b02e1b0000c0001c0cf1b0111b0000c0ce1b0101b0000c0001c0003c0006c0007c000340130100b01000400002c00821007210062101e1d01d1d0001001b09000680008c00c120cd070cc070000c0cb130ca130000c0001c0c9070c8070000c0c7130c6130000c0001c0005c000400c5070c4070000c0c3130c2130000c0001c0c1070c0070000c0bf130be130000c0001c0005c01805000440040600d060bd1300a1a0000c0bc1300a1a0000c0002c0bb130ba130000c0b9130b8130000c0002c0003c0001c008010060100521003210002000d06001020b7130b6130000c0b5130b4130000c0005c00c05000440001c0010101621000340004c00c120b3070b2070000c0b1130b0130000c0001c0af070ae070000c0ad130ac130000c0001c0005c000400ab070aa070000c0a9130a8130000c0001c0a7070a6070000c0a5130a4130000c0001c0005c018050004400d060a3130a2130000c0a1130a0130000c0004009f1309e130000c00c05000440040a09d1309c130000c00c05000440005c0001c0040600a010092100028004060030100b21000300004c0006c0081200c1209b1309a130000c09913098130000c0005c09713096130000c09513094130000c0005c0006c0004009313092130000c09113
def ih3 : Nat := 0xc0001c0002c1071b05d1b0000c1061b05c1b0000c0001c1051b05b1b0000c1041b05a1b0000c0001c0002c1031b0591b0000c1021b0581b0000c0001c1011b0571b0000c1001b0561b0000c0001c0002c0003c0006c0ff13041130000c0fe13040130000c0001c0fd1303f130000c0fc1303e130000c0001c0002c0fb1301b130000c0fa1301a130000c0001c0f913019130000c0f813018130000c0001c0002c0003c0f71b0331b0000c0f61b0321b0000c0001c0f51b0311b0000c0f41b0301b0000c0001c0002c0f31b0171b0000c0f21b0161b0000c0001c0f11b0151b0000c0f01b0141b0000c0001c0002c0003c0006c0007c000340130100b010004001b090006800821007210062101e1d01d1d000100031a008160001609b1700b1a0000c09a1700b1a0000c0001c099170ef170000c098170ee170000c0001c0006c000500931700b1a0000c0921700b1a0000c0001c09117049170000c09017048170000c0001c0006c01809000540ed170ec17000500851700c090005400b1a0000c0eb170ea17000500841700c090005400b1a0000c0001c00e0e0040a0030500b010004008317047170000c08217046170000c0001c00c09000540006c0005c0002c00821007210062101e1d01d1d000100031a00816000160971700b170000c0961700a170000c0001c095170e9170000c094170e8170000c0001c0006c0005008f170e7170000c08e170e6170000c0001c08d170e5170000c08c170e4170000c0001c0006c0180900054081170e3170000c080170e2170000c0001c07f17009170000c07e17008170000c0001c0005007d170e1170000c07c170e0170000c0001c00c090005400e0e0040a0030500b0100040077170df170000c07617
def ih4 : Nat := 0x431d00074000540003c0031a000160000a0cb1700b1a0000c0ca1700b1a0000c0001c00e0e0006c0b11700f170000c0b01700e170000c0001c00e0e0006c0007c0002c0030a00a0501f01000380030a0030500b0100040000500020a002060c50b0c3170002c00b1a0000c0c40b0c2170002c00b1a0000c0001c0c10b0bf170002c0510b04f170002c0000c0c00b0be170002c0500b04e170002c0000c0001c0006c0ab0b0a9170002c1210b120170002c0000c0aa0b0a8170002c11f0b11e170002c0000c0001c0a70b0a5170002c11d0b11c170002c0000c0a60b0a4170002c11b0b11a170002c0000c0001c0006c0007c000340004401809000540040a00d0a1191700b1a0000c1181700b1a0000c0001c1171700b1a0000c1161700b1a0000c0001c0003c00e0e0020a000540006c11513043130000c11413042130000c0001c11313112130000c11113110130000c0001c0003c00e0e0020a000540006c0007c0002c0060501401003010003000d0a002060020210b171051b0006c00b1a05b1b0006c0000c109171041b0006c00b1a05a1b0006c0000c0001c10a171011b0006c00b1a0571b0006c0000c108171001b0006c00b1a0561b0006c0000c0001c0003c0fd130f51b0006c03f130311b0006c0000c0fc130f41b0006c03e130301b0006c0000c0001c0f9130f11b0006c019130151b0006c0000c0f8130f01b0006c018130141b0006c0000c0001c0003c0007c0005400034001060a11700d170000c0a01700c170000c0001c00e0e0006c0007c00409000500002c001050160101501000440005c0070e0030610f1710e170003c00b1a0000c10d1710c170003c00b1a0000c0001c10b1710a170003c00b1a0000c10917108170003c00b1a
def ih5 : Nat := 0x3414e0f02d0102e010004814d0f14c0f0003014b0f001010003414a0f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e1490f0160500601000201480f02b0500101000340041e1470f0160500601000201460f02b0500101000340000c0001c0004c1450f1440f000301430f00101000341420f02d0102e01000481410f1400f0003013f0f001010003413e0f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e13d0f01605006010002013c0f02b0500101000340041e13b0f01605006010002013a0f02b0500101000340000c0001c0004c0005c1390f1380f000301370f00101000341360f02d0102e01000481350f1340f000301330f00101000341320f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e1310f0160500601000201300f02b0500101000340041e12f0f01605006010002012e0f02b0500101000340000c0001c0004c12d0f12c0f0003012b0f001010003412a0f02d0102e01000481290f1280f000301270f00101000341260f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e1250f0160500601000201240f02b0500101000340041e1230f0160500601000201220f02b0500101000340000c0001c0004c0005c0006c00e120007c0008c033090231d0121d0111d000840131500f11011110380d00e0d03a090100502a050141900319000600031a0451504411
def ih6 : Nat := 0x51616d170002c02b050170100101016210302101521000340041e16c1b1781f0002c0160500801006010052102f21000200051616a170002c02b050170100101016210302101521000340000c0001c0004c1770f003021760300024003021751b000240002c014010132100b21000301740f001010003400d0a1730b0002c0320102d0102e010312102c21000481720f1710f000301700f001010003416f0f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e16e1b16b1f0002c0160500801006010052102f210002000d0a16d170002c02b050170100101016210302101521000340041e16c1b16b1f0002c0160500801006010052102f210002000d0a16a170002c02b050170100101016210302101521000340000c0001c0004c0005c1690f1680f000301670f00101000341660f02d0102e01000481650f1640f000301630f00101000341620f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e1610f0160500601000201600f02b0500101000340041e15f0f01605006010002015e0f02b0500101000340000c0001c0004c15d0f15c0f0003015b0f001010003415a0f02d0102e01000481590f1580f000301570f00101000341560f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e1550f0160500601000201540f02b0500101000340041e1530f0160500601000201520f02b0500101000340000c0001c0004c0005c0006c00e120007c1510f1500f0003014f0f00101
def ih7 : Nat := 0x640031a0031e0010a002060000a00317002170001c00117000170001c0007c0002c00009000500008c0280d025010001900004002060b71b0851b0000c00b1e0001c0b61b0841b0000c00b1e0001c0002c0b51b0831b0000c04b1b0471b0000c0001c0b41b0821b0000c04a1b0461b0000c0001c0002c0007c09f1b07d1b0000c18c1b0e11b0000c0001c09e1b07c1b0000c18b1b0e01b0000c0001c0002c09d1b0771b0000c18a1b0df1b0000c0001c09c1b0761b0000c1891b0de1b0000c0001c0002c0007c0008c0006400109007010341900020022150160101501037210362101e1d01d1d035190001000206005161881b1871b0000c1861b1851b0000c0001c00e120007c1841b1831b0000c1821b1811b0000c0001c00e120007c0008c0002c017010010101621030210152102f190003403a150390d033090231d0121d0111d03819000840006c04211041110020d04005000440031a0031e0010a0b11b0971b0000c00f1b00b1b0000c0001c0b01b0961b0000c00e1b00a1b0000c0001c0002c0a11b07f1b0000c00d1b0091b0000c0001c0a01b07e1b0000c00c1b0081b0000c0001c0002c0006c00e120007c0008c001090080100701006010052101d210002001e1d01d1d000101800f0030217f0300024003021751b000240002c014010132100b210003017e0f001010003417d0317c0b0002c0320102d0102e010312102c210004817b0f0030216803000240030215c03000240002c014010132100b210003017a0f00101000341790f02d0102e01000480000c00a1e0041e02d0102c21000480001c00a060040600a01009210002800a060040600a0100921000280000c0041e16e1b1781f0002c0160500801006010052102f2100020
def ih8 : Nat := 0x2611000441b7170010602611000440000c1b6171b5170000c004050004c00e120040a0180d03905000640007c0005c0001a1821b1811b0000c00e120007c0006c048110470d0460d000680008c0002c0110902b0501701010210152102f19000340001c003060030a1b41b1b31b0006c1b21b1b11b0006c0000c0041e0001c1b01b1af1b0006c1ae1b1ad1b0006c0000c0041e0001c0002c1ac1b1ab1b0006c1aa1b1a91b0006c0000c0041e0001c1a81b1a71b0006c1a61b1a51b0006c0000c0041e0001c0002c0007c1a41b1a31b0006c1a21b1a11b0006c0000c0041e0001c1a01b19f1b0006c19e1b19d1b0006c0000c0041e0001c0002c19c1b19b1b0006c19a1b1991b0006c0000c0041e0001c1981b1971b0006c1961b1951b0006c0000c0041e0001c0002c0007c0008c00060016110360d0005004c050480100a0104b210092104a190002800516003060001a1941b1931b0000c0041e0001c1921b1911b0000c0041e0001c0007c1901b18f1b0000c0041e0001c18e1b18d1b0000c0041e0001c0007c0008c0006c016110070d0060d000500002c01401003010132104d2100b2100e19000300004003a150101102a110231d0121d0111d03819000840020a0001a0031a0031e0c31b0931b0000c00b1e0001c0c21b0921b0000c00b1e0001c0002c0bf1b0911b0000c04f1b0491b0000c0001c0be1b0901b0000c04e1b0481b0000c0001c0002c0007c0a91b08f1b0000c1201b0e71b0000c0001c0a81b08e1b0000c11e1b0e61b0000c0001c0002c0a51b08d1b0000c11c1b0e51b0000c0001c0a41b08c1b0000c11a1b0e41b0000c0001c0002c0007c0008c0002001601037210362101e1d01d1d0001003f1503e150300103d0103c1903b19
def ih9 : Nat := 0x1f31b0000c1f21b1f11b0000c0001c0002c00e120007c00d161f00f1ef0f0000c00e120007c0005c0008c0006c0003405505054010530100044004060022200d06010021ee1b1ed1b0000c1ec1b1eb1b0000c0002c0005c1ea1b1e91b0000c1e81b1e71b0000c0002c00e120007c00d161e60f1e50f0000c00e120007c0005c0008c0006c0001c00044002050170100101000340004c04f210562100024004020022200f021b2031b1030000c0041e0001c1a2031a1030000c0041e0001c0002c004060004c1ae031ad030000c0041e0001c19e0319d030000c0041e0001c0002c004060004c0005c0006c0003005205051010500104f2104e210002405705000580590d01c0d01b0d02c0904c1900078000060041e0001a003060030a001061e41b1e31b0002c1e21b1e11b0002c0008c0007c000050004403505000500006c029110280d0270d0260103e2100019000041e0171df170000c1de171dd170000c0002c0010602611000441dc171db170000c1da171d9170000c0002c004050004c00e121d81b1d71b0000c1d61b1d51b0000c0002c1d41b1d31b0000c1d21b1d11b0000c0002c0006c01a110180d000640007c00d161d01f1cf1f0000c1ce1f1cd1f0000c0002c1cc1f1cb1f0000c1ca1f1c91f0000c0002c004050004c00e120040a1c81f1c71f0000c1c61f1c51f0000c0002c00005000440180d000640007c0005c0001a1c41b1c31b0000c1c21b1c11b0000c0002c00e120007c0006c048110490d0090d000680008c00809006090050500801034210341900020005161c0171bf170000c0010602611000441be171bd170000c004050004c00e121bc1b1bb1b0000c1ba1b1b91b0000c0006c01a110180d000640007c00d161b81700106
def ih10 : Nat := 0x641591b0130e000601571b0180d000640006c0000c0041e0001c0001a0130e000602131b0180d000641411b0130e0006013f1b0180d000640006c0001a0130e000602121b0180d000641291b0130e000601271b0180d000640006c0000c0041e0001c0002c00f060004c0121200e1200a0d04609000580121200e1200a0d04609000580000c0041e0001c0121200e1200a0d04609000580121200e1200a0d04609000580000c0041e0001c0002c0001a0040600b090006000122211230005c0170d0180d0160901509000640040616c0316b070005c0080d03c09000500040600b09000600012216a230005c0170d0180d0160901509000640006c0001a0040600b09000602101b0180d000641531b0040600b09000601521b0180d000640006c0000c0041e0001c0001a0040600b090006020f1b0180d0006413b1b0040600b090006013a1b0180d000640006c0001a0040600b090006020e1b0180d000641231b0040600b09000601221b0180d000640006c0000c0041e0001c0002c0004c0007c023050140100301000300010600e120001a20d2320c230005c00d060004c20b1b00d060004c0000c0041e0001c20a1b2091b0000c0041e0001c0002c0006c0230d0110d03c0905801000500012220817207170000c0041e0001c20617205170000c0041e0001c0002c20417203170000c0041e0001c20217201170000c0041e0001c0002c0006c0005c0550d0180d054090530903001000640007c0550505401053010004404f210562103919000240008c004020111200206010022001b1ff1b0000c1fe1b1fd1b0000c0001c1fc1b1fb1b0000c1fa1b1f91b0000c0001c0002c0005c17d0f1f8230005c1f71b0000c1f61b1f51b0000c0001c1f41b
def ih11 : Nat := 0xc2351b2341b0000c0002c0006c0007c0001c0008c0080100601005210342100020000062331f2321f0007c2311f2301f0007c0000c00a220002c22f1f22e1f0007c22d1f22c1f0007c0000c00a220002c0004c00a1622b1716b170000c22a17229170000c0004c0002c0008c0040a0005c0001c02b0501701001010162101021015210003400f0900e050004001a1103a0d0180d02a0903b190006405c15034110081d0071d0061d005190007000402002220001a0130e0006000122228172271b0000c0041e0001c2261b2251b0000c0041e0001c0002c009122240f2230f0000c0004c0007c0005c0170d0180d01609015090006417b1b0130e0006017a1b0180d000641651b0130e000601631b0180d000640000c0041e0001c14d1b0130e0006014b1b0180d000641351b0130e000601331b0180d000640000c0041e0001c0002c00f060004c00e120091216c03178070005c15f1b0000c0041e0001c1471b12f1b0000c0041e0001c0002c0004c0080d0060d03c090005000912001222220f2210f0000c0005c0004c0170d0180d0160901509000640007c0006c023050140100301000300010600e120001a20d2320c230005c00d060004c2201b00d060004c0000c0041e0001c21f1b21e1b0000c0041e0001c0002c0006c0230d0110d03c0905801000500012221d1721c170000c0041e0001c21b1721a170000c0041e0001c0002c21917218170000c0041e0001c21717216170000c0041e0001c0002c0006c0005c0550d0180d054090530903001000640007c0550505401053010004404f2105621039190002400402002220001a0130e000602151b0180d000641721b0130e000601701b0180d000640006c0001a0130e000602141b0180d
def ih12 : Nat := 0x350500e050220104d0102121020210004000402002220002404d050200502001000600006c0001a00402002220002404d050200502001000600040200c121d80b1d40b0002c1d70b1d30b0002c0005c1d60b1d20b0002c1d50b1d10b0002c0005c0007c053010004400222265070041e0001c264070041e0001c0000c263070041e0001c262070041e0001c0000c0005c261070041e0001c260070041e0001c0000c25f070041e0001c25e070041e0001c0000c0005c0007c00e190003000d060041e25d1b25c1b0002c25b1b25a1b0002c0007c00019000040001c0530105a21000440004c03c0903f0501a010580101821000240030a008162591b2581b0000c0041e0001c2571b2561b0000c0041e0001c0007c0002c0132100e190003000e050220104d0102121020210004000402002220002404d050200502001000600006c0008c0051105c0d00050004020022200c120012201422255231bf230006c008120007c0041e0001c00d220002c0000c255231bf230006c008120007c254230000c0041e0001c2531f008120007c252230000c0041e0001c0002c0008c0005c0004c016090230501401003010132100b210003000122014222510f2500f0004c24f0f24e0f0004c0006c008120041e00022000200001c0007c0000c24d0f24c0f0000c24b0f24a0f0000c0004c2490f2480f0000c2470f2460f0000c0004c0006c008120041e24517244170000c1c7171c5170000c0006c00021000200001c0007c0008c0005c054090550505401030010530105a2100044000240030600022000062431b2421b0000c2411b2401b0000c0002c23f1b23e1b0000c23d1b23c1b0000c0002c0006c23b1b23a1b0000c2391b2381b0000c0002c2371b2361b
def ih13 : Nat := 0x1c06a13060130000c28913288130000c0001c0002c0671305f130000c28713286130000c0001c0661305e130000c28513284130000c0001c0002c0007c0008c0005001c0d01b0d000780080100701006010052101d21034190002000e0e0031e003060030a000500270d02501000040bd1b283170008c08b1b282170008c0000c2811b280170008c27f1b27e170008c0000c0001c00a2227d170008c00a2227c170008c0000c00a2227b170008c00a2227a170008c0000c0001c0002c0bc1b279170008c08a1b278170008c0000c2771b007170008c2761b005170008c0000c0001c00a22275170008c00a22274170008c0000c00a22006170008c00a22004170008c0000c0001c0002c0004c0040a00f0a0a11b07f1b0000c00d1b0091b0000c0001c0a01b07e1b0000c00c1b0081b0000c0001c0002c00e120007c0008c00f1100e0d000600005c008090060900701034190002001405003050130100b0100f2105d21000400006c022150211101e1d01d1d0351900010013120001a00402002220002404d050200502001000600040200c1227323272230002c00f0a0005c27123270230002c00f0a0005c0007c0530100044014220022200d0626f0f0001c00f0a0005c00d0626e0f0001c00f0a0005c0007c000440240105b210000426d070041e0001c26c0f053010004426b070041e0001c00f0a05301000440005c26a070041e0001c2690f0530100044268070041e0001c00f0a05301000440005c0007c004190000c0004c03c0903f0501a010580101821000240030a09b0300a0a0005c00b060004c2671b0000c0041e0001c00d220002c09b0300a0a0005c00b060004c2661b0000c0041e0001c00d220002c0007c0132100e190003001e09
def ih14 : Nat := 0x2a40f2a30f0000c0041e0001c2a2172a1170000c0041e0001c0008c0007c0005c0002c02a11030090008403f15058110550d0180d054090530903c19000640600505f2102c1d00044007020031e00010002060031a2a00729f070007c018160008c29e23018160008c0000c0041e0001c29d2329c230008c29b2329a230008c0000c0041e0001c0002c00d060041e0001c00d060041e0001c0002c0004c00f0a018160008c00f0a018160008c0000c0041e0001c00f0a299230008c00f0a298230008c0000c0041e0001c0002c00d060041e0001c00d060041e0001c0002c0004c0005c05c1503411005190007000516001062970f2960f0000c0041e0001c2950f2940f0000c0041e0001c0008c0007c0002c03a150101102a1103819000840230d0110d05e0904c09000500090e00516017020010629317292170000c0041e0001c29117290170000c0041e0001c0008c0007c0005c0002c02a11030090008403f15058110550d0180d054090530903c1900064061050600505f2102c1d000440006c007020031e000100031a0020602c09000840461102c1d0004401c0d000780190101f01071210702106f1d06e1d06d19000380031a0031e0001a029110280d0270d000040001a0130e0cb1b09b1b0000c00b1e0001c00a220100a0005c0002c00e120007c00d160b11b0971b0000c00f1b00b1b0000c0001c0b01b0961b0000c00e1b00a1b0000c0001c0002c00e120007c0005c0008c0050d008090060900040000600160e000640151207313065130000c00b1e0001c07213064130000c00b1e0001c0002c06f13063130000c28f1328e130000c0001c06e13062130000c28d1328c130000c0001c0002c0007c06b13061130000c28b1328a130000c
def ih15 : Nat := 0x7c2d71f2d61f0007c0000c00a220002c0004c00a162d517178170000c2d4172d3170000c0004c0002c0008c0006405c15034110130d00e050061d0051900070005162d2172d1170008c2d0172cf170008c0000c2ce1700d160008c2cd1700d160008c0000c0420d000440002c005162cc172cb170000c2ca172c9170000c0008c0002c004050004c02a110111d03819000840001c000060031e000100040a0001a0031a005162c8032c7030000c0002c000840006c02611024110420d03e0d0271d000440031a0031e00010005162c61700e120007c2551700e120007c0000c2c51700e120007c2c41700e120007c0000c0008c0002c0111d00084013150061100e0d0580501419000600001c0040a00f0600e120007c00f110061100e0d00060004050004c0031a04515044110431d000740005c02309011090380501021000400031a0031e000100020a034110620d0630500070005160001a2c31b2c21b0000c2c11b2c01b0000c0001c00e120007c2bf1b2be1b0000c2bd1b2bc1b0000c0001c00e120007c0008c000602bb1b2ba1b0000c2b91b2b81b0000c0001c2b71b2b61b0000c2b51b2b41b0000c0001c0006000e120007c2b31b2b21b0000c2b11b2b01b0000c0001c2af1b2ae1b0000c2ad1b2ac1b0000c0001c0006000e120007c0008c0006c0002c03a15064110101102a110390d0111d03819000840650903021000540010101621015210371d0361d02f1900034007020031e000100001a0020606209000600031a017022ab072aa070004c2a9170002c2a80f2a70f0002c0000c0041e0001c008120041e0001c0007c008162a60f2a50f0000c0041e0001c008120041e0001c0007c0002c0008c0005c0580900070005160170200106
def ih16 : Nat := 0x6c01a110180d00064004060001a1251b0006c016110060d000503031b1241b0006c01a110180d000640000c0041e0001c0004c0007c0008c023050120500024003060001a0b1030a1030000c0041e0001c00f0300d030000c0041e0001c0004c0b0030a0030000c0041e0001c00e0300c030000c0041e0001c0004c0005c0006c016110080d0070d0060d0050901d090005001e0501d0504d21000400002c0132100b2100e190003003a150101102a110231d0121d0111d038190008400202002220031a01312000700001a0010600e120007c0006c3021717d0f0006c00e120007c3011700e120007c0000c300172ff170000c0001c2fe1700e120007c2fd170000c2fc172fb170000c0001c0002c00d062fa172f9170000c2f8172f7170000c0002c0001c0004c00d160008c0007803a150101102a1103819000840420d03e0d0410d03d1d00044002220031a0131200070001062f6232f5230006c0007800e120007c2f41f00e120007c0008c2f31f00e120007c2f21f00e120007c0008c0000c2f11f00e120007c2f01f00e120007c0008c2ef1f00e120007c2ee1f00e120007c0008c0000c0001c2ed1f00e120007c2ec1f00e120007c0008c2eb1f00e120007c2ea1f00e120007c0008c0000c2e9232e8230008c2e7232e6230008c0000c0001c0002c00d062e51f00e120007c2e41f00e120007c0008c2e31f00e120007c2e21f00e120007c0008c0000c0001c00d062e1232e0230008c2df232de230008c0000c0001c0002c0004c03a150101102a1103819000840420d03e0d0410d03d1d000440005c04209041090020500024000060031e000100031a0031e00010013122dd1f2dc1f0007c2db1f2da1f0007c0000c00a220002c2d91f2d81f
def ih17 : Nat := 0x1a0040600b09000603171b0180d000641551b0040600b09000601541b0180d000640006c0000c0041e0001c0004c0007c0008c023050120501105000240051601112004060004c3161b3151b0005c004060004c31413004060004c0000c0041e0001c1b4031b0030005c004060004c1661b004060004c0000c0041e0001c0006c00e120007c00d163131f00e120007c3121f00e120007c0000c0041e0001c004060004c0005c0008c00058023050120501105000240590d01c0d01b0d0310902c0900078003020001a3111b000603101b0180d000641511b1501b0006014f1b0180d000640006c30f1314e1b0006c01c0d01b0d000780001a1761b0006030e1b0180d000641391b1381b000601371b0180d000640006c30d131361b0006c01c0d01b0d000780000c0041e0001c00a060040601c0d02c090007800a060040601c0d02c09000780000c0041e0001c0004c0121200e1200a0d04609000580121200e1200a0d04609000580000c0041e0001c004060001a1491b0006c016110060d0005030c1b1481b0006c01a110180d00064004060001a1311b0006c016110060d0005030b1b1301b0006c01a110180d000640000c0041e0001c0004c0007c0001a30a1b000603091b0180d000641451b1441b000601431b0180d000640006c308131421b0006c01c0d01b0d000780001a3071b000603061b0180d0006412d1b12c1b0006012b1b0180d000640006c3051312a1b0006c01c0d01b0d000780000c0041e0001c00a060040601c0d02c090007800a060040601c0d02c09000780000c0041e0001c0004c0121200e1200a0d04609000580121200e1200a0d04609000580000c0041e0001c004060001a13d1b0006c016110060d000503041b13c1b
def ih18 : Nat := 0x4c0560b0520b0004c0007c02121020210004006909004090220504d050005000e0d00319000600005c0070e003060060e00505000200004006a09000680006c00d160040a00206000440005c0590d01c0d01b0d0310902c09000780008c0002c005160001a0012231e23000540130e31103000540005c0140d0130900b090006031d1b0180d000641801b0012217f0f000540130e17503000540005c0140d0130900b090006017e1b0180d000640006c0001a17f1b0006031c1b0180d000641691b1681b000601671b0180d000640006c0000c0041e0001c00a060041e0001c0004c0121200e1200a0d04609000580121200e1200a0d04609000580000c0041e0001c0001a0040600b0900060001222c1030005c0170d0180d016090300901509000640040616e03178070005c0080d03c0903b09000500040600b09000600012216d230005c0170d0180d016090300901509000640006c0001a0040600b090006031b1b0180d000641611b0040600b09000601601b0180d000640006c0000c0041e0001c0004c0007c0001a001223110f000540130e31103000540005c0140d0130900b090006031a1b0180d000641771b001221760f000540130e17503000540005c0140d0130900b09000601741b0180d000640006c0001a3191b000603181b0180d0006415d1b15c1b0006015b1b0180d000640006c0000c0041e0001c00a060041e0001c0004c0121200e1200a0d04609000580121200e1200a0d04609000580000c0041e0001c0001a0040600b0900060001222c1030005c0170d0180d016090300901509000640040616e0316b070005c0080d03c0903b09000500040600b09000600012216d230005c0170d0180d016090300901509000640006c
def ih19 : Nat := 0x180d000643300f32f0f0006032e0f0180d000640006c00e1201c0d02c090007800f1a0000c0041e0001c06b210092104a19000280007c0001a00c0e0141632d0b004060004c00e120007c067050312102c21000540130e00306066210004032c0b004060004c00e120007c067050312102c21000540005c05e0d0680904b05000480130e000060041e0001c32b0f00f1a0000c0041e0001c00028000060041e0001c32a0f00f1a0000c0041e0001c000280007c02121020210004002f0900050003190006000d160040a001063290700f1a0000c0041e3280f00f1a0000c0052100421000200001c3270700f1a0000c00c050004c0007c0540905a05000440005c05a0d0180d0300903d0903b190006400d160030a00106326070000602921000400011a0000400f1a0000c0041e3230f0052100421000200011a0000400f1a0000c0001c1b8070011a0000400f1a0000c00c050004c0007c0380903a05000440130e1020b00f060004c1000b0d60b0004c0007c021210202100040035090220504d05000600360d000500020a002060004400c0e3250b004060004c00e120007c0312102c210004803a090100502a0500319000600390d03309000540040a0020600106324070000602921000400011a0000400f1a0000c0041e3230f0052100421000200011a0000400f1a0000c0001c1b7070011a0000400f1a0000c00c050004c0007c038090040903a0500050001063220700f1a0000c0041e3210f00f1a0000c0052100421000200001c3200700f1a0000c00c050004c0007c05409030090530905a0503b19000640004400c0e0130e00306066210004031f0b004060004c00e120007c067050312102c21000540680904b05000480130e0580b00f06
def ih20 : Nat := 0x450900044000603520f351170005c05a0d0180d0300903d090006400222002060010603b090005000a060004c000443500f0022204d050005000222010050005434f170022204d05000500022201005000540005c0690d0006034e0f34d170005c00d0d0180d0300903d09000640006c00f1a0000c0041e0001c00c2103919000240001a3150f0006034c0f0180d0006434b0f34a0f000603490f0180d000640006c00f1a0000c0041e0001c06b210092104a19000283481300f1a0000c0041e0001c3471300f1a0000c3461300f1a0000c0001c000203451332d170005c00f1a0000c0041e0001c00c21000243441300f1a0000c0041e0001c06b2100921000283430f00f1a0000c0041e0001c3420f00f1a0000c3410f00f1a0000c0001c000203400f33f170005c00f1a0000c0041e0001c00c210002433e0f00f1a0000c0041e0001c06b2100921000280006c0590d01c0d01b0d0310902c0904c190007800e120011a000040001a0130e000060041e0001c020210004000319000600030a33d0f0011a0000400f1a0000c0041e0011a000040001c33c0f00f1a0000c33b0f00f1a0000c0001c03419000202d2072d0070005c00d060004c00f1a0000c0041e0001c0650500c21039190002403809000440130e000060041e0001c020210004000319000600006c016110370d02f090005033a0f00f1a0000c0041e0001c3390f00f1a0000c2710f00f1a0000c0001c000203380f337170005c00f1a0000c0041e0001c00c21000243360f00f1a0000c0041e0001c3350f00f1a0000c2700f00f1a0000c0001c000203340f333170005c00f1a0000c0041e0001c00c21000240006c01a1105a0d0180d0300903d0903b19000640001a3320f000603310f
def ih21 : Nat := 0x180d000643850f3840f000603830f0180d000640006c00f1a0000c0001c0001a3820f000603810f0180d000643800f37f0f0006037e0f0180d000640006c00f1a0000c0001a37d0f0006037c0f0180d0006437b0f37a0f000603790f0180d000640006c00f1a0000c0001c0007c0008c3781300f1a0000c3771300f1a0000c0001c3760f00f1a0000c3750f00f1a0000c0001c0006c00e120007c00d160040a00206000440005c0008c0590d01c0d01b0d0310902c090007803b2103419000200001a3160f00f1a0000c0041e0001c00e123740f00f1a0000c0041e0001c000500007c3730f00f1a0000c0041e0001c00e123720f00f1a0000c0041e0001c000500007c0008c000603710f00f1a0000c0041e0001c3700f00f1a0000c0041e0001c0007c00d1600d0a00306000400005c0008c05a0d0180d0300903d090006436f0f36e0f0006036d0f0180d0006400f1a0000c0041e0001c36c0f36b0f0006036a0f0180d0006400f1a0000c0041e0001c0007c3690f3680f000603670f0180d0006400f1a0000c0041e0001c3660f3650f000603640f0180d0006400f1a0000c0041e0001c0007c0008c0006c363133620f0006c00f1a0000c0041e0001c00e120007c00d1600d0a00306000400005c0008c0590d01c0d01b0d0310902c0900078047210092104a19000280001a3610f000603600f0180d0006435f0f35e0f0006035d0f0180d000640006c0011a0000400f1a0000c0041e0011a0000400f1a0000c0001c0001a35c0f0006035b0f0180d0006435a0f3590f000603580f0180d000640006c00f1a0000c0001a3570f000603560f0180d000643550f3540f000603530f0180d000640006c00f1a0000c0001c03419000200001a0022200106
def ih22 : Nat := 0x5c3b90f0000c02609000243b80f3b70f0000c0090e05b05000240006c0001c0007c0008c00020006223b60f3b50f0000c0041e0001c0022206c05000240090e00706000480006c008120041e0001c0007c0008c009210002800d2200a223b4073b3070000c3b2073b1070000c0004c0090e0006c008120041e00022000200001c0007c0005c0540905a0501805000443b00f3af0f0000c0041e0001c3ae0f3ad0f0000c3ac0f3ab0f0000c0001c000203aa0f3a9170005c3a80f0000c0041e0001c00c21000243a70f3a60f0000c0041e0001c06b2100921000280090e00706006063a50f3a40f0000c0001c005210042100020000480006c008120041e3a30f3a20f0000c3a10f3a00f0000c0006c0052100421000200001c0007c0008c0002c00c120030200122014222b5031c0230006c008120007c0041e0001c00d220002c0000c2c1031c0230006c008120007c39f230000c0041e0001c39e1f008120007c39d230000c0041e0001c0002c0008c0005c000240004c00306000400160903705036050132100b210003001a1103a0d0180d0100902a0903b190006405c15034110081d0071d0061d00519000700191a0001a39c0f0006039b0f0180d0006439a0f3990f000603980f0180d000640006c00f1a0000c0001a3970f000603960f0180d000643950f3940f000603930f0180d000640006c00f1a0000c0001c0001a3920f000602ab0f0180d000643910f3900f000602aa0f0180d000640006c00f1a0000c0001a38f0f000602730f0180d0006438e0f38d0f000602720f0180d000640006c00f1a0000c0001c0007c0001a38c0f0006038b0f0180d0006438a0f3890f000603880f0180d000640006c00f1a0000c0001a3870f000603860f
def ih23 : Nat := 0x115070004c0101e113070004c0000c0001c08b0b282070004c08a0b278070004c0000c0101e3de0f0004c0101e3dd0f0004c0000c0001c0005c0121227d070004c01212275070004c0000c0101e114070004c0101e111070004c0000c0001c0121227c070004c01212274070004c0000c0101e3dc0f0004c0101e3db0f0004c0000c0001c0005c0007c035090220504d05020050200100319000600030a0081600c123da1b3d91b0000c0041e0001c3d81b3d71b0000c0041e0001c0007c0004c01105000243d61b3d51b0000c0041e0001c3d41b3d31b0000c0041e0001c000243d21b3d11b0000c0041e0001c3d01b3cf1b0000c0041e0001c000240007c0002c0050905c050132100b2100e19000300191a014062650f2610f0000c0001c014062630f25f0f0000c0001c0007c00e2103419000200000a0492100921000281e0070011a000041dc07004190000c3ce070011a000043cd07004190000c0004c1df070011a000041db07004190000c3cc070011a000043cb07004190000c0004c0005c1de070011a000041da07004190000c3ca070011a000043c907004190000c0004c1dd070011a000041d907004190000c3c8070011a000043c707004190000c0004c0005c0007c0002c0380903a050180502a010004401a0e04307112070000c039073c6070000c0005c04207110070000c038073c5070000c0005c0007c0004c035090220504d05020050200100319000600006c0051105c0d03409000500008c0191a000222a00f29f0f0000c3c40f3c30f0000c0001c001223c2170005c3c10f0000c001223c0170005c3bf0f0000c0001c02609000240090e006063be0f3bd0f0000c0001c04a21000480006c008123bc0f3bb0f0000c001223ba17
def ih24 : Nat := 0xf1a0000c0001c0aa0f00f1a0000c11f0f00f1a0000c0001c0002c0a70f00f1a0000c11d0f00f1a0000c0001c0a60f00f1a0000c11b0f00f1a0000c0001c0002c0007c0008c00044000540180d000640090e00e0e00a0901f050004800e0e0030900b05000500006c015120030a0751300f1a0000c00b1e0001c0741300f1a0000c00b1e0001c0002c00e0e0006c0711300f1a0000c3f01300f1a0000c0001c0701300f1a0000c3ef1300f1a0000c0001c0002c00e0e0006c0007c06d1300f1a0000c3ee1300f1a0000c0001c06c1300f1a0000c3ed1300f1a0000c0001c0002c00e0e0006c0691300f1a0000c3ec1300f1a0000c0001c0681300f1a0000c3eb1300f1a0000c0001c0002c00e0e0006c0007c0008c000440030900b050005001c0d01b0d00078006010052101d210341900020022150211101e1d01d1d0351900010013120001a0030a00c120cb0300a0a0005c3ea1b0000c0041e0001c00d220002c0cb0300a0a0005c3e91b0000c0041e0001c00d220002c0007c04d210004000302014223e81b0041e0001c00d220002c3e71b0041e0001c00d220002c0007c0000c0002400b060041e0001c00d220002c00b060041e0001c00d220002c0007c04d21000400004c0050905c050132100b2100e19000300191a000220002000622000283e6070011a000043e507004190000c3e4070011a000043e307004190000c0004c00f0a0005c3e2070011a000043e107004190000c3e0070011a000043df07004190000c0004c00f0a0005c0007c0002c0380903a050180502a01000440006c0191a0002200020006220002800d220002c04d0502001000600051105c0d0340900050013120001a0bd0b283070004c0bc0b279070004c0000c0101e
def ih25 : Nat := 0x31a0031e0011a02401000040001a00c0e0130e00a0901f05000480130e0030900b0500050000600160e0020a0c50f00f1a0000c00b1e0001c0c40f00f1a0000c00b1e0001c0002c0c10f00f1a0000c0510f00f1a0000c0001c0c00f00f1a0000c0500f00f1a0000c0001c0002c0007c0ab0f00f1a0000c1210f
def sh1 : List (Nat × Nat) := [(6719406209,61999743102),(6711017601,62008131702),(6710886529,61865590902),(6710886401,61864935670),(4563402753,64012419190),(4294967297,27699183622),
(1,4294967296)]
def sh2 : List (Nat × Nat) := [(4362152089,64341694310),(4362152081,64341694318),(4362151953,64341694438),(4362149905,64341696358),(4362141713,62060001126),(4362076177,62060037990),
(4294967313,62126032742),(4294967297,62058922006),(1,4294967296)]
def sh3 : List (Nat × Nat) := [(42968588289,25750864126),(42968580097,25750872318),(8608841729,57819725942),(18907137,32048873478),(2129921,4848615424),(32769,4297064448),
(1,4295000064)]
def sh4 : List (Nat × Nat) := [(35815425,6392184832),(2260993,6425739264),(2129921,4848746496),(32769,4297064448),(1,4295000064)]
def sh5 : List (Nat × Nat) := [(9798068737,58913019390),(9798066689,58913021302),(9663848961,22540014966),(9663840769,22405805430),(9663709697,22405645686),(9663709185,22404989558),
(8589967361,23356047476),(32769,12886999040),(1,4295000064)]
def sh6 : List (Nat × Nat) := [(36943528329,31766773366),(36943528321,31766773374),(36809310593,31900989046),(34661826945,33914254966),(34661826817,31766771446),
(302088449,66126509686),(302088193,31766749558),(302022657,31762481270),(268468225,30637293684),(32769,13155434496),(1,4295000064)]
def sh7 : List (Nat × Nat) := [(35434561937,33204239974),(35434561809,33204240102),(1074823441,65416492646),(1073774865,31057802854),(33041,32080164454),(32785,31006392676),
(32769,13155434512),(1,4295000064)]
def sh8 : List (Nat × Nat) := [(2450071681,65044668286),(302588033,67192151934),(302063745,65045190518),(268509313,30718482294),(73857,13169383266),(73729,4311013346),
(8193,4297184610),(1,4295024640)]
def sh9 : List (Nat × Nat) := [(45097685505,23354404350),(45097161217,23354928502),(42949677569,25501887862),(8589939201,57714142582),(8589938689,23353945974),
(8589934593,22280204404),(1,12884959232)]
def sh10 : List (Nat × Nat) := [(10770975745,57864680446),(10737421313,57881457662),(10737420289,56639943796),(8589936641,58787426420),(8589934593,22280206452),(1,12884959232)]
def sh11 : List (Nat × Nat) := [(42983227777,25652428414),(42949673345,25669205630),(42949673217,25501433590),(8589934849,57713688182),(8589934593,22280207732),(1,12884959232)]
def sh12 : List (Nat × Nat) := [(34645999745,34073473150),(34645999617,34072948982),(34629222401,31929196660),(34628173825,30636302452),(268435457,64994992244),(1,13153394688)]
def rh : List Nat := [ih0, ih1]
def gh : List Seg := [([ih2, ih3], sh1),([ih4, ih5], sh2),([ih6, ih7], sh3),([ih8, ih9], sh4),([ih10, ih11], sh5),([ih12, ih13], sh6),([ih14, ih15], sh7),
([ih16, ih17], sh8),([ih18, ih19], sh9),([ih20, ih21], sh10),([ih22, ih23], sh11),([ih24, ih25], sh12)]
theorem treeh : SV 9 9 (2 ^ 0) (0) :=
  tree_seg _ _ _ _ _ _ csh hcsh oh rh gh _ _ (by decide +kernel)

theorem short_nine (n : ℕ) (h10 : n ≤ 9) (F : Finset (Finset (Fin n))) (h1 : ∃ B ∈ F, B.Nonempty) (h2 : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2 * frequency F x := by
  by_cases h4 : n ≤ 4
  · exact from_tree n 0 0 0 (fun h => absurd rfl h) (Nat.zero_le _) (Or.inl h4) F h1 h2
  have h : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact from_tree 5 5 5 0 (fun _ => rfl) le_rfl (Or.inr treee) F h1 h2
  · exact from_tree 6 6 6 0 (fun _ => rfl) le_rfl (Or.inr treeu) F h1 h2
  · exact from_tree 7 7 7 0 (fun _ => rfl) le_rfl (Or.inr trees) F h1 h2
  · exact from_tree 8 8 8 0 (fun _ => rfl) le_rfl (Or.inr treeq) F h1 h2
  · exact from_tree 9 9 9 0 (fun _ => rfl) le_rfl (Or.inr treeh) F h1 h2

end U551

theorem solution (n : ℕ) (hn : n ≤ 9) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by
  exact U551.short_nine n hn F hNonempty hSpan
