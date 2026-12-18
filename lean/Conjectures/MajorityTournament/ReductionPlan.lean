module

public import Conjectures.MajorityTournament.ReductionLow

/-!
# Local strategies for a pair of vertices of outdegree three

There are at most five other vertices beaten by at least one member of the
pair. A strategy consists of a list of proposed lifts. A proposal must be
certified everywhere except possibly at one indicated row. Failure there
gives bounds on the two other exterior excesses for the next proposal.
This allows the finite calculation to avoid enumerating exterior counts.
-/

@[expose] public section

namespace MajorityTournament.Reduction
open Finset

/-- Width of the local set when the pair has `h` common successors. -/
def width (h : ℕ) := 5 - h

/-- The first block beats x only, the second beats y only.
The common successors occur last. -/
def beatX (h i : ℕ) : Bool := decide (i < 3 - h)

def beatY (h i : ℕ) : Bool := decide (3 - h ≤ i ∧ i < 5 - 2*h)

def tria : ℕ → ℕ
  | 0 => 0
  | n+1 => tria n + n

/-- The i-th digit, starting at the units place. -/
def digit (b : ℕ) : ℕ → ℕ → ℕ
  | z, 0 => z % b
  | z, i+1 => digit b (z / b) i

def arc (z i j : ℕ) : Bool :=
  if i < j then decide (digit 2 z (tria j + i) = 1)
  else if j < i then decide (digit 2 z (tria i + j) ≠ 1)
  else false

theorem arc_self (z i : ℕ) : arc z i i = false := by simp [arc]

theorem arc_opp (z : ℕ) {i j : ℕ} (ne : i ≠ j) :
    arc z i j = true ↔ ¬ arc z j i = true := by
  by_cases hij : i < j
  · have hji : ¬j < i := by omega
    simp [arc, hij, hji]
  have hji : j < i := by omega
  simp [arc, hij, hji]

def shade (z : ℕ) : Color := ⟨z % 3, Nat.mod_lt _ (by decide)⟩

def paint (z i : ℕ) : Color := shade (digit 3 z i)

def cx (p : ℕ) := shade p
def cy (p : ℕ) := shade (p / 3)
def spare (p : ℕ) := shade (p / 9)
def changed (p : ℕ) := p / 27 % 6
def suspect (p : ℕ) := p / 162

def after (c : ℕ → Color) (p i : ℕ) : Color :=
  if i = changed p then spare p else c i

def pt (b : Bool) (c j : Color) : ℤ :=
  if b then (if c = j then -1 else 1) else 0

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f n + total f n

def inside (a : ℕ) (c : ℕ → Color) (n i : ℕ) (j : Color) : ℤ :=
  total (fun r => pt (arc a i r) (c r) j) n

def target (h a : ℕ) (c : ℕ → Color) (p i : ℕ) : ℤ :=
  let j := after c p i
  pt (beatY h i) (cy p) j + (pt (beatX h i) (cx p) j +
    inside a (after c p) (width h) i j)

def xBal (h : ℕ) (c : ℕ → Color) (p : ℕ) : ℤ :=
  pt true (cy p) (cx p) +
    total (fun i => pt (!beatX h i) (after c p i) (cx p)) (width h)

def yBal (h : ℕ) (c : ℕ → Color) (p : ℕ) : ℤ :=
  total (fun i => pt (!beatY h i) (after c p i) (cy p)) (width h)

def acceptable (h : ℕ) (c : ℕ → Color) (p : ℕ) : Bool :=
  decide (cx p ≠ cy p ∧ spare p ≠ cx p ∧ spare p ≠ cy p ∧
    0 ≤ xBal h c p ∧ 0 ≤ yBal h c p)

def every (q : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => q n && every q n

theorem every_true {q : ℕ → Bool} {n : ℕ} (ok : every q n = true) :
    ∀ i < n, q i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at ok
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ ok.1
    exact ih ok.2 i (by omega)

abbrev License := ℕ → Color → ℤ → Bool

/-- Initial information from the smaller tournament. -/
def initial (h b : ℕ) (c : ℕ → Color) : License :=
  fun i j d => decide (j = c i ∧ inside b c (width h) i j ≤ d)

/-- What we know if proposal p failed on its one exceptional row. -/
def refineAt (h a : ℕ) (c : ℕ → Color) (p : ℕ) (L : License) : License :=
  fun i j d => L i j d ||
    decide (i = suspect p ∧ j ≠ after c p i ∧ -target h a c p i - 1 ≤ d)

def strategy (h a : ℕ) (c : ℕ → Color) : List ℕ → License → Bool
  | [], _ => false
  | p :: ps, L =>
    acceptable h c p &&
      every (fun i => decide (i = suspect p) || L i (after c p i) (target h a c p i))
        (width h) &&
      (if suspect p < width h then strategy h a c ps (refineAt h a c p L) else true)

def safe (h a : ℕ) (c : ℕ → Color) (e : ℕ → Color → ℤ) (p : ℕ) : Prop :=
  cx p ≠ cy p ∧ spare p ≠ cx p ∧ spare p ≠ cy p ∧
    0 ≤ xBal h c p ∧ 0 ≤ yBal h c p ∧
    ∀ i < width h, e i (after c p i) ≤ target h a c p i

/-- Soundness of one strategy. No assumptions on the size or parity of
exterior excesses are needed. -/
theorem strategy_sound {h a : ℕ} {c : ℕ → Color} {e : ℕ → Color → ℤ}
    (pair : ∀ i < width h, ∀ j k, j ≠ k → e i j + e i k ≤ 0)
    {ps : List ℕ} {L : License}
    (info : ∀ i < width h, ∀ j d, L i j d = true → e i j ≤ d)
    (ok : strategy h a c ps L = true) : ∃ p, safe h a c e p := by
  induction ps generalizing L with
  | nil => simp [strategy] at ok
  | cons p ps ih =>
    rw [strategy, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨hacc,rows⟩,tail⟩ := ok
    obtain ⟨hxy,hxz,hyz,hx,hy⟩ := of_decide_eq_true hacc
    by_cases hfail : suspect p < width h ∧
        target h a c p (suspect p) < e (suspect p) (after c p (suspect p))
    · rw [ite_eq_left hfail.1] at tail
      refine ih (L := refineAt h a c p L) ?_ tail
      intro i hi j d hd
      rw [refineAt, Bool.or_eq_true] at hd
      rcases hd with hold|hnew
      · exact info i hi j d hold
      obtain ⟨eq,ne,hd⟩ := of_decide_eq_true hnew
      have hp := pair i hi j _ ne
      subst i
      omega
    refine ⟨p,hxy,hxz,hyz,hx,hy,?_⟩
    intro i hi
    have row := every_true rows i hi
    simp only [Bool.or_eq_true, decide_eq_true_eq] at row
    rcases row with eq|hrow
    · subst i
      omega
    exact info i hi _ _ hrow

def scripts (h a b z : ℕ) (ps : List ℕ) : Bool :=
  strategy h a (paint z) ps (initial h b (paint z))

/-- Orient each of the three blocks along a directed path. Only arcs
consecutive within the same block are prescribed. -/
def ordered (h a : ℕ) : Bool :=
  if h = 0 then arc a 0 1 && arc a 1 2 && arc a 3 4
  else if h = 1 then arc a 0 1
  else arc a 1 2

/-- By permuting the palette, the last color can be 0 and the
penultimate color can be 0 or 1. -/
def paintCount (h : ℕ) := 2 * 3 ^ (width h - 2)

/-- List each original directed arc lost by changing the local orientation.
Every reversal removes exactly one of the original arcs. -/
def lost (a b n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i => (List.range n).map fun j => (i,j)).filter
    fun e => arc a e.1 e.2 && !arc b e.1 e.2

theorem mem_lost {a b n i j : ℕ} (hi : i < n) (hj : j < n)
    (old : arc a i j = true) (new : ¬ arc b i j = true) : (i,j) ∈ lost a b n := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  · simp [old,new]

/-- The replacement has at most three reversals and supports all old
colorings. The choice of replacement precedes the choice of coloring. -/
def BoardOk (h a b : ℕ) : Prop :=
  (lost a b (width h)).length ≤ 3 ∧
    ∀ z : ℕ, z < paintCount h → ∃ ps : List ℕ, scripts h a b z ps = true

def PairCertificate : Prop :=
  ∀ h : ℕ, h ≤ 2 → ∀ a : ℕ, a < 2 ^ tria (width h) → ordered h a = true →
    ∃ b : ℕ, BoardOk h a b

theorem scripts_sound {h a b z : ℕ} {ps : List ℕ} {e : ℕ → Color → ℤ}
    (ok : scripts h a b z ps = true)
    (pair : ∀ i < width h, ∀ j k, j ≠ k → e i j + e i k ≤ 0)
    (old : ∀ i < width h, e i (paint z i) ≤ inside b (paint z) (width h) i (paint z i)) :
    ∃ p, safe h a (paint z) e p := by
  refine strategy_sound pair ?_ ok
  intro i hi j d hL
  obtain ⟨eq,hb⟩ := of_decide_eq_true hL
  subst j
  exact le_trans (old i hi) hb

/-- A table is read from largest index down. Each entry is one linear
strategy. -/
def checkTable {β : Type} (predicate : ℕ → β → Bool) : ℕ → List β → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, x :: xs => predicate n x && checkTable predicate n xs

theorem checkTable_true {β : Type} {predicate : ℕ → β → Bool}
    {n : ℕ} {xs : List β} (ok : checkTable predicate n xs = true) :
    ∀ i < n, ∃ x, predicate i x = true := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp [checkTable] at ok
    | cons x xs =>
      rw [checkTable, Bool.and_eq_true] at ok
      intro i hi
      by_cases eq : i = n
      · subst i
        exact ⟨x,ok.1⟩
      exact ih ok.2 i (by omega)

def checkBoard (h a b : ℕ) (t : List (List ℕ)) : Bool :=
  decide ((lost a b (width h)).length ≤ 3) && checkTable (scripts h a b) (paintCount h) t

theorem boardProof {h a b : ℕ} {t : List (List ℕ)} (ok : checkBoard h a b t = true) :
    ∃ b : ℕ, BoardOk h a b :=
  ⟨b,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,
    checkTable_true (Bool.and_eq_true_iff.mp ok).2⟩

abbrev Board := ℕ × List (List ℕ)

/-- A chunk of orientations. The table skips orientations without the
prescribed paths. -/
def family (h lo : ℕ) : ℕ → List Board → Bool
  | 0, _ => true
  | k+1, bs =>
    if ordered h (lo+k) then
      match bs with
      | [] => false
      | (b,t) :: rest => checkBoard h (lo+k) b t && family h lo k rest
    else family h lo k bs

def RangeOk (h lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → ordered h a = true →
    ∃ b : ℕ, BoardOk h a b

theorem familyProof {h lo k : ℕ} {bs : List Board} (ok : family h lo k bs = true) :
    RangeOk h lo (lo + k) := by
  induction k generalizing bs with
  | zero => intro a _ _; omega
  | succ k ih =>
    intro a ha ha' ho
    rw [family.eq_def] at ok
    simp only at ok
    by_cases hi : a = lo + k
    · subst a
      rw [ite_eq_left ho] at ok
      rcases bs with _ | ⟨⟨b,t⟩,bs⟩
      · simp at ok
      exact boardProof (Bool.and_eq_true_iff.mp ok).1
    have alt : a < lo + k := by omega
    split at ok
    · rcases bs with _ | ⟨⟨b,t⟩,bs⟩
      · simp at ok
      exact ih (Bool.and_eq_true_iff.mp ok).2 a ha alt ho
    exact ih ok a ha alt ho

theorem join {h lo m hi : ℕ} (left : RangeOk h lo m) (right : RangeOk h m hi) :
    RangeOk h lo hi := by
  intro a ha ha' ho
  by_cases hl : a < m
  · exact left a ha hl ho
  exact right a (by omega) ha' ho

theorem of_ranges (r0 : RangeOk 0 0 1024) (r1 : RangeOk 1 0 64)
    (r2 : RangeOk 2 0 8) : PairCertificate := by
  intro h hle a hbound ho
  have cases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases cases with e|e|e <;> subst h
  · exact r0 a (Nat.zero_le _) hbound ho
  · exact r1 a (Nat.zero_le _) hbound ho
  exact r2 a (Nat.zero_le _) hbound ho

end MajorityTournament.Reduction
