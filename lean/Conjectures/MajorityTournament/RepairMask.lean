module

public import Conjectures.MajorityTournament.Basic

/-!
# Exact truth tables for the tournament repair lemma

A bit of a natural number represents one valuation of a finite set of
directed pairs. The verification below only needs the existence of the
bit representing a given orientation. The checks use kernel reduction.
-/

@[expose] public section

namespace MajorityTournament.Repair

def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + n

theorem triangle_mono {m n : ℕ} (h : m ≤ n) : triangle m ≤ triangle n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [triangle]
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem pair_lt {i j n : ℕ} (hij : i < j) (hj : j < n) :
    triangle j + i < triangle n := by
  have h := triangle_mono hj
  rw [triangle] at h
  omega

theorem pair_unique {i j u v : ℕ} (hi : i < j) (hu : u < v)
    (h : triangle j + i = triangle v + u) : i = u ∧ j = v := by
  rcases Nat.lt_trichotomy j v with h' | h' | h'
  · have := pair_lt hi h'
    omega
  · subst v
    omega
  · have := pair_lt hu h'
    omega

/-- The first `2^m` bits, all set. -/
def full (m : ℕ) : ℕ := (1 <<< (1 <<< m)) - 1

@[simp] theorem bit_full (m z : ℕ) : (full m).testBit z = decide (z < 2^m) := by
  simp only [full, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem bit_full_of_lt {m z : ℕ} (hz : z < 2^m) : (full m).testBit z = true := by
  simp [hz]

/-- Generate each column by duplicating the shorter truth table. -/
def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, i =>
    if i == m then full m <<< (1 <<< m)
    else
      let x := column m i &&& full m
      x ||| (x <<< (1 <<< m))

theorem realize (m : ℕ) (a : ℕ → Bool) :
    ∃ z : ℕ, z < 2^m ∧ ∀ i < m, (column m i).testBit z = a i := by
  induction m with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ m ih =>
    obtain ⟨z,hz,ih⟩ := ih
    cases ha : a m with
    | false =>
      refine ⟨z, by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      have hlt : ¬ z ≥ 2^m := by omega
      by_cases he : i = m
      · subst i
        simp [column, Nat.one_shiftLeft, Nat.testBit_shiftLeft, hlt, ha]
      · have hi' : i < m := by omega
        simp [column, he, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.one_shiftLeft,
          Nat.testBit_and, hlt, hz, ih i hi']
    | true =>
      refine ⟨z + 2^m, by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      have hge : z + 2^m ≥ 2^m := by omega
      have hlt : ¬ z + 2^m < 2^m := by omega
      by_cases he : i = m
      · subst i
        simp [column, Nat.one_shiftLeft, Nat.testBit_shiftLeft, hge, hz, ha]
      · have hi' : i < m := by omega
        simp [column, he, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.one_shiftLeft,
          Nat.testBit_and, hge, hlt, hz, ih i hi']

/-- Table of directed wins on the first `n` indices, with no loops. -/
def edge (n i j : ℕ) : ℕ :=
  if i < j then column (triangle n) (triangle j + i)
  else if j < i then full (triangle n) ^^^ column (triangle n) (triangle i + j)
  else 0

theorem realize_edges {α : Type*} {V : Finset α} {G : α → α → Prop}
    (ht : Tournament V G) {n : ℕ} {f : ℕ → α} (hf : ∀ i < n, f i ∈ V)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    ∃ z, z < 2^(triangle n) ∧
      ∀ i < n, ∀ j < n, (edge n i j).testBit z = true ↔ G (f i) (f j) := by
  classical
  let a (p : ℕ) := decide (∃ i j, i < j ∧ triangle j + i = p ∧ G (f i) (f j))
  obtain ⟨z,hz,hbit⟩ := realize (triangle n) a
  have eval (i j : ℕ) (h : i < j) : a (triangle j + i) = true ↔ G (f i) (f j) := by
    simp only [a, decide_eq_true_eq]
    refine ⟨?_, fun hg => ⟨i,j,h,rfl,hg⟩⟩
    rintro ⟨u,v,hu,he,hg⟩
    obtain ⟨rfl,rfl⟩ := pair_unique h hu he.symm
    exact hg
  refine ⟨z,hz,?_⟩
  intro i hi j hj
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · simp [edge, h, hbit _ (pair_lt h hj), eval i j h]
  · simp [edge, ht.loopless (f i) (hf i hi)]
  · have hn : f i ≠ f j := fun he => by have := hinj i hi j hj he; omega
    rw [ht.pair (f i) (hf i hi) (f j) (hf j hj) hn]
    have h' : ¬i < j := by omega
    simp [edge, h', h, Nat.testBit_xor, hz, hbit _ (pair_lt h hi), ← eval j i h]

/-- Threshold for the number of true entries of a list of columns. -/
def atLeast (u : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => u
  | _+1, [] => 0
  | k+1, a :: l => atLeast u (k+1) l ||| (a &&& atLeast u k l)

theorem bit_atLeast {u z : ℕ} (hu : u.testBit z = true) (k : ℕ) (xs : List ℕ) :
    (atLeast u k xs).testBit z = true ↔
      k ≤ (xs.filter fun x => x.testBit z).length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [atLeast,hu]
  | cons a xs ih =>
    cases k with
    | zero => simp [atLeast,hu]
    | succ k =>
      rw [atLeast, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true, ih, ih, List.filter_cons]
      cases a.testBit z <;> simp
      omega

def allMask {β : Type*} (u : ℕ) (f : β → ℕ) (l : List β) : ℕ :=
  l.foldr (fun x r => f x &&& r) u

def anyMask {β : Type*} (f : β → ℕ) (l : List β) : ℕ :=
  l.foldr (fun x r => f x ||| r) 0

theorem bit_allMask {β : Type*} {u z : ℕ} (hu : u.testBit z = true)
    {f : β → ℕ} {l : List β} :
    (allMask u f l).testBit z = true ↔ ∀ x ∈ l, (f x).testBit z = true := by
  induction l with
  | nil => simpa [allMask] using hu
  | cons a l ih =>
    unfold allMask at *
    simp [Nat.testBit_and, ih]

theorem bit_anyMask {β : Type*} {z : ℕ} {f : β → ℕ} {l : List β} :
    (anyMask f l).testBit z = true ↔ ∃ x ∈ l, (f x).testBit z = true := by
  induction l with
  | nil => simp [anyMask]
  | cons a l ih =>
    unfold anyMask at *
    simp [Nat.testBit_or, ih]

end MajorityTournament.Repair
