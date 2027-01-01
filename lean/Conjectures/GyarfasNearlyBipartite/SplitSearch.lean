import Conjectures.GyarfasNearlyBipartite.SplitClauses
import Mathlib.Tactic.Ring

/-!
# The exhaustive search over split configurations

The ports are processed in the order of `portAt`. A partial assignment of codes is stored as a
number with the bit `32 p + v` set when the port at position `p` has the code `v`.
-/

namespace GyarfasNearlyBipartite

/-- The seven remaining assignments, as lists of codes by port. -/
def splitSolutions : List (List ℕ) :=
  [[2, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], [2, 0, 1, 1, 1, 1, 1, 0, 17, 0, 0],
   [2, 1, 0, 0, 1, 1, 0, 1, 1, 9, 0], [4, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0],
   [4, 1, 1, 0, 0, 1, 0, 0, 1, 1, 9], [4, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0],
   [4, 1, 1, 0, 1, 1, 0, 0, 1, 17, 0]]

/-- The codes `f` at the first `n` positions as a number. -/
def packed (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packed f n ||| 2 ^ (32 * n + f n)

/-- The packed form of a list of codes by port. -/
def packedList (l : List ℕ) : ℕ := packed (fun p => l.getD (portAt p) 0) 11

/-- The packed forms of the solutions. -/
def packedSolutions : List ℕ := 
  [0x200000001000000020000000200000001000000020000000100000001000000020000000100000004,
   0x200000001000000020000000200000001000000020000000100020000000000020000000100000004,
   0x100000200000000010000000200000001000000020000000200000002000000010000000200000004,
   0x100000002000000010000000100000001000000020000000100000002000000020000000200000010,
   0x100000002000000010000000100000200000000020000000100000002000000020000000200000010,
   0x100000002000000010000000200000001000000020000000100000002000000020000000200000010,
   0x100020000000000010000000200000001000000020000000100000002000000020000000200000010]

theorem packedSolutions_eq : packedSolutions = splitSolutions.map packedList := by decide +kernel

/-- The codes allowed by the constraints of a level. -/
def allowed (A : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  List.rec (2 ^ 32 - 1) (fun e _ ih =>
    bif Nat.beq (Nat.land A e.1) 0 then Nat.land ih (Nat.xor (2 ^ 32 - 1) e.2) else ih) L

/-- Apply `f` to all numbers below `n` that are bits of `m`. -/
def forBits (m : ℕ) (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun v ih => (bif m.testBit v then f v else true) && ih) n

/-- The search through the remaining levels, starting at position `p`. -/
def splitWalk (L : List (List (ℕ × ℕ))) : ℕ → ℕ → Bool :=
  List.rec (fun _ A => packedSolutions.any fun S => Nat.beq S A)
    (fun C _ ih p A => forBits (allowed A C) (fun v => ih (p + 1) (A ||| 2 ^ (32 * p + v))) 32) L

theorem forBits_sound (m : ℕ) (f : ℕ → Bool) : ∀ n, forBits m f n = true →
    ∀ v < n, m.testBit v = true → f v = true := by
  intro n
  induction n with
  | zero => intro _ v hv; omega
  | succ n ih =>
    intro h v hv hm
    have h : ((bif m.testBit n then f n else true) && forBits m f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h' | rfl
    · exact ih h.2 v h' hm
    · simpa [hm] using h.1

theorem allowed_sound (A v : ℕ) (hv : v < 32) : ∀ L : List (ℕ × ℕ),
    (∀ e ∈ L, A &&& e.1 = 0 → e.2.testBit v = false) → (allowed A L).testBit v = true := by
  have hfull : (2 ^ 32 - 1 : ℕ).testBit v = true := by rw [Nat.testBit_two_pow_sub_one]; simpa
  intro L
  induction L with
  | nil => intro _; exact hfull
  | cons e L ih =>
    intro h
    change (bif Nat.beq (A &&& e.1) 0 then allowed A L &&& ((2 ^ 32 - 1) ^^^ e.2)
      else allowed A L).testBit v = true
    have h1 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    cases hb : Nat.beq (A &&& e.1) 0 with
    | false => exact h1
    | true =>
      have h2 := h e (List.mem_cons_self ..) (Nat.beq_eq.mp hb)
      rw [Bool.cond_true, Nat.testBit_and, h1, Nat.testBit_xor, hfull, h2]
      rfl

theorem splitWalk_sound (f : ℕ → ℕ) (hf : ∀ n, f n < 32) : ∀ (L : List (List (ℕ × ℕ))) (p : ℕ),
    (∀ i < L.length, ∀ e ∈ L.getD i [], packed f (p + i) &&& e.1 = 0 →
      e.2.testBit (f (p + i)) = false) →
    splitWalk L p (packed f p) = true → packed f (p + L.length) ∈ packedSolutions := by
  intro L
  induction L with
  | nil =>
    intro p _ h
    have h : (packedSolutions.any fun S => Nat.beq S (packed f p)) = true := h
    rw [List.any_eq_true] at h
    obtain ⟨S, hS, h⟩ := h
    rw [Nat.beq_eq] at h
    exact h ▸ hS
  | cons C L ih =>
    intro p hc h
    have h : forBits (allowed (packed f p) C)
      (fun v => splitWalk L (p + 1) (packed f p ||| 2 ^ (32 * p + v))) 32 = true := h
    have h1 := forBits_sound _ _ _ h (f p) (hf p)
      (allowed_sound _ _ (hf p) C (by simpa using hc 0 (by simp)))
    have := ih (p + 1) (fun i hi e he => by
      have := hc (i + 1) (by simpa using hi) e (by simpa using he)
      rwa [show p + (i + 1) = p + 1 + i by ring] at this) h1
    rwa [show p + 1 + L.length = p + (L.length + 1) by ring] at this

theorem testBit_packed (f : ℕ → ℕ) (hf : ∀ n, f n < 32) : ∀ n p v, v < 32 →
    (packed f n).testBit (32 * p + v) = (decide (p < n) && decide (f p = v)) := by
  intro n
  induction n with
  | zero => intro p v _; simp [packed]
  | succ n ih =>
    intro p v hv
    have hfn := hf n
    rw [packed, Nat.testBit_or, ih p v hv, Nat.testBit_two_pow]
    by_cases hp : p = n
    · subst hp
      simp
    · have h1 : ¬(32 * n + f n = 32 * p + v) := by omega
      have h2 : (p < n + 1) = (p < n) := propext (by omega)
      simp only [h1, decide_false, Bool.or_false, h2]

theorem packed_injective {f g : ℕ → ℕ} (hf : ∀ n, f n < 32) (hg : ∀ n, g n < 32) {n : ℕ}
    (h : packed f n = packed g n) : ∀ p < n, f p = g p := by
  intro p hp
  have h1 := testBit_packed f hf n p (f p) (hf p)
  have h2 := testBit_packed g hg n p (f p) (hf p)
  rw [h, h2] at h1
  simpa [hp, eq_comm] using h1

theorem earlierPart_testBit (f : ℕ → ℕ) (hf : ∀ n, f n < 32) (n : ℕ) : ∀ C : Clause,
    (∀ e ∈ C, position e.1 ≤ n) → packed f n &&& earlierPart n C = 0 →
    ∀ e ∈ C, position e.1 < n → e.2.testBit (f (position e.1)) = true := by
  intro C
  induction C with
  | nil => intro _ _ e he; simp at he
  | cons a C ih =>
    intro hpos h e he hlt
    have h : packed f n &&& ((bif Nat.beq (position a.1) n then 0
      else (2 ^ 32 - 1 ^^^ a.2) <<< (32 * position a.1)) ||| earlierPart n C) = 0 := h
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at h
    rcases List.mem_cons.1 he with rfl | he
    · have hne : Nat.beq (position e.1) n = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; omega
      have h1 := h.1
      rw [hne, Bool.cond_false] at h1
      have h2 := congrArg (Nat.testBit · (32 * position e.1 + f (position e.1))) h1
      simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft,
        testBit_packed f hf n _ _ (hf _), hlt, decide_true, Bool.true_and, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, Nat.add_sub_cancel_left, hf] at h2
      simpa using h2
    · exact ih (fun e he => hpos e (List.mem_cons_of_mem _ he)) h.2 e he hlt

theorem lastPart_eq (n : ℕ) : ∀ C : Clause, (C.filter fun e => Nat.beq (position e.1) n).length = 1 →
    ∀ e ∈ C, position e.1 = n → lastPart n C = e.2 := by
  intro C
  induction C with
  | nil => intro h; simp at h
  | cons a C ih =>
    intro h e he hn
    change (bif Nat.beq (position a.1) n then a.2 else lastPart n C) = e.2
    by_cases ha : position a.1 = n
    · have hb : Nat.beq (position a.1) n = true := Nat.beq_eq.mpr ha
      rw [List.filter_cons, ite_eq_left hb, List.length_cons] at h
      have h0 : C.filter (fun e => Nat.beq (position e.1) n) = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      rcases List.mem_cons.1 he with rfl | he
      · rw [hb, Bool.cond_true]
      · rw [List.filter_eq_nil_iff] at h0
        exact absurd (Nat.beq_eq.mpr hn) (h0 e he)
    · have hb : Nat.beq (position a.1) n = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact ha
      rw [List.filter_cons, ite_eq_right (by rw [hb]; simp)] at h
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd hn ha
      · rw [hb, Bool.cond_false]; exact ih h e he hn

theorem portAt_position : ∀ i < 11, portAt (position i) = i := by decide

theorem position_portAt : ∀ n < 11, position (portAt n) = n ∧ portAt n < 11 := by decide

theorem splitLevels_length : splitLevels.length = 11 := by decide +kernel

end GyarfasNearlyBipartite
