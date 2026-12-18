import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring

/-!
# A nonperiodic line in a finite planar subtraction game

Formalization of `results/planar-subtraction-games/PROOF.md`.

The board is `ℕ × ℕ`.  A move subtracts a fixed vector, provided both coordinates stay
nonnegative; the player with no move loses (normal play).  For the fifteen moves
`(h, 0)` with `h ∈ {6,7,8,12,20,28,29,33,38,41,49,57,63}` together with `(33,1)` and `(62,1)`
we prove

* `W (69 n + 55) y = (n.choose (y+1) % 2 == 1)` (`win_binomial`);
* on the line `x = 138 y + 124` the player to move wins iff `y + 1` is a power of two
  (`win_line_iff_pow_two`);
* the outcome along that line is not eventually periodic (`line_not_eventually_periodic`),
  which gives the existential assertion of Larsson–Saha–Yokoo's Conjecture 57
  (`larsson_saha_yokoo_conjecture57`);
* neither the losing set nor the winning set is semilinear, with Mathlib's `IsSemilinearSet`
  (`losing_set_not_semilinear`, `winning_set_not_semilinear`), refuting Gurvich–Vyalyi's
  Conjecture 2 (`gurvich_vyalyi_conjecture2_false`).
-/

namespace PlanarSubtractionGame

/-! ## The general game -/

/-- Normal-play outcome of the subtraction game on `ℕ × ℕ` with move list `S`:
`gameWin S x y = true` iff the player to move from `(x, y)` wins.  A move `m ∈ S` is legal at
`(x, y)` when `m.1 ≤ x` and `m.2 ≤ y` (the result stays in `ℕ × ℕ`); the zero vector is never
counted as a move (it would make the game non-terminating). -/
def gameWin (S : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | x, y => S.any fun m =>
      if _h : 0 < m.1 + m.2 ∧ m.1 ≤ x ∧ m.2 ≤ y then !(gameWin S (x - m.1) (y - m.2)) else false
termination_by x y => x + y
decreasing_by omega

/-- The defining recursion of normal play: a position wins iff some legal move leads to a
losing position. -/
theorem gameWin_eq_true_iff (S : List (ℕ × ℕ)) (x y : ℕ) :
    gameWin S x y = true ↔ ∃ m ∈ S, 0 < m.1 + m.2 ∧ m.1 ≤ x ∧ m.2 ≤ y ∧
      gameWin S (x - m.1) (y - m.2) = false := by
  rw [gameWin, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, h⟩
    split_ifs at h with hc
    exact ⟨m, hm, hc.1, hc.2.1, hc.2.2, by simpa using h⟩
  · rintro ⟨m, hm, h0, hx, hy, hw⟩
    exact ⟨m, hm, by rw [dite_eq_left ⟨h0, hx, hy⟩]; simp [hw]⟩

/-- Uniqueness: any Boolean function satisfying the normal-play recursion is `gameWin S`. -/
theorem eq_gameWin_of_spec (S : List (ℕ × ℕ)) (f : ℕ → ℕ → Bool)
    (hf : ∀ x y, f x y = true ↔ ∃ m ∈ S, 0 < m.1 + m.2 ∧ m.1 ≤ x ∧ m.2 ≤ y ∧
      f (x - m.1) (y - m.2) = false) :
    ∀ x y, f x y = gameWin S x y := by
  suffices h : ∀ k x y, x + y < k → f x y = gameWin S x y from
    fun x y => h _ x y (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro x y h; omega
  | succ k ih =>
    intro x y hxy
    apply Bool.eq_iff_iff.2
    rw [hf, gameWin_eq_true_iff]
    constructor
    · rintro ⟨m, hm, h0, hx, hy, hw⟩
      exact ⟨m, hm, h0, hx, hy, by rw [← ih _ _ (by omega)]; exact hw⟩
    · rintro ⟨m, hm, h0, hx, hy, hw⟩
      exact ⟨m, hm, h0, hx, hy, by rw [ih _ _ (by omega)]; exact hw⟩

/-! ## The specific fifteen-move game -/

/-- The thirteen horizontal move lengths `H`. -/
def horizontal : List ℕ := [6, 7, 8, 12, 20, 28, 29, 33, 38, 41, 49, 57, 63]

/-- The fifteen moves: `(h, 0)` for `h ∈ H`, and `(33, 1)`, `(62, 1)`. -/
def moves : List (ℕ × ℕ) := horizontal.map (fun h => (h, 0)) ++ [(33, 1), (62, 1)]

/-- Outcome of the fifteen-move game (`true` = the player to move wins). -/
def W : ℕ → ℕ → Bool := gameWin moves

theorem moves_eq : moves = [(6, 0), (7, 0), (8, 0), (12, 0), (20, 0), (28, 0), (29, 0), (33, 0),
    (38, 0), (41, 0), (49, 0), (57, 0), (63, 0), (33, 1), (62, 1)] := rfl

theorem moves_ne_zero : ∀ m ∈ moves, m ≠ (0, 0) := by decide

theorem moves_bounds : ∀ m ∈ moves, 6 ≤ m.1 ∧ m.1 ≤ 63 ∧ m.2 ≤ 1 := by decide

/-! ## The explicit solution -/

/-- Fixed losing residues `C = {0,1,2,3,4,5,18}`. -/
def isC (r : ℕ) : Bool := decide (r ≤ 5) || r == 18

/-- The four table residues `19, 27, 48, 55`. -/
def special (r : ℕ) : Bool := r == 19 || r == 27 || r == 48 || r == 55

/-- Value at residue `r` given the two preceding-block bits `a = B(n-1,y)`, `b = B(n-1,y-1)`
(the NAND table of the proof). -/
def Fr (r : ℕ) (a b : Bool) : Bool :=
  if r = 19 then !(a && b)
  else if r = 27 then !(!(a && b) && a)
  else if r = 48 then !(!(a && b) && b)
  else if r = 55 then xor a b
  else !(isC r)

/-- Preceding-block bit at height `y` (neutral value `true` in the first block). -/
def u (n y : ℕ) : Bool := if n = 0 then true else ((n - 1).choose (y + 1) % 2 == 1)

/-- Preceding-block bit at height `y - 1` (neutral value `true` in the first block or at
height `0`). -/
def v (n y : ℕ) : Bool := if n = 0 then true else ((n - 1).choose y % 2 == 1)

/-- The claimed outcome function. -/
def F (x y : ℕ) : Bool := Fr (x % 69) (u (x / 69) y) (v (x / 69) y)

theorem F_eq {n r : ℕ} (hr : r < 69) (y : ℕ) : F (69 * n + r) y = Fr r (u n y) (v n y) := by
  unfold F
  rw [show (69 * n + r) % 69 = r by omega, show (69 * n + r) / 69 = n by omega]

theorem Fr_nonspecial {r : ℕ} (h : special r = false) (a b a' b' : Bool) :
    Fr r a b = Fr r a' b' := by
  simp only [special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp [Fr, h1, h2, h3, h4]

theorem xor_mod_two (p q : ℕ) : xor (p % 2 == 1) (q % 2 == 1) = ((p + q) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one q with h' | h' <;>
    simp [h, h', Nat.add_mod]

/-- Pascal's rule modulo two in terms of the preceding-block bits. -/
theorem xor_uv (n y : ℕ) : xor (u n y) (v n y) = (n.choose (y + 1) % 2 == 1) := by
  rcases n with _ | k
  · simp [u, v]
  · simp only [u, v, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [xor_mod_two, Nat.choose_succ_succ, Nat.add_comm]

/-! ## The finite residue check -/

/-- Abstract value of the destination of move `m` from residue `r`, in terms of the current
bits `a, b`; `none` flags a destination the table does not handle. -/
def destA (r : ℕ) (a b : Bool) (m : ℕ × ℕ) : Option Bool :=
  if m.1 ≤ r then
    if m.2 = 0 then some (Fr (r - m.1) a b)
    else if special (r - m.1) then none else some (Fr (r - m.1) a b)
  else
    if r + 69 - m.1 = 55 then some (if m.2 = 0 then a else b)
    else if special (r + 69 - m.1) then none else some (Fr (r + 69 - m.1) a b)

/-- Abstract legality: `N0` means first block, `Y0` means height zero. -/
def legalA (r : ℕ) (N0 Y0 : Bool) (m : ℕ × ℕ) : Bool :=
  (decide (m.1 ≤ r) || !N0) && (decide (m.2 = 0) || !Y0)

def optNot : Option Bool → Bool
  | some b => !b
  | none => false

/-- One row of the finite calculation: residue `r`, current bits `a, b`, flags `N0` (first
block) and `Y0` (height zero).  The value `Fr r a b` must equal the disjunction over the legal
moves with a determined destination of "the destination loses", and when `Fr r a b = false`
every legal destination must be determined. -/
def RowOK (r : ℕ) (a b N0 Y0 : Bool) : Prop :=
  (N0 = true → a = true ∧ b = true) → (Y0 = true → b = true) →
    Fr r a b = moves.any (fun m => legalA r N0 Y0 m && optNot (destA r a b m)) ∧
    (Fr r a b = false → ∀ m ∈ moves, legalA r N0 Y0 m = true → destA r a b m ≠ none)

instance (r : ℕ) (a b N0 Y0 : Bool) : Decidable (RowOK r a b N0 Y0) := by
  unfold RowOK; infer_instance

/-- The finite calculation of the proof: all `69` residues, all bit patterns, all `15` moves. -/
theorem residue_check : ∀ r < 69, ∀ a b N0 Y0 : Bool, RowOK r a b N0 Y0 := by
  decide

theorem destA_eq {n r y : ℕ} (hr : r < 69) {m : ℕ × ℕ} (hmb : 6 ≤ m.1 ∧ m.1 ≤ 63 ∧ m.2 ≤ 1)
    (hx : m.1 ≤ 69 * n + r) (hy : m.2 ≤ y) (hne : destA r (u n y) (v n y) m ≠ none) :
    destA r (u n y) (v n y) m = some (F (69 * n + r - m.1) (y - m.2)) := by
  unfold destA at hne ⊢
  by_cases h1 : m.1 ≤ r
  · rw [ite_eq_left h1] at hne ⊢
    rw [show 69 * n + r - m.1 = 69 * n + (r - m.1) by omega, F_eq (by omega)]
    by_cases h2 : m.2 = 0
    · rw [ite_eq_left h2, h2, Nat.sub_zero]
    · rw [ite_eq_right h2] at hne ⊢
      cases hs : special (r - m.1)
      · rw [ite_eq_right (by simp)]
        rw [Fr_nonspecial hs (u n y) (v n y) (u n (y - m.2)) (v n (y - m.2))]
      · simp [hs] at hne
  · rw [ite_eq_right h1] at hne ⊢
    have hn : 1 ≤ n := by omega
    rw [show 69 * n + r - m.1 = 69 * (n - 1) + (r + 69 - m.1) by omega, F_eq (by omega)]
    by_cases h3 : r + 69 - m.1 = 55
    · rw [ite_eq_left h3, h3]
      have hF : Fr 55 (u (n - 1) (y - m.2)) (v (n - 1) (y - m.2)) =
          xor (u (n - 1) (y - m.2)) (v (n - 1) (y - m.2)) := by simp [Fr]
      rw [hF, xor_uv]
      have hn0 : n ≠ 0 := by omega
      by_cases h2 : m.2 = 0
      · rw [ite_eq_left h2, h2, Nat.sub_zero]; simp [u, hn0]
      · rw [ite_eq_right h2]
        have : m.2 = 1 := by omega
        rw [this, show y - 1 + 1 = y by omega]; simp [v, hn0]
    · rw [ite_eq_right h3] at hne ⊢
      cases hs : special (r + 69 - m.1)
      · rw [ite_eq_right (by simp)]
        rw [Fr_nonspecial hs (u n y) (v n y) (u (n - 1) (y - m.2)) (v (n - 1) (y - m.2))]
      · simp [hs] at hne

/-- The explicit function satisfies the normal-play recursion of the fifteen-move game. -/
theorem F_spec (x y : ℕ) : F x y = true ↔ ∃ m ∈ moves, 0 < m.1 + m.2 ∧ m.1 ≤ x ∧ m.2 ≤ y ∧
    F (x - m.1) (y - m.2) = false := by
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 69 ∧ x = 69 * n + r :=
    ⟨x / 69, x % 69, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod x 69).symm⟩
  have hN : (n == 0) = true → u n y = true ∧ v n y = true := by
    intro h; simp at h; simp [u, v, h]
  have hY : (y == 0) = true → v n y = true := by
    intro h; simp at h; subst h; simp [v]
  obtain ⟨h1, h2⟩ := residue_check r hr (u n y) (v n y) (n == 0) (y == 0) hN hY
  have hlegal : ∀ m ∈ moves,
      (legalA r (n == 0) (y == 0) m = true ↔ m.1 ≤ 69 * n + r ∧ m.2 ≤ y) := by
    intro m hm
    have hmb := moves_bounds m hm
    simp only [legalA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    omega
  rw [F_eq hr]
  constructor
  · intro hT
    rw [h1, List.any_eq_true] at hT
    obtain ⟨m, hm, hmT⟩ := hT
    rw [Bool.and_eq_true] at hmT
    obtain ⟨hl, hd⟩ := hmT
    have hmb := moves_bounds m hm
    obtain ⟨hx, hy⟩ := (hlegal m hm).1 hl
    have hne : destA r (u n y) (v n y) m ≠ none := by
      intro h0; rw [h0] at hd; simp [optNot] at hd
    refine ⟨m, hm, by omega, hx, hy, ?_⟩
    rw [destA_eq hr hmb hx hy hne] at hd
    simpa [optNot] using hd
  · rintro ⟨m, hm, -, hx, hy, hF⟩
    by_contra hT
    rw [Bool.not_eq_true] at hT
    have hmb := moves_bounds m hm
    have hl := (hlegal m hm).2 ⟨hx, hy⟩
    have hne := h2 hT m hm hl
    have hany : moves.any (fun m => legalA r (n == 0) (y == 0) m &&
        optNot (destA r (u n y) (v n y) m)) = true := by
      rw [List.any_eq_true]
      refine ⟨m, hm, ?_⟩
      rw [destA_eq hr hmb hx hy hne, hl]
      simp [optNot, hF]
    rw [← h1, hT] at hany
    exact absurd hany (by simp)

theorem W_eq_F (x y : ℕ) : W x y = F x y :=
  (eq_gameWin_of_spec moves F F_spec x y).symm

/-! ## Main theorem -/

/-- **Main theorem.** `W(69 n + 55, y) ≡ binom(n, y+1) (mod 2)` for all `n, y`. -/
theorem win_binomial (n y : ℕ) : W (69 * n + 55) y = (n.choose (y + 1) % 2 == 1) := by
  rw [W_eq_F, F_eq (by norm_num)]
  have : Fr 55 (u n y) (v n y) = xor (u n y) (v n y) := by simp [Fr]
  rw [this, xor_uv]

/-! ## Parity of `binom(2m-1, m)` -/

theorem choose_add_two (n k : ℕ) :
    (n + 2).choose (k + 2) = n.choose (k + 2) + 2 * n.choose (k + 1) + n.choose k := by
  rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ' n (k + 1)]
  ring

theorem choose_two_mul (a : ℕ) : ∀ b,
    (2 * a).choose (2 * b) % 2 = a.choose b % 2 ∧ (2 * a).choose (2 * b + 1) % 2 = 0 := by
  induction a with
  | zero =>
    intro b
    rcases b with _ | b
    · simp
    · simp [Nat.mul_succ]
  | succ a ih =>
    intro b
    rw [show 2 * (a + 1) = 2 * a + 2 by ring]
    constructor
    · rcases b with _ | b
      · simp
      · have e1 : (2 * a + 2).choose (2 * b + 2) = (2 * a).choose (2 * b + 2) +
            2 * (2 * a).choose (2 * b + 1) + (2 * a).choose (2 * b) := choose_add_two _ _
        have e2 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
          Nat.choose_succ_succ' a b
        have h1 : (2 * a).choose (2 * b + 2) % 2 = a.choose (b + 1) % 2 := by
          have := (ih (b + 1)).1
          rwa [show 2 * (b + 1) = 2 * b + 2 by ring] at this
        have h2 := (ih b).1
        have h3 := (ih b).2
        rw [show 2 * (b + 1) = 2 * b + 2 by ring, e1, e2]
        omega
    · rcases b with _ | b
      · simp only [Nat.mul_zero, Nat.zero_add, Nat.choose_one_right]
        omega
      · have e1 := choose_add_two (2 * a) (2 * b + 1)
        rw [show 2 * b + 1 + 2 = 2 * b + 3 by ring, show 2 * b + 1 + 1 = 2 * b + 2 by ring]
          at e1
        have h1 : (2 * a).choose (2 * b + 3) % 2 = 0 := by
          have := (ih (b + 1)).2
          rwa [show 2 * (b + 1) + 1 = 2 * b + 3 by ring] at this
        have h2 := (ih b).2
        rw [show 2 * (b + 1) + 1 = 2 * b + 3 by ring, e1]
        omega

theorem choose_odd_even (a b : ℕ) :
    (2 * a + 1).choose (2 * b + 2) % 2 = a.choose (b + 1) % 2 := by
  have e : (2 * a + 1).choose (2 * b + 2) = (2 * a).choose (2 * b + 1) +
      (2 * a).choose (2 * b + 2) := Nat.choose_succ_succ' _ _
  have h1 := (choose_two_mul a b).2
  have h2 := (choose_two_mul a (b + 1)).1
  rw [show 2 * (b + 1) = 2 * b + 2 by ring] at h2
  rw [e]
  omega

theorem choose_odd_odd (a b : ℕ) :
    (2 * a + 1).choose (2 * b + 1) % 2 = a.choose b % 2 := by
  have e : (2 * a + 1).choose (2 * b + 1) = (2 * a).choose (2 * b) +
      (2 * a).choose (2 * b + 1) := Nat.choose_succ_succ' _ _
  have h1 := (choose_two_mul a b).1
  have h2 := (choose_two_mul a b).2
  rw [e]
  omega

theorem exists_two_mul_eq_pow_iff (b : ℕ) :
    (∃ k, 2 * b = 2 ^ k) ↔ ∃ k, b = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [pow_succ, hk]; ring⟩

theorem not_exists_odd_eq_pow (b : ℕ) (hb : 1 ≤ b) : ¬ ∃ k, 2 * b + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk; omega
  · rw [pow_succ] at hk; omega

/-- `binom(2m-1, m)` is odd exactly when `m` is a power of two (`m ≥ 1`). -/
theorem choose_two_mul_sub_one_odd_iff : ∀ m, 1 ≤ m →
    ((2 * m - 1).choose m % 2 = 1 ↔ ∃ k, m = 2 ^ k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' m
    · -- m = 2b, b ≥ 1, write b = c + 1
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      subst hb
      rw [show 2 * (2 * (c + 1)) - 1 = 2 * (2 * c + 1) + 1 by omega,
        show 2 * (c + 1) = 2 * c + 2 by ring, choose_odd_even,
        show (2 * c + 2) = 2 * (c + 1) by ring, exists_two_mul_eq_pow_iff]
      have := ih (c + 1) (by omega) (by omega)
      rwa [show 2 * (c + 1) - 1 = 2 * c + 1 by omega] at this
    · subst hb
      rcases b with _ | c
      · simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.add_one_sub_one,
          Nat.choose_self]
        exact ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩
      · rw [show 2 * (2 * (c + 1) + 1) - 1 = 2 * (2 * (c + 1)) + 1 by omega, choose_odd_odd,
          ← Nat.centralBinom_eq_two_mul_choose]
        have h2 := Nat.two_dvd_centralBinom_of_one_le (n := c + 1) (by omega)
        have h3 := not_exists_odd_eq_pow (c + 1) (by omega)
        constructor
        · intro h; omega
        · intro h; exact absurd h h3

/-! ## The line `x = 138 y + 124` -/

/-- **Power-of-two corollary.** On the line `x = 138 y + 124` the player to move wins iff
`y + 1` is a power of two. -/
theorem win_line_iff_pow_two (y : ℕ) :
    W (138 * y + 124) y = true ↔ ∃ k, y + 1 = 2 ^ k := by
  rw [show 138 * y + 124 = 69 * (2 * y + 1) + 55 by ring, win_binomial, beq_iff_eq]
  have := choose_two_mul_sub_one_odd_iff (y + 1) (by omega)
  rwa [show 2 * (y + 1) - 1 = 2 * y + 1 by omega] at this

/-- The set `{i | i + 1 is a power of two}` is not ultimately periodic. -/
theorem pow_two_pred_not_ultimately_periodic :
    ¬ ∃ k, ∃ p > 0, ∀ x ≥ k, ((∃ j, x + 1 = 2 ^ j) ↔ (∃ j, x + p + 1 = 2 ^ j)) := by
  rintro ⟨k, p, hp, h⟩
  have he : k + p < 2 ^ (k + p) := Nat.lt_two_pow_self
  have hx := (h (2 ^ (k + p) - 1) (by omega)).1 ⟨k + p, by omega⟩
  obtain ⟨j, hj⟩ := hx
  rcases Nat.lt_or_ge (k + p) j with hlt | hge
  · have : 2 ^ (k + p + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this
    omega
  · have : 2 ^ j ≤ 2 ^ (k + p) := Nat.pow_le_pow_right (by norm_num) hge
    omega

/-- **Nonperiodicity along the line.**  The lattice points of the line `x = 138 y + 124` are
the points `(138 i + 124, i)`; a horizontal translation preserving them and the line moves
`i` to `i + s` with `s > 0` (horizontal shift `138 s`).  No such translation is an eventual
period of the outcome. -/
theorem line_not_eventually_periodic :
    ¬ ∃ s > 0, ∃ N, ∀ i ≥ N, W (138 * (i + s) + 124) (i + s) = W (138 * i + 124) i := by
  rintro ⟨s, hs, N, h⟩
  refine pow_two_pred_not_ultimately_periodic ⟨N, s, hs, fun x hx => ?_⟩
  rw [← win_line_iff_pow_two, ← win_line_iff_pow_two, h x hx]

/-- The same statement for the losing set (`P`-positions) along the line. -/
theorem losing_line_not_eventually_periodic :
    ¬ ∃ s > 0, ∃ N, ∀ i ≥ N,
      (W (138 * (i + s) + 124) (i + s) = false ↔ W (138 * i + 124) i = false) := by
  rintro ⟨s, hs, N, h⟩
  refine line_not_eventually_periodic ⟨s, hs, N, fun i hi => ?_⟩
  have := h i hi
  cases h1 : W (138 * (i + s) + 124) (i + s) <;> cases h2 : W (138 * i + 124) i <;>
    simp_all

/-! ## Non-semilinearity -/

/-- The affine map `(i, j) ↦ (138 i + 124 j, i)` as an additive monoid homomorphism. -/
def lineHom : ℕ × ℕ →+ ℕ × ℕ where
  toFun p := (138 * p.1 + 124 * p.2, p.1)
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · simp

/-- The trace of a semilinear subset of `ℕ²` on the line `x = 138 y + 124` is a semilinear
subset of `ℕ`. -/
theorem line_trace {S : Set (ℕ × ℕ)} (hS : IsSemilinearSet S) :
    IsSemilinearSet {i : ℕ | (138 * i + 124, i) ∈ S} := by
  have h1 := hS.preimage lineHom
  have h2 := (IsSemilinearSet.singleton (1 : ℕ)).preimage (AddMonoidHom.snd ℕ ℕ)
  have h3 := (h1.inter h2).image (AddMonoidHom.fst ℕ ℕ)
  convert h3 using 1
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, AddMonoidHom.coe_snd, AddMonoidHom.coe_fst]
  constructor
  · intro h
    exact ⟨(i, 1), ⟨by simpa [lineHom] using h, rfl⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨h, hb⟩, rfl⟩
    simp only at hb
    subst hb
    simpa [lineHom] using h

/-- **Non-semilinearity of the losing set.** -/
theorem losing_set_not_semilinear : ¬ IsSemilinearSet {p : ℕ × ℕ | W p.1 p.2 = false} := by
  intro hS
  have := Nat.isSemilinearSet_iff_ultimately_periodic.1 (line_trace hS)
  obtain ⟨k, p, hp, h⟩ := this
  refine pow_two_pred_not_ultimately_periodic ⟨k, p, hp, fun x hx => ?_⟩
  have := h x hx
  simp only [Set.mem_ofPred_eq] at this
  rw [← win_line_iff_pow_two, ← win_line_iff_pow_two]
  cases h1 : W (138 * x + 124) x <;> cases h2 : W (138 * (x + p) + 124) (x + p) <;>
    simp_all

/-- **Non-semilinearity of the winning set.** -/
theorem winning_set_not_semilinear : ¬ IsSemilinearSet {p : ℕ × ℕ | W p.1 p.2 = true} := by
  intro hS
  have := Nat.isSemilinearSet_iff_ultimately_periodic.1 (line_trace hS)
  obtain ⟨k, p, hp, h⟩ := this
  refine pow_two_pred_not_ultimately_periodic ⟨k, p, hp, fun x hx => ?_⟩
  have := h x hx
  simp only [Set.mem_ofPred_eq] at this
  rw [← win_line_iff_pow_two, ← win_line_iff_pow_two]
  exact this

/-! ## The two conjectures -/

/-- **Larsson–Saha–Yokoo, Conjecture 57 (existential assertion).**  Some finite subtraction
game on `ℕ²` with nonzero nonnegative moves has a line of positive rational slope (here
`x = 138 y + 124`) along whose lattice points the outcome is not eventually periodic. -/
theorem larsson_saha_yokoo_conjecture57 :
    ∃ S : List (ℕ × ℕ), (∀ m ∈ S, m ≠ (0, 0)) ∧
      ¬ ∃ s > 0, ∃ N, ∀ i ≥ N,
        gameWin S (138 * (i + s) + 124) (i + s) = gameWin S (138 * i + 124) i :=
  ⟨moves, moves_ne_zero, line_not_eventually_periodic⟩

/-- **Gurvich–Vyalyi, Conjecture 2, is false.**  It is not true that every finite subtraction
game with nonzero nonnegative difference vectors has a semilinear set of losing positions. -/
theorem gurvich_vyalyi_conjecture2_false :
    ¬ ∀ S : List (ℕ × ℕ), (∀ m ∈ S, m ≠ (0, 0)) →
      IsSemilinearSet {p : ℕ × ℕ | gameWin S p.1 p.2 = false} :=
  fun h => losing_set_not_semilinear (h moves moves_ne_zero)

end PlanarSubtractionGame

#print axioms PlanarSubtractionGame.win_binomial
#print axioms PlanarSubtractionGame.win_line_iff_pow_two
#print axioms PlanarSubtractionGame.line_not_eventually_periodic
#print axioms PlanarSubtractionGame.losing_set_not_semilinear
#print axioms PlanarSubtractionGame.winning_set_not_semilinear
#print axioms PlanarSubtractionGame.larsson_saha_yokoo_conjecture57
#print axioms PlanarSubtractionGame.gurvich_vyalyi_conjecture2_false
