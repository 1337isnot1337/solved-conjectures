module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Conjectures.MajorityRegular.ProfileGrid

/-!
# Polynomial evaluations and the uniqueness of base expansion
-/

@[expose] public section

/-!
A plane of coefficients is determined by one integer evaluation when
the sum of its coefficients is less than the radix. Each term below is
a homogeneous polynomial evaluated at (X,Y,1). The two mask families
give distinct binomial expansions.
-/

namespace RegularMajority.Paired.Counts.Encoding

def mask1 (d n X Y Z : ℕ) :=
  if d < 76-n then 0 else
    d.choose (76-n) * ((X+(Y+Z))^(76-d) * (Y+Z)^(n-(76-d)))
def mask2 (d n X Y Z : ℕ) :=
  if d < 76-n then 0 else
    d.choose (76-n) * 2^(76-n) * ((X+(Y+Z))^(76-d) * X^(n-(76-d)))
def hit (n X Y Z : ℕ) := if n = 76 then X^38 * (Y+Z)^38 else 0

def posView (n X Y : ℕ) : ℕ :=
  2*base*mask2 0 n X Y 1 +
  1000000 * (2 * (3244342683347 * mask1 1 n 1 X Y + 7323474333217 * mask1 4 n 1 X Y +
    2771782061090 * mask1 5 n 1 X Y) +
    5049349753166 * (mask1 12 n X Y 1 + mask1 12 n Y X 1) +
    1263297419430 * (mask2 11 n X Y 1 + mask2 11 n Y X 1) +
    11626650996027 * (mask2 12 n X Y 1 + mask2 12 n Y X 1) +
    3270921995137 * (mask2 14 n X Y 1 + mask2 14 n Y X 1))

def negView (n X Y : ℕ) : ℕ :=
  1026800 * (2 * (3244342683347 * mask1 0 n 1 X Y + 7323474333217 * mask1 3 n 1 X Y +
    2771782061090 * mask1 4 n 1 X Y) +
    5049349753166 * (mask1 11 n X Y 1 + mask1 11 n Y X 1)) +
  1050000 * (1263297419430 * (mask2 10 n X Y 1 + mask2 10 n Y X 1) +
    11626650996027 * (mask2 11 n X Y 1 + mask2 11 n Y X 1) +
    3270921995137 * (mask2 13 n X Y 1 + mask2 13 n Y X 1))

def inner (n X Y : ℕ) := if n ≤ 73 then read (level n) n X Y else 0
def edge (r a n X Y : ℕ) := if n+r = 76 then read (marks r a) n X Y * 1000000 * vol else 0

def available (n X Y : ℕ) := two * (posView n X Y +
    (X * inner (n-1) X Y + Y * inner (n-1) X Y + 1 * inner (n-1) X Y +
      X * (Y * (1 * inner (n-1-1-1) X Y))) +
    X * edge 1 0 (n-1) X Y + Y * edge 1 1 (n-1) X Y + 1 * edge 1 2 (n-1) X Y +
    X * edge 2 0 (n-1) X Y + Y * edge 2 0 (n-1) X Y +
    X * edge 2 1 (n-1) X Y + 1 * edge 2 1 (n-1) X Y +
    Y * edge 2 2 (n-1) X Y + 1 * edge 2 2 (n-1) X Y)

def required (n X Y : ℕ) := den * vol * (hit n X Y 1 + hit n Y X 1) +
  two * (negView n X Y +
    (X * (Y * inner (n-1-1) X Y) + X * (1 * inner (n-1-1) X Y) +
     Y * (1 * inner (n-1-1) X Y)) + inner n X Y +
    edge 1 0 n X Y + edge 1 1 n X Y + edge 1 2 n X Y +
    edge 2 0 n X Y + edge 2 1 n X Y + edge 2 2 n X Y +
    X * (Y * edge 2 0 (n-1-1) X Y) + X * (1 * edge 2 1 (n-1-1) X Y) +
    Y * (1 * edge 2 2 (n-1-1) X Y))

/- A high bit in each digit selects a candidate nonnegative correction.
The arithmetic checks validate the resulting witnesses directly. -/
def guardBit : ℕ := 2^255
def guardWord : ℕ := (x^77-1) / (y-1) * guardBit
def excess (s d : ℕ) :=
  let u := guardWord + s - d
  let g := u &&& guardWord
  (u - g) &&& (g / guardBit * (guardBit-1))
def surplus (n : ℕ) := if 74 ≤ n then excess (available n x y) (required n x y) else 0
def shortfall (n : ℕ) := if 74 ≤ n then required n x y + surplus n - available n x y else 0

def allowance (n : ℕ) := if n = 75 then 2 else if 74 ≤ n then 1 else 0
def test (n : ℕ) :=
  available n x y + read (shortfall n) n x y = required n x y + read (surplus n) n x y ∧
  available n 1 1 + read (shortfall n) n 1 1 < y ∧
  required n 1 1 + read (surplus n) n 1 1 < y ∧
  read (shortfall n) n 1 1 * 10^6 ≤ allowance n * two * vol * den
instance (n : ℕ) : Decidable (test n) := by unfold test; infer_instance

end RegularMajority.Paired.Counts.Encoding

/-! Uniqueness of a bounded bivariate evaluation on a triangular plane. -/
namespace RegularMajority.Paired.Counts.Encoding
open Finset
noncomputable section

def value (p : Cube) (n X Y Z : ℕ) :=
  ∑ i ∈ range (n+1), (∑ j ∈ range (n-i+1),
    p i j (n-i-j) * Z^(n-i-j) * Y^j) * X^i

lemma low (p : ℕ → ℕ) (r n : ℕ) :
    (∑ i ∈ range (n+1), p i * r^i) =
      p 0 + r * ∑ i ∈ range n, p (i+1) * r^i := by
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one,pow_succ']
  rw [add_comm]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

lemma bound (p : ℕ → ℕ) (r n : ℕ) (h : ∀ i < n, p i < r) :
    (∑ i ∈ range n, p i * r^i) < r^n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have a := h 0 (Nat.succ_pos n)
    have b := ih (fun i => p (i+1)) (fun i hi => h _ (by omega))
    rw [low, pow_succ']
    have e := Nat.mul_le_mul_left r (Nat.succ_le_of_lt b)
    rw [Nat.mul_succ] at e
    omega

lemma inject {r n : ℕ} {p q : ℕ → ℕ}
    (hp : ∀ i < n, p i < r) (hq : ∀ i < n, q i < r)
    (he : (∑ i ∈ range n, p i * r^i) = ∑ i ∈ range n, q i * r^i) :
    ∀ i < n, p i = q i := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    have a := hp 0 (Nat.succ_pos n)
    have b := hq 0 (Nat.succ_pos n)
    rw [low,low] at he
    have hr := congrArg (· % r) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at hr
    rw [hr] at he
    have tail := Nat.mul_left_cancel (show 0 < r by omega) (Nat.add_left_cancel he)
    intro i hi
    cases i with
    | zero => exact hr
    | succ t =>
      exact ih (p := fun i => p (i+1)) (q := fun i => q (i+1))
        (fun i h => hp _ (by omega)) (fun i h => hq _ (by omega)) tail t (by omega)

def row (p : Cube) (n i : ℕ) :=
  ∑ j ∈ range (n-i+1), p i j (n-i-j) * y^j

lemma cellSmall {p : Cube} {n : ℕ} (hp : value p n 1 1 1 < y)
    (i : ℕ) (hi : i < n+1) (j : ℕ) (hj : j < n-i+1) : p i j (n-i-j) < y := by
  simp only [value,one_pow,mul_one] at hp
  have h : (∑ j ∈ range (n-i+1), p i j (n-i-j)) < y :=
    lt_of_le_of_lt (single_le_sum (f := fun t => ∑ j ∈ range (n-t+1), p t j (n-t-j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)) hp
  exact lt_of_le_of_lt (single_le_sum (f := fun j => p i j (n-i-j))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) h

lemma rowSmall {p : Cube} {n : ℕ} (hn : n ≤ 76) (hp : value p n 1 1 1 < y)
    (i : ℕ) (hi : i < n+1) : row p n i < x := by
  have e := bound (fun j => p i j (n-i-j)) y (n-i+1) (cellSmall hp i hi)
  exact lt_of_lt_of_le e (Nat.pow_le_pow_right (show 0 < y by decide)
    (show n-i+1 ≤ 77 by omega))

lemma unique {p q : Cube} {n : ℕ} (hn : n ≤ 76)
    (hp : value p n 1 1 1 < y) (hq : value q n 1 1 1 < y)
    (he : value p n x y 1 = value q n x y 1) :
    ∀ i < n+1, ∀ j < n-i+1, p i j (n-i-j) = q i j (n-i-j) := by
  simp only [value,one_pow,mul_one] at he
  intro i hi
  have h := inject (rowSmall hn hp) (rowSmall hn hq) he i hi
  exact inject (cellSmall hp i hi) (cellSmall hq i hi) h

end
end RegularMajority.Paired.Counts.Encoding
