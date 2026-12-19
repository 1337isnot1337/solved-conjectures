module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsRawCarry.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsRead
public import Conjectures.Erdos66DigitsJoin

/-! Exact carry propagation through the initial index block, buffer,
and thirty-two raw coordinates. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

namespace Raw

def digit (x d r : ℕ) := x/d%r

theorem carry_one (x y : ℕ) : carry x y 1 = false := by simp [carry, Nat.mod_one]

theorem digit_mod {x t d r : ℕ} (h : x % (d*r) = t % (d*r)) :
    digit x d r = digit t d r := by
  simpa only [Nat.mod_mul_right_div_self, digit] using congrArg (· / d) h

theorem digit_mod_of_dvd {x t d r q : ℕ} (hd : d*r ∣ q) (h : x%q = t%q) :
    digit x d r = digit t d r := by
  apply digit_mod
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd t hd, h]

theorem mod_next {x t d r : ℕ} (h : x%d = t%d) (he : digit x d r = digit t d r) :
    x % (d*r) = t % (d*r) := by
  apply eq_of_mod_div (d := d)
  · rw [Nat.mod_mod_of_dvd x (dvd_mul_right _ _), Nat.mod_mod_of_dvd t (dvd_mul_right _ _), h]
  · rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self]
    exact he

theorem carry_digit {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x y : ℕ) :
    digit x d r + digit y d r + (carry x y d).toNat =
      digit (x+y) d r + r*(carry x y (d*r)).toNat := by
  have h₁ := Nat.mod_add_div (x/d) r
  have h₂ := Nat.mod_add_div (y/d) r
  have h₃ := Nat.mod_add_div ((x+y)/d) r
  have h₄ := div_add x y hd
  have h₅ := congrArg (fun z ↦ r*z) (div_add x y (Nat.mul_pos hd hr))
  simp only [Nat.div_div_eq_div_mul] at h₁ h₂ h₃
  simp only [Nat.mul_add] at h₅
  unfold digit
  omega

def bit (x y r : ℕ) (b : Bool) := decide (r ≤ x+y+b.toNat)

theorem split_bit {x y t r : ℕ} (hx : x < r) (hy : y < r) (h : Bool)
    (he : (x+y+h.toNat)%r = t) :
    x+y+h.toNat = t+r*(bit x y r h).toNat := by
  subst t
  have hb := bit_bound h
  by_cases hh : r ≤ x+y+h.toNat
  · simp only [bit, decide_eq_true hh, Bool.toNat_true, Nat.mul_one]
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (show x+y+h.toNat-r < r by omega)]
    omega
  · simp [bit,hh,Nat.mod_eq_of_lt (lt_of_not_ge hh)]

theorem actual_bit {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (x y : ℕ) :
    bit (digit x d r) (digit y d r) r (carry x y d) = carry x y (d*r) := by
  have hc := carry_digit hd hr x y
  have ht : digit (x+y) d r < r := Nat.mod_lt _ hr
  unfold bit
  rw [hc]
  cases carry x y (d*r) <;> simp [ht]

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [hp : Fact p.Prime]
variable (E : Encoding m p)

def place : ℕ → ℕ
  | 0 => 1
  | i+1 => Raw.pos p E.M E.f i

def radix (m : Fin 16 → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => I m
  | _+1 => p

theorem place_pos (i : ℕ) : 0 < E.place i := by
  cases i
  · exact Nat.one_pos
  · exact Raw.pos_pos hp.out.pos E.M_pos E.f_pos _

include E in
theorem radix_pos (i : ℕ) : 0 < radix m p i := by
  cases i
  · exact E.I_pos
  · exact hp.out.pos

theorem place_succ (i : ℕ) : E.place (i+1) = E.place i * radix m p i * E.f := by
  cases i with
  | zero => simp [place, radix, Raw.pos, M]
  | succ i =>
    simp only [place, radix, Raw.pos, pow_succ, Nat.mul_assoc]

theorem place_dvd {i j : ℕ} (h : i ≤ j) : E.place i ∣ E.place j := by
  induction h with
  | refl => exact dvd_refl _
  | step h ih =>
    rw [E.place_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _

theorem place_dvd_q (i : Fin 33) : E.place (i.val+1) ∣ E.q :=
  E.place_dvd i.isLt

def low (x : ℕ) (i : Fin 33) := Raw.digit x (E.place i) (radix m p i)

theorem low_lt (x : ℕ) (i : Fin 33) : E.low x i < radix m p i :=
  Nat.mod_lt _ (E.radix_pos i)

theorem low_zero (x : ℕ) : E.low x 0 = x%I m := by
  simp [low, Raw.digit, place, radix]

theorem coin_val (x : ℕ) (i : Fin 33) :
    (E.coins x i).val = Raw.digit x (E.place i * radix m p i) E.f := by
  cases i using Fin.cases with
  | zero => simp [coins_zero, buffer, Raw.digit, place, radix]
  | succ i => simp [Raw.fillers, Raw.tail, Raw.digit, place, radix, Nat.div_div_eq_div_mul]

abbrev Bits := Fin 33 → Bool

def incoming (b : Bits) : Bits := Fin.cases false (fun i ↦ b i.castSucc)

def bits (x y : ℕ) : Bits := fun i ↦ Raw.carry x y (E.place (i.val+1))

theorem incoming_bits (x y : ℕ) (i : Fin 33) :
    incoming (E.bits x y) i = Raw.carry x y (E.place i) := by
  cases i using Fin.cases with
  | zero => exact (Raw.carry_one x y).symm
  | succ i => rfl

def overflow (x y : ℕ) (b : Bits) (i : Fin 33) :=
  Raw.bit (E.low x i) (E.low y i) (radix m p i) (incoming b i)

theorem overflow_bits (x y : ℕ) (i : Fin 33) :
    E.overflow x y (E.bits x y) i = Raw.carry x y (E.place i * radix m p i) := by
  rw [overflow, incoming_bits]
  exact Raw.actual_bit (E.place_pos i) (E.radix_pos i) x y

def LowSum (t x y : ℕ) (b : Bits) : Prop :=
  ∀ i, (E.low x i + E.low y i + (incoming b i).toNat) % radix m p i = E.low t i

def CoinSum (t x y : ℕ) (b : Bits) : Prop :=
  ∀ i, (E.coins x i).val + (E.coins y i).val + (E.overflow x y b i).toNat =
    (E.coins t i).val + E.f * (b i).toNat

theorem lowSum_bits {t x y : ℕ} (he : (x+y)%E.q = t) : E.LowSum t x y (E.bits x y) := by
  intro i
  have hd := E.place_dvd_q i
  rw [E.place_succ] at hd
  have h := Raw.digit_mod_of_dvd (dvd_trans (dvd_mul_right _ E.f) hd)
    (show (x+y)%E.q = t%E.q by rw [← he, Nat.mod_mod])
  unfold low
  rw [incoming_bits, Raw.carry_digit (E.place_pos i) (E.radix_pos i), ← h]
  exact pack_mod (E.low_lt (x+y) i) _

theorem coinSum_bits {t x y : ℕ} (he : (x+y)%E.q = t) : E.CoinSum t x y (E.bits x y) := by
  intro i
  have hd := E.place_dvd_q i
  rw [E.place_succ] at hd
  have h := Raw.digit_mod_of_dvd hd (show (x+y)%E.q = t%E.q by rw [← he, Nat.mod_mod])
  rw [E.coin_val, E.coin_val, E.coin_val, E.overflow_bits, ← h, bits, E.place_succ]
  exact Raw.carry_digit (Nat.mul_pos (E.place_pos i) (E.radix_pos i)) E.f_pos x y

end Encoding
end Erdos66.Digit
