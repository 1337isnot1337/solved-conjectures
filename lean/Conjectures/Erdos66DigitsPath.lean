module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsPath.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsRawCarry

/-! Local equations imply the global sum. At fixed fillers, there is
only one possible path of thirty-three output bits. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Raw

theorem sum_step {d r t x y : ℕ} (hd : 0 < d) (hr : 0 < r) (h : (x+y)%d = t%d)
    {e : Bool} (he : digit x d r + digit y d r + (carry x y d).toNat =
      digit t d r + r*e.toNat) :
    (x+y)%(d*r) = t%(d*r) ∧ e = carry x y (d*r) := by
  rw [carry_digit hd hr] at he
  have H := pack_inj (show digit (x+y) d r < r from Nat.mod_lt _ hr)
    (show digit t d r < r from Nat.mod_lt _ hr) he
  refine ⟨mod_next h H.1, ?_⟩
  have H' := H.2
  cases he' : carry x y (d*r) <;> cases e <;> simp_all

end Raw

namespace Encoding

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]
variable (E : Encoding m p) {t x y : ℕ} {b : Bits}

theorem unique_bits {x' y' : ℕ} {b' : Bits} (hc : E.CoinSum t x y b)
    (hc' : E.CoinSum t x' y' b') (hx : E.coins x = E.coins x')
    (hy : E.coins y = E.coins y') : b = b' := by
  funext i
  have H := hc i
  rw [hx,hy] at H
  exact (filler_bits_unique E.two H (hc' i)).2

theorem incoming_previous (i : Fin 33)
    (h : ∀ k : Fin 33, k.val+1 = i.val → b k = Raw.carry x y (E.place i.val)) :
    incoming b i = Raw.carry x y (E.place i.val) := by
  cases i using Fin.cases with
  | zero => exact (Raw.carry_one _ _).symm
  | succ i => exact h i.castSucc rfl

theorem sum_prefix (hl : E.LowSum t x y b) (hc : E.CoinSum t x y b)
    (j : ℕ) (hj : j ≤ 33) :
    (x+y)%E.place j = t%E.place j ∧
      ∀ k : Fin 33, k.val+1 = j → b k = Raw.carry x y (E.place j) := by
  induction j with
  | zero =>
    refine ⟨?_,fun k h ↦ (by omega)⟩
    simp [place, Nat.mod_one]
  | succ j ih =>
    let i : Fin 33 := ⟨j,hj⟩
    obtain ⟨hm,hi⟩ := ih (by omega)
    have hin := E.incoming_previous (x := x) (y := y) i hi
    have hlo := Raw.split_bit (E.low_lt x i) (E.low_lt y i) (incoming b i) (hl i)
    change E.low x i + E.low y i + (incoming b i).toNat =
      E.low t i + radix m p i * (E.overflow x y b i).toNat at hlo
    rw [hin] at hlo
    have hstep := Raw.sum_step (E.place_pos i) (E.radix_pos i) hm hlo
    have hco := hc i
    rw [coin_val, coin_val, coin_val, hstep.2] at hco
    have H := Raw.sum_step (Nat.mul_pos (E.place_pos i) (E.radix_pos i)) E.f_pos hstep.1 hco
    rw [place_succ]
    refine ⟨H.1,?_⟩
    intro k hk
    have he : k = i := Fin.ext (Nat.succ.inj hk)
    rw [he]
    exact H.2

theorem sum_iff (ht : t < E.q) :
    (x+y)%E.q = t ↔ ∃ b, E.LowSum t x y b ∧ E.CoinSum t x y b := by
  constructor
  · intro h
    exact ⟨E.bits x y,E.lowSum_bits h,E.coinSum_bits h⟩
  · rintro ⟨b,hl,hc⟩
    exact (E.sum_prefix hl hc 33 le_rfl).1.trans (Nat.mod_eq_of_lt ht)

theorem bits_eq (ht : t < E.q) (hl : E.LowSum t x y b) (hc : E.CoinSum t x y b) :
    b = E.bits x y := by
  have he := (E.sum_iff ht).mpr ⟨b,hl,hc⟩
  exact E.unique_bits hc (E.coinSum_bits he) rfl rfl

end Encoding
end Erdos66.Digit
