module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraSeparation.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraProgression
public import Conjectures.Erdos66AlgebraLabels

/-!
Section 4.1. Normalize slope ratios by a reference pair. Pairs with unequal
character products can never have the required nonzero radii simultaneously.
They can therefore be assigned the square 1 in the fixed radical family.
-/

@[expose] public section

namespace Erdos66.Plane.Slopes

open Radicals Filter

abbrev Pair (m : ℕ) := Fin m × Fin m

variable {m k p q a : ℕ} {u : Fin m → ℕ} {ε : Fin m → ℤ}

def sign (ε : Fin m → ℤ) (i : Pair m) : ℤ := ε i.1 * ε i.2

def num (u : Fin m → ℕ) (ε : Fin m → ℤ) (w : Pair m × Pair m) : ℕ :=
  if sign ε w.1 = sign ε w.2 then u w.1.2 * u w.2.1 else 1

def den (u : Fin m → ℕ) (ε : Fin m → ℤ) (w : Pair m × Pair m) : ℕ :=
  if sign ε w.1 = sign ε w.2 then u w.1.1 * u w.2.2 else 1

theorem num_pos (hu : ∀ i, 0 < u i) (ε : Fin m → ℤ) (w : Pair m × Pair m) :
    0 < num u ε w := by
  unfold num
  split
  · exact Nat.mul_pos (hu _) (hu _)
  · exact one_pos

theorem den_pos (hu : ∀ i, 0 < u i) (ε : Fin m → ℤ) (w : Pair m × Pair m) :
    0 < den u ε w := by
  unfold den
  split
  · exact Nat.mul_pos (hu _) (hu _)
  · exact one_pos

theorem ratio_distinct {t h : ℕ} (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    {i j r : Pair m} (hi : i ∈ indexPairs m h) (hj : j ∈ indexPairs m h)
    (hi' : sign ε i = sign ε r) (hj' : sign ε j = sign ε r)
    (he : num u ε (i, r) * den u ε (j, r) = num u ε (j, r) * den u ε (i, r)) :
    i = j := by
  simp only [num, den, hi', hj', ite_true] at he
  have hp := Nat.mul_pos (hu r.1) (hu r.2)
  have h : u i.2 * u j.1 = u j.2 * u i.1 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_mul_mul_comm, he, mul_mul_mul_comm]
  have hs : u i.1 + u i.2 = u j.1 + u j.2 := by
    simp only [ht]
    have hi0 := mem_indexPairs.mp hi
    have hj0 := mem_indexPairs.mp hj
    omega
  have he' : (u i.1 + u i.2) * u j.1 = (u j.1 + u j.2) * u i.1 := by
    rw [add_mul, add_mul, h, mul_comm (u i.1)]
  rw [hs] at he'
  have hfst := Nat.eq_of_mul_eq_mul_left (Nat.add_pos_left (hu j.1) _) he'
  rw [ht, ht] at hfst
  have hi0 := mem_indexPairs.mp hi
  have hj0 := mem_indexPairs.mp hj
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable [Fact p.Prime]

theorem nonzero (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i) (i : Fin m) :
    (u i : ZMod p) ≠ 0 := by
  intro h
  have hz := hχ i
  rw [h, quadraticChar_zero] at hz
  rcases hε i with h | h <;> omega

theorem square (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i) (w : Pair m × Pair m) :
    SquareMod p (num u ε w * den u ε w) := by
  by_cases h : sign ε w.1 = sign ε w.2
  · have he : quadraticChar (ZMod p) (((num u ε w * den u ε w : ℕ) : ZMod p)) = 1 := by
      simp only [num, den, h, ite_true, Nat.cast_mul, map_mul, hχ]
      calc
        _ = sign ε w.1 * sign ε w.2 := by unfold sign; ring
        _ = sign ε w.2 ^ 2 := by rw [h, sq]
        _ = 1 := by
          unfold sign
          rcases hε w.2.1 with h₁ | h₁ <;> rcases hε w.2.2 with h₂ | h₂ <;>
            simp [h₁, h₂]
    have hn : ((num u ε w * den u ε w : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, quadraticChar_zero] at he
      exact zero_ne_one he
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hn).mp he
    exact ⟨r, fun hr0 ↦ hn (by rw [hr, hr0, zero_mul]), by rw [sq, ← hr]⟩
  · exact ⟨1, one_ne_zero, by simp [num, den, h]⟩

theorem sign_eq {d r : ZMod p} {i : Pair m}
    (hn : ∀ i, (u i : ZMod p) ≠ 0) (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i)
    (hr : r ≠ 0 ∧ r ^ 2 = ((u i.2 : ZMod p) / u i.1) * d) :
    sign ε i * quadraticChar (ZMod p) d = 1 := by
  have hh := quadraticChar_sq_one' hr.1
  rwa [hr.2, map_mul, quadratic_char_div _ (hn _), hχ, hχ] at hh

theorem scale {d z x : ZMod p} {i r : Pair m} (hn : ∀ i, (u i : ZMod p) ≠ 0)
    (hs : sign ε i = sign ε r)
    (hx : x ^ 2 = ((u i.2 : ZMod p) / u i.1) * d)
    (hz : z ^ 2 = ((u r.2 : ZMod p) / u r.1) * d) :
    (den u ε (i, r) : ZMod p) * x ^ 2 = num u ε (i, r) * z ^ 2 := by
  simp only [den, num, hs, ite_true, Nat.cast_mul, hx, hz]
  have hi := hn i.1
  have hr := hn r.1
  field_simp

theorem separated {t : ℕ} {ι : Type} {C : ZMod p → ι}
    (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ : ∀ i, quadraticChar (ZMod p) (u i) = ε i)
    (hk : 0 < k) (hc : RatioBound (num u ε) (den u ε) k C) :
    Separated (fun i ↦ (u i : ZMod p)) C k := by
  intro h T hT d y r hr he
  by_cases hne : T.Nonempty
  · obtain ⟨j, hj⟩ := hne
    have hn := nonzero hε hχ
    have hsj := sign_eq hn hχ (i := j) (hr j hj)
    have hd : quadraticChar (ZMod p) d ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hsj
      exact zero_ne_one hsj
    have hs (i : Pair m) (hi : i ∈ T) : sign ε i = sign ε j :=
      mul_right_cancel₀ hd ((sign_eq hn hχ (i := i) (hr i hi)).trans hsj.symm)
    apply hc T (fun i ↦ (i, j)) y (r j) r (hr j hj).1 (he j hj) he
    · exact fun i hi ↦ scale hn (hs i hi) (hr i hi).2 (hr j hj).2
    · exact fun i hi v hv ↦ ratio_distinct hu ht (hT hi) (hT hv) (hs i hi) (hs v hv)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact hk

omit [Fact p.Prime] in
theorem coloring {t : ℕ} (hu : ∀ i, 0 < u i) (ht : ∀ i, u i = t + i.val)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hq : 0 < q) (ha : a.Coprime q) (hk : 0 < k)
    (hχ : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∀ i, quadraticChar (ZMod p) (u i) = ε i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ a [MOD q] →
      ∃ n : ℕ, ∃ C : ZMod p → Fin n, n ^ (k ^ 2) ≤ L * p ∧
        Separated (fun i ↦ (u i : ZMod p)) C k := by
  obtain ⟨L, hL, hc⟩ := ratio_coloring (num_pos hu ε) (den_pos hu ε) hq ha hk
    (fun p _ h ↦ square hε (hχ p h))
  refine ⟨L, hL, ?_⟩
  filter_upwards [hc] with p h
  intro _ hp
  obtain ⟨n, C, hn, hC⟩ := h hp
  exact ⟨n, C, hn, separated hu ht hε (hχ p hp) hk hC⟩

end Erdos66.Plane.Slopes
