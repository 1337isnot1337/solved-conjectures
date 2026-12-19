module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraLattice.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraOrder
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.Fintype.BigOperators

/-!
Section 2. A short box injects into the prime field by the kernel bound.
Cauchy–Davenport applied to its iterated sums gives bounded lifts of every residue.
-/

@[expose] public section

namespace Erdos66.Radicals.Model

open Finset
open scoped Pointwise

abbrev D (M : Model) := Fintype.card M.J

theorem dim_pos (M : Model) : 0 < M.D := Fintype.card_pos

def coverC (M : Model) : ℕ := 2 * (2 * M.C) ^ M.D

theorem coverC_pos (M : Model) : 0 < M.coverC :=
  Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide) M.hC) _)

variable {M : Model} {p N : ℕ}

theorem short_box (φ : M.R →+* ZMod p) (hp : (M.C * N) ^ M.D < p) :
    ∃ s : Finset (ZMod p), s.card = N ^ M.D ∧
      ∀ x ∈ s, ∃ y : M.R, φ y = x ∧ Box M.e y N := by
  classical
  let lift : (M.J → Fin N) → M.R := fun a ↦ M.e.symm (fun j ↦ (a j).val)
  have coord (a : M.J → Fin N) (j : M.J) : M.e (lift a) j = (a j).val := by
    simp [lift]
  have hinj : Function.Injective (φ ∘ lift) := by
    intro a b hab
    have hbox : Box M.e (lift a - lift b) N := by
      intro j
      rw [map_sub, Pi.sub_apply, coord, coord, abs_le]
      have ha := (a j).isLt
      have hb := (b j).isLt
      omega
    have hh := M.small φ hbox (by rw [map_sub]; exact sub_eq_zero.mpr hab) hp
    have he := sub_eq_zero.mp hh
    funext j
    apply Fin.ext
    exact Int.ofNat_inj.mp (by rw [← coord, ← coord, he])
  refine ⟨univ.image (φ ∘ lift), ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin]
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    refine ⟨lift a, rfl, ?_⟩
    intro j
    rw [coord, abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (a j).isLt.le

theorem sum_boxes [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hN : 2 ≤ N) (i : ℕ) :
    ∃ s : Finset (ZMod p), s.Nonempty ∧ min p (i * (N ^ M.D - 1) + 1) ≤ s.card ∧
      ∀ x ∈ s, ∃ y : M.R, φ y = x ∧ Box M.e y (i * N) := by
  classical
  obtain ⟨t, hcard, hbox⟩ := short_box φ hp
  have hpow := hN.trans (Nat.le_self_pow M.dim_pos.ne' N)
  have ht : t.Nonempty := card_pos.mp (by omega)
  induction i with
  | zero =>
    refine ⟨{0}, singleton_nonempty _, by simp, ?_⟩
    intro x hx
    have he : x = 0 := mem_singleton.mp hx
    exact ⟨0, by simp [he], by intro j; simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hc, hl⟩ := ih
    refine ⟨s + t, add_nonempty.mpr ⟨hs, ht⟩, ?_, ?_⟩
    · refine le_trans ?_ (ZMod.cauchy_davenport Fact.out hs ht)
      rw [hcard, Nat.succ_mul]
      omega
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      obtain ⟨a, ha, hba⟩ := hl u hu
      obtain ⟨b, hb, hbb⟩ := hbox v hv
      rw [Nat.succ_mul]
      exact ⟨a + b, by rw [map_add, ha, hb], hba.add hbb⟩

theorem cover [Fact p.Prime] (φ : M.R →+* ZMod p)
    (hp : (M.C * N) ^ M.D < p) (hp' : p ≤ (2 * M.C * N) ^ M.D)
    (hN : 2 ≤ N) (x : ZMod p) :
    ∃ y : M.R, φ y = x ∧ Box M.e y (M.coverC * N) := by
  obtain ⟨s, _, hc, hl⟩ := sum_boxes φ hp hN M.coverC
  have hpow := hN.trans (Nat.le_self_pow M.dim_pos.ne' N)
  have hu : p ≤ M.coverC * (N ^ M.D - 1) + 1 := by
    refine hp'.trans ?_
    rw [mul_pow, coverC, mul_comm 2 ((2 * M.C) ^ M.D), mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (show N ^ M.D ≤ 2 * (N ^ M.D - 1) by omega))
      (Nat.le_succ _)
  rw [min_eq_left hu] at hc
  have he : s = univ := by
    apply s.eq_univ_of_card
    exact le_antisymm (card_le_univ _) (by rwa [ZMod.card])
  exact hl x (by rw [he]; exact mem_univ _)

theorem width (M : Model) (B : ℕ) (hB : 2 ≤ B) (hp : (M.C * B) ^ M.D < p) :
    ∃ N : ℕ, B ≤ N ∧ (M.C * N) ^ M.D < p ∧ p ≤ (2 * M.C * N) ^ M.D := by
  have h : ∃ i : ℕ, (M.C * (B + i + 1)) ^ M.D ≥ p := by
    refine ⟨p, ?_⟩
    exact le_trans (by omega : p ≤ B + p + 1)
      ((Nat.le_mul_of_pos_left _ M.hC).trans (Nat.le_self_pow M.dim_pos.ne' _))
  let i := Nat.find h
  have hmin : p ≤ (M.C * (B + i + 1)) ^ M.D := Nat.find_spec h
  refine ⟨B + i, Nat.le_add_right _ _, ?_, hmin.trans (Nat.pow_le_pow_left ?_ _)⟩
  · by_cases hi : i = 0
    · simpa [hi] using hp
    · have he : i - 1 < Nat.find h := by change i - 1 < i; omega
      have hn := lt_of_not_ge (Nat.find_min h he)
      rwa [show B + (i - 1) + 1 = B + i by omega] at hn
  · rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end Erdos66.Radicals.Model
