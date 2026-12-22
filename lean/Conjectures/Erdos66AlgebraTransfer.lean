module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraTransfer.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraPrecolor

/-!
Section 2. A congruence involving a fixed pair of multipliers becomes
a relation in the order, and then a relation in each digit separately.
-/

@[expose] public section

namespace Erdos66.Radicals.Model

open Finset

variable {M : Model} {p d l N K H W : ℕ}

theorem sum_box {v : Fin d → M.R} (hv : ∀ i, Box M.e (v i) H) :
    Box M.e (∑ i, v i) (d * H) := by
  intro j
  rw [map_sum, sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_mul] using
    univ.sum_le_card_nsmul (fun i ↦ |M.e (v i) j|) (H : ℤ) (fun i _ ↦ hv i j)

theorem assemble_box (hl : 0 < l) {v : Fin d → M.R}
    (hv : ∀ i, Box M.e (v i) (H * l)) :
    Box M.e (assemble l v) (d * (H * l ^ d)) := by
  apply sum_box
  intro i
  apply ((hv i).scale (l ^ i.val)).mono
  calc
    _ = H * l ^ (i.val + 1) := by rw [pow_succ]; ring
    _ ≤ H * l ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl i.isLt)

theorem scale_box {x : M.R} (h : ∀ j, |(W : ℤ) * M.e x j| < (l : ℤ)) :
    Box M.e ((W : M.R) * x) l := by
  intro j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  exact (h j).le

theorem unscale_box {x : M.R} (hW : 0 < W) (h : Box M.e ((W : M.R) * x) (W * N)) :
    Box M.e x N := by
  intro j
  have hb := h j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg W), Nat.cast_mul] at hb
  exact le_of_mul_le_mul_left hb (Int.ofNat_lt.mpr hW)

theorem strict_unscale {x : M.R} (hW : H < W) (hl : 0 < l)
    (h : Box M.e ((W : M.R) * x) (H * l)) (j : M.J) :
    |M.e x j| < (l : ℤ) := by
  have hb := h j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg W), Nat.cast_mul] at hb
  have hW' : 0 < (W : ℤ) := by omega
  exact (mul_lt_mul_iff_right₀ hW').mp
    (hb.trans_lt (mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hW) (Int.ofNat_lt.mpr hl)))

def bins (M : Model) (d H K : ℕ) : ℕ :=
  2 * M.C * H * (d * K + 1) + 1

theorem bins_pos (M : Model) (d H K : ℕ) : 0 < M.bins d H K := Nat.succ_pos _

theorem transfer (φ : M.R →+* ZMod p) (hps : (M.C * N) ^ M.D < p)
    (hl : 0 < l) (hlK : l ^ d ≤ K * N) {A B : M.R}
    (hA : Box M.e A H) (hB : Box M.e B H) {x y : Fin d → M.R}
    (hx : ∀ i j, |(M.bins d H K : ℤ) * M.e (x i) j| < (l : ℤ))
    (hy : ∀ i j, |(M.bins d H K : ℤ) * M.e (y i) j| < (l : ℤ))
    (he : φ B * φ (assemble l x) = φ A * φ (assemble l y)) :
    ∀ i, B * x i = A * y i := by
  let W := M.bins d H K
  let L := 2 * M.C * H
  let r := (fun i ↦ B * x i) - (fun i ↦ A * y i)
  have hW : L < W := by
    unfold W bins L
    rw [mul_add, mul_one]
    omega
  have hW' : d * L * K ≤ W := by
    unfold W bins L
    rw [mul_add, mul_one]
    have : d * (2 * M.C * H) * K = 2 * M.C * H * (d * K) := by ring
    omega
  have hb (i : Fin d) : Box M.e ((W : M.R) * r i) (L * l) := by
    change Box M.e ((W : M.R) * (B * x i - A * y i)) (L * l)
    rw [mul_sub, mul_left_comm _ B, mul_left_comm _ A]
    apply ((M.mul hB (scale_box (hx i))).sub (M.mul hA (scale_box (hy i)))).mono
    unfold L
    exact le_of_eq (by ring)
  have hsum := assemble_box hl (v := fun i ↦ (W : M.R) * r i) hb
  rw [assemble_mul] at hsum
  have hsize : d * (L * l ^ d) ≤ W * N := by
    calc
      _ ≤ d * (L * (K * N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlK)
      _ = d * L * K * N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hW'
  have hz : φ (assemble l r) = 0 := by
    unfold r
    rw [assemble_sub, assemble_mul, assemble_mul, map_sub, map_mul, map_mul, he, sub_self]
  have hzero := M.small φ (unscale_box (M.bins_pos d H K) (hsum.mono hsize)) hz hps
  have hj := signed_zero hl (fun i ↦ strict_unscale hW hl (hb i)) hzero
  exact fun i ↦ sub_eq_zero.mp (hj i)

end Erdos66.Radicals.Model
