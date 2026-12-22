import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing a cut, lifting a progression and bounding its score
-/

open scoped BigOperators
open Finset

namespace RuzsaSlowBases

/-- Circular distance of `x` from `0` modulo `P` (via its representative in `[0, P)`):
`2 L < x % P < P - 2 L`. -/
def SafeAtCut (L P : ℤ) (cut x : ℤ) : Prop :=
  2 * L < (x - cut) % P ∧ (x - cut) % P < P - 2 * L

/-- Each point `x` violates `SafeAtCut L (8*(n+1)*L) (8*j*L) x` for at most one `j : Fin (n + 1)`. -/
theorem unsafe_cut_unique {n : ℕ} {L : ℤ} (hL : 0 < L) (x : ℤ)
    {j₁ j₂ : Fin (n + 1)}
    (h1 : ¬ SafeAtCut L (8 * ((n + 1 : ℕ) : ℤ) * L) (8 * (j₁ : ℤ) * L) x)
    (h2 : ¬ SafeAtCut L (8 * ((n + 1 : ℕ) : ℤ) * L) (8 * (j₂ : ℤ) * L) x) :
    j₁ = j₂ := by
  set P : ℤ := 8 * ((n + 1 : ℕ) : ℤ) * L
  have hP : 0 < P := by
    have : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
    nlinarith
  have hnear : ∀ j : Fin (n + 1), ¬ SafeAtCut L P (8 * (j : ℤ) * L) x →
      ∃ q : ℤ, -2 * L ≤ (x - 8 * (j : ℤ) * L) - P * q ∧
               (x - 8 * (j : ℤ) * L) - P * q ≤ 2 * L := by
    intro j hj
    unfold SafeAtCut at hj
    set r := (x - 8 * (j : ℤ) * L) % P
    set q := (x - 8 * (j : ℤ) * L) / P
    have hdiv : P * q + r = x - 8 * (j : ℤ) * L := Int.mul_ediv_add_emod _ _
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hP)
    have hrP : r < P := Int.emod_lt_of_pos _ hP
    by_cases hle : r ≤ 2 * L
    · exact ⟨q, by linarith, by linarith⟩
    · have hge : P - 2 * L ≤ r := by push Not at hj; exact hj (by linarith)
      exact ⟨q + 1, by linarith, by linarith⟩
  obtain ⟨q₁, hq1l, hq1u⟩ := hnear j₁ h1
  obtain ⟨q₂, hq2l, hq2u⟩ := hnear j₂ h2
  -- The two offsets differ by at most four times the scale and by a multiple of eight times it.
  set m : ℤ := (j₂ : ℤ) - (j₁ : ℤ) - ((n + 1 : ℕ) : ℤ) * (q₁ - q₂)
  have hdiff : (x - 8 * (j₁ : ℤ) * L - P * q₁) - (x - 8 * (j₂ : ℤ) * L - P * q₂) =
      8 * m * L := by
    dsimp [m, P]; ring
  have hm0 : m = 0 := by nlinarith
  have hj1_lt : (j₁ : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast j₁.isLt
  have hj2_lt : (j₂ : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast j₂.isLt
  have hj1_ge : 0 ≤ (j₁ : ℤ) := by exact_mod_cast Nat.zero_le j₁.val
  have hj2_ge : 0 ≤ (j₂ : ℤ) := by exact_mod_cast Nat.zero_le j₂.val
  have hqeq : q₁ - q₂ = 0 := by nlinarith
  have hjeq : (j₁ : ℤ) = (j₂ : ℤ) := by nlinarith
  exact Fin.ext (by exact_mod_cast hjeq)

/-- Existence of a safe cut (`endpoint/coloring.md` §5): for any `n` points `x : Fin n → ℤ`
and `L > 0`, there is some `j : Fin (n + 1)` with `SafeAtCut L (8*(n+1)*L) (8*j*L) (x i)`
for every `i : Fin n`. -/
theorem exists_safe_cut {n : ℕ} {L : ℤ} (hL : 0 < L) (x : Fin n → ℤ) :
    ∃ j : Fin (n + 1), ∀ i : Fin n,
      SafeAtCut L (8 * ((n + 1 : ℕ) : ℤ) * L) (8 * (j : ℤ) * L) (x i) := by
  classical
  set P : ℤ := 8 * ((n + 1 : ℕ) : ℤ) * L
  set bad : Fin n → Finset (Fin (n + 1)) := fun i =>
    Finset.univ.filter fun j => ¬ SafeAtCut L P (8 * (j : ℤ) * L) (x i)
  have hbad_le : ∀ i, (bad i).card ≤ 1 := by
    intro i
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact unsafe_cut_unique hL (x i) hj₁ hj₂
  have hunion_lt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ i : Fin n, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hbad_le i
      _ = n := by simp
      _ < n + 1 := Nat.lt_succ_self n
      _ = (Finset.univ : Finset (Fin (n + 1))).card := by simp
  obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨j, fun i => ?_⟩
  by_contra h
  apply hjnot
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩

/-- Safe-cut inheritance and exact affine lifting (`endpoint/coloring.md` §5):
if `c - b*v` and `c + b*v` are both safe at `cut` mod `P` and `|2*b*v| ≤ L`,
then for every `r : ℤ` with `-b ≤ r ≤ b`, `(c + r*v - cut) % P` lies in the same unwrapped
interval, satisfies `SafeAtCut`, and equals `((c - b*v - cut) % P) + (r + b) * v`. -/
theorem safe_cut_affine_lift {L P cut c v b r : ℤ}
    (hL : 0 < L)
    (hstep : |2 * b * v| ≤ L)
    (hlo : SafeAtCut L P cut (c - b * v))
    (hhi : SafeAtCut L P cut (c + b * v))
    (hr1 : -b ≤ r) (hr2 : r ≤ b) :
    SafeAtCut L P cut (c + r * v) ∧
      (c + r * v - cut) % P = (c - b * v - cut) % P + (r + b) * v := by
  have hb0 : 0 ≤ b := by linarith
  have hstep_b : |2 * b * v| ≤ L := hstep
  have hrv_bound : |(r + b) * v| ≤ L := by
    have h0 : 0 ≤ r + b := by linarith
    have h2 : r + b ≤ 2 * b := by linarith
    calc |(r + b) * v| = (r + b) * |v| := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ (2 * b) * |v| := mul_le_mul_of_nonneg_right h2 (abs_nonneg v)
      _ = |2 * b * v| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * b by linarith)]
      _ ≤ L := hstep_b
  have hrv_lo : -L ≤ (r + b) * v := (abs_le.mp hrv_bound).1
  have hrv_hi : (r + b) * v ≤ L := (abs_le.mp hrv_bound).2
  have hbv_lo : -L ≤ 2 * b * v := (abs_le.mp hstep_b).1
  have hbv_hi : 2 * b * v ≤ L := (abs_le.mp hstep_b).2
  -- First show `c + b*v` shares the same quotient as `c - b*v`, so `(c+bv-cut)%P = (c-bv-cut)%P + 2bv`.
  set y0 := (c - b * v - cut) % P
  have hy0_lo : 2 * L < y0 := hlo.1
  have hy0_hi : y0 < P - 2 * L := hlo.2
  -- Then `y0 + (r + b) * v` lies strictly in `(L, P - L) ⊂ [0, P)`.
  have hmod_r : (c + r * v - cut) % P = y0 + (r + b) * v := by
    have heq : c + r * v - cut = (c - b * v - cut) + (r + b) * v := by ring
    rw [heq]
    have hq := Int.mul_ediv_add_emod (c - b * v - cut) P
    set q := (c - b * v - cut) / P
    have heq2 : (c - b * v - cut) + (r + b) * v = (y0 + (r + b) * v) + P * q := by linarith
    rw [heq2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
  have hmod_hi : (c + b * v - cut) % P = y0 + 2 * b * v := by
    have heq : c + b * v - cut = (c - b * v - cut) + 2 * b * v := by ring
    rw [heq]
    have hq := Int.mul_ediv_add_emod (c - b * v - cut) P
    set q := (c - b * v - cut) / P
    have heq2 : (c - b * v - cut) + 2 * b * v = (y0 + 2 * b * v) + P * q := by linarith
    rw [heq2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
  -- Since `y0 + (r + b) * v` is a convex combination of `y0` and `y0 + 2 * b * v`,
  -- it lies between `min(y0, y0 + 2bv)` and `max(y0, y0 + 2bv)`, both in `(2L, P - 2L)`.
  refine ⟨?_, hmod_r⟩
  unfold SafeAtCut
  rw [hmod_r]
  have hhi1 : 2 * L < y0 + 2 * b * v := by rw [← hmod_hi]; exact hhi.1
  have hhi2 : y0 + 2 * b * v < P - 2 * L := by rw [← hmod_hi]; exact hhi.2
  by_cases hv : 0 ≤ v
  · have h1 : 0 ≤ (r + b) * v := mul_nonneg (by linarith) hv
    have h2 : (r + b) * v ≤ 2 * b * v := mul_le_mul_of_nonneg_right (by linarith) hv
    exact ⟨by linarith, by linarith⟩
  · have hv' : v ≤ 0 := by linarith
    have h1 : 2 * b * v ≤ (r + b) * v := mul_le_mul_of_nonpos_right (by linarith) hv'
    have h2 : (r + b) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hv'
    exact ⟨by linarith, by linarith⟩

/-- Exact affine norm-gap identity (`endpoint/coloring.md` §5, `check_solution.py:cuts`):
`∑ ((U_i - b V_i)^2 + (U_i + b V_i)^2) - ∑ ((U_i - a V_i)^2 + (U_i + a V_i)^2) = 2 (b^2 - a^2) ∑ V_i^2`. -/
theorem affine_norm_gap {ι : Type*} (s : Finset ι) (U V : ι → ℤ) (a b : ℤ) :
    (∑ i ∈ s, ((U i - b * V i) ^ 2 + (U i + b * V i) ^ 2)) -
      (∑ i ∈ s, ((U i - a * V i) ^ 2 + (U i + a * V i) ^ 2)) =
      2 * (b ^ 2 - a ^ 2) * ∑ i ∈ s, (V i) ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Quantized score monotonicity (`endpoint/coloring.md` §5):
if `⌊c * o₁ / D⌋ = ⌊c * o₂ / D⌋ = B`, `⌊c * i₁ / D⌋ = ⌊c * i₂ / D⌋ = A`,
and `i₁ + i₂ ≤ o₁ + o₂` (with `c > 0`, `D > 0`), then `A ≤ B`. -/
theorem quantized_score_le {c D i₁ i₂ o₁ o₂ : ℤ} (hc : 0 < c) (hD : 0 < D)
    (hi : (c * i₁) / D = (c * i₂) / D)
    (ho : (c * o₁) / D = (c * o₂) / D)
    (hsum : i₁ + i₂ ≤ o₁ + o₂) :
    (c * i₁) / D ≤ (c * o₁) / D := by
  set A := (c * i₁) / D
  set B := (c * o₁) / D
  have hi1 := Int.mul_ediv_add_emod (c * i₁) D
  have hi2 := Int.mul_ediv_add_emod (c * i₂) D
  have ho1 := Int.mul_ediv_add_emod (c * o₁) D
  have ho2 := Int.mul_ediv_add_emod (c * o₂) D
  have hri1 : 0 ≤ (c * i₁) % D := Int.emod_nonneg _ (ne_of_gt hD)
  have hri2 : 0 ≤ (c * i₂) % D := Int.emod_nonneg _ (ne_of_gt hD)
  have hro1 : (c * o₁) % D < D := Int.emod_lt_of_pos _ hD
  have hro2 : (c * o₂) % D < D := Int.emod_lt_of_pos _ hD
  rw [← hi] at hi2
  rw [← ho] at ho2
  -- `2 * D * A ≤ c * (i₁ + i₂) ≤ c * (o₁ + o₂) < 2 * D * (B + 1)`, so `A < B + 1`, i.e., `A ≤ B`.
  have hmul : c * (i₁ + i₂) ≤ c * (o₁ + o₂) := mul_le_mul_of_nonneg_left hsum hc.le
  nlinarith

/-- Quantized score strict inequality (`endpoint/coloring.md` §5):
if additionally `c * (o₁ + o₂ - i₁ - i₂) ≥ 2 * D`, then `A < B`. -/
theorem quantized_score_lt {c D i₁ i₂ o₁ o₂ : ℤ} (hD : 0 < D)
    (hi : (c * i₁) / D = (c * i₂) / D)
    (ho : (c * o₁) / D = (c * o₂) / D)
    (hgap : 2 * D ≤ c * (o₁ + o₂ - i₁ - i₂)) :
    (c * i₁) / D < (c * o₁) / D := by
  set A := (c * i₁) / D
  set B := (c * o₁) / D
  have hi1 := Int.mul_ediv_add_emod (c * i₁) D
  have hi2 := Int.mul_ediv_add_emod (c * i₂) D
  have ho1 := Int.mul_ediv_add_emod (c * o₁) D
  have ho2 := Int.mul_ediv_add_emod (c * o₂) D
  have hri1 : 0 ≤ (c * i₁) % D := Int.emod_nonneg _ (ne_of_gt hD)
  have hri2 : 0 ≤ (c * i₂) % D := Int.emod_nonneg _ (ne_of_gt hD)
  have hro1 : (c * o₁) % D < D := Int.emod_lt_of_pos _ hD
  have hro2 : (c * o₂) % D < D := Int.emod_lt_of_pos _ hD
  rw [← hi] at hi2
  rw [← ho] at ho2
  -- `2 * D * A + 2 * D ≤ c * (i₁ + i₂) + 2 * D ≤ c * (o₁ + o₂) < 2 * D * (B + 1)`, so `A < B`.
  nlinarith

end RuzsaSlowBases
