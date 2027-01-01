import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Selecting an induced subgraph by its normalized score

The cardinality bonus enforces a fixed cost for large cuts. The
logarithmic penalty also charges the smaller side proportionally
when its size is at most half the selected order.
-/

namespace SparseColour
open Finset
noncomputable section

variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def rate (a : R) (n : ℕ) : R := a / ((Nat.log 2 n : R) + 1)

theorem rate_pos {a : R} (h : 0 < a) (n : ℕ) : 0 < rate a n := by
  unfold rate
  positivity

private theorem rate_budget {a : R} (h : 0 < a) (n : ℕ) :
    rate a n * (Nat.log 2 n : R) ≤ a := by
  have p : (0 : R) < (Nat.log 2 n : R) + 1 := by positivity
  have e : rate a n * ((Nat.log 2 n : R) + 1) = a := div_mul_cancel₀ _ p.ne'
  have := rate_pos h n
  linarith

def gain (a : R) (n L s : ℕ) : R :=
  if s < L then (s : R) / 4 else a * L + rate a n * s

private def adjusted (w : Finset V → R) (a : R) (n L : ℕ) (X : Finset V) :=
  (w X + a*L) / X.card - rate a n * Nat.log 2 X.card

variable [DecidableEq V]

/-- Starting with mean score at least D-a, lose at most another 2a
and get a lower bound on the loss from every bipartition. -/
theorem select (w : Finset V → R) (U : Finset V) (L : ℕ) (D a : R)
    (hL : 0 < L) (ha : 0 < a) (small : a ≤ 1/16) (gap : 1/2 ≤ D)
    (ne : U.Nonempty) (good : (D-a)*U.card ≤ w U)
    (localBound : ∀ X ⊆ U, X.card < L → w X ≤ (X.card : R)/8) :
    ∃ H ⊆ U, L ≤ H.card ∧ (D-3*a)*H.card ≤ w H ∧
      ∀ S ⊆ H, 2*S.card ≤ H.card →
        w S + w (H \ S) + gain a U.card L S.card ≤ w H := by
  have hn := card_pos.mpr ne
  have hu : L ≤ U.card := by
    by_contra! h
    have u := localBound U Subset.rfl h
    have p : (0 : R) < U.card := Nat.cast_pos.mpr hn
    have t : 1/8 < D-a := by linarith
    linarith [mul_lt_mul_of_pos_right t p]
  let choices := U.powerset.filter (fun X => L ≤ X.card)
  have all : U ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hu⟩
  obtain ⟨H,m,best⟩ := exists_max_image choices (adjusted w a U.card L) ⟨U,all⟩
  obtain ⟨h,large⟩ := mem_filter.mp m
  have sub := mem_powerset.mp h
  let α := (w H + a*L) / H.card
  let η := rate a U.card
  have hp : (0 : R) < H.card := Nat.cast_pos.mpr (hL.trans_le large)
  have ep : 0 < η := rate_pos ha _
  have eq : w H + a*L = α * H.card := (div_mul_cancel₀ _ hp.ne').symm
  have low : D - 2*a ≤ α := by
    have u : (0 : R) < U.card := Nat.cast_pos.mpr hn
    have l : D-a ≤ (w U + a*L) / U.card :=
      (le_div_iff₀ u).mpr (good.trans (le_add_of_nonneg_right (by positivity)))
    have b := best U all
    change _ - η * Nat.log 2 U.card ≤ α - η * Nat.log 2 H.card at b
    have budget : η * (Nat.log 2 U.card : R) ≤ a := rate_budget ha _
    have z : (0 : R) ≤ η * Nat.log 2 H.card := by positivity
    linarith
  have high : (D-3*a)*H.card ≤ w H := by
    have hle : (L : R) ≤ H.card := Nat.cast_le.mpr large
    linarith [mul_le_mul_of_nonneg_right low hp.le, mul_le_mul_of_nonneg_left hle ha.le]
  refine ⟨H,sub,large,high,?_⟩
  have side (X : Finset V) (xH : X ⊆ H) (big : L ≤ X.card) (j : ℕ)
      (drop : Nat.log 2 X.card + j ≤ Nat.log 2 H.card) :
      w X + a*L ≤ (α-η*j)*X.card := by
    have z := best X (mem_filter.mpr ⟨mem_powerset.mpr (xH.trans sub),big⟩)
    change _ - η * Nat.log 2 X.card ≤ α - η * Nat.log 2 H.card at z
    have l : (Nat.log 2 X.card : R) + j ≤ ↑(Nat.log 2 H.card) := by exact_mod_cast drop
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hL.trans_le big))).mp
    linarith [mul_le_mul_of_nonneg_left l ep.le]
  intro S sh half
  have split : ((H \ S).card : R) + S.card = H.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sh
  have rest : S.card ≤ (H \ S).card := by
    have := card_sdiff_add_card_eq_card sh
    omega
  by_cases s : S.card < L
  · rw [gain,ite_eq_left s]
    have u := localBound S (sh.trans sub) s
    by_cases c : L ≤ (H \ S).card
    · have v := side (H \ S) sdiff_subset c 0 (by
        simpa using Nat.log_mono_right (b := 2) (card_le_card (sdiff_subset (s := H) (t := S))))
      simp only [Nat.cast_zero,mul_zero,sub_zero] at v
      have a0 : 3/8 ≤ α := by linarith
      have pos : (0 : R) ≤ S.card := Nat.cast_nonneg _
      linarith [congrArg (α * ·) split, mul_le_mul_of_nonneg_right a0 pos]
    · have v := localBound (H \ S) (sdiff_subset.trans sub) (by omega)
      have lo : 5/16 ≤ D-3*a := by linarith
      have sh' : (2 : R)*S.card ≤ H.card := by exact_mod_cast half
      linarith [mul_le_mul_of_nonneg_right lo hp.le]
  · rw [gain,ite_eq_right s]
    have p : S.card ≠ 0 := by omega
    have l : Nat.log 2 S.card + 1 ≤ Nat.log 2 H.card := by
      rw [← Nat.log_mul_base Nat.one_lt_two p]
      exact Nat.log_mono_right (by omega)
    have u := side S sh (by omega) 1 l
    have v := side (H \ S) sdiff_subset (by omega) 0 (by
      simpa using Nat.log_mono_right (b := 2) (card_le_card (sdiff_subset (s := H) (t := S))))
    simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,sub_zero] at u v
    change _ + (a * L + η * S.card) ≤ _
    linarith [congrArg (α * ·) split]

end
end SparseColour
