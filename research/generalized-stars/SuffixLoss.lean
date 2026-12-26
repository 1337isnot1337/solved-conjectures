import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Loss between successive suffixes

The finite-set argument uses a normalized monotone function whose increments
increase with the conditioning set. It works over any linearly ordered field.
-/

namespace Stars
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The two estimates on the per-point rate give the advertised minimum. -/
private theorem rate_bound (m g : ℕ) (δ α : R) (hg : 0 < g) :
    min ((m : R) * δ) (δ + ((m : R) - 1) * α / g) ≤
      δ + α + ((m : R) - g - 1) * min δ (α / g) := by
  have pos : (0 : R) < g := Nat.cast_pos.mpr hg
  rcases le_total δ (α / g) with h | h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    linarith [(le_div_iff₀ pos).mp h]
  · rw [min_eq_right h, mul_div_assoc]
    refine (min_le_right _ _).trans ?_
    linarith [div_mul_cancel₀ α pos.ne']

/-- The processed-set argument. A maximum-weight g-set provides a reserve
that can cover the last incomplete group. We choose a largest processed
set satisfying the gain inequality, so no whole group remains. -/
private theorem processed (U : Finset V) (w : Finset V → R) (g : ℕ) (δ α ρ : R)
    (hg : 0 < g) (hm : g < U.card) (hd : 0 ≤ δ)
    (hr : 0 ≤ ρ) (hrd : ρ ≤ δ) (hra : ρ * g ≤ α)
    (hzero : w ∅ = 0) (hmono : ∀ ⦃S T : Finset V⦄, S ⊆ T → T ⊆ U → w S ≤ w T)
    (hinc : ∀ S T P : Finset V, T ⊆ P → P ⊆ U → S ⊆ U → Disjoint S P →
      w (S ∪ T) - w T ≤ w (S ∪ P) - w P)
    (hsafe : ∀ x ∈ U, w {x} ≤ δ)
    (hbad : ∀ Y : Finset V, Y ⊆ U → Y.card = g →
      ∃ x ∈ U, x ∉ Y ∧ δ + α ≤ w (insert x Y) - w Y) :
    δ + α + ((U.card : R) - g - 1) * ρ ≤ w U := by
  have nonneg (S : Finset V) (hs : S ⊆ U) : 0 ≤ w S := hzero ▸ hmono (empty_subset S) hs
  obtain ⟨Z, hz, cz⟩ := exists_subset_card_eq hm.le
  obtain ⟨Y, hy, best⟩ := exists_max_image (U.powersetCard g) w
    ⟨Z, mem_powersetCard.mpr ⟨hz, cz⟩⟩
  obtain ⟨hy, cy⟩ := mem_powersetCard.mp hy
  obtain ⟨x, hx, out, gain⟩ := hbad Y hy cy
  let good (P : Finset V) := w Y + (δ + α) + ((P.card : R) - g - 1) * ρ ≤ w P
  have start : good (insert x Y) := by
    unfold good
    rw [card_insert_of_notMem out, cy, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨P, hp, large⟩ := exists_max_image (U.powerset.filter good) card
    ⟨insert x Y, mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx, hy⟩), start⟩⟩
  obtain ⟨hp, inv⟩ := mem_filter.mp hp
  replace hp := mem_powerset.mp hp
  unfold good at inv
  have extend (A : Finset V) (ha : A ⊆ U) (dis : Disjoint A P) (pos : 0 < A.card)
      (step : A.card * ρ ≤ w (A ∪ P) - w P) : False := by
    have ok : good (A ∪ P) := by
      unfold good
      rw [card_union_of_disjoint dis, Nat.cast_add]
      linarith
    have h := large (A ∪ P) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset ha hp), ok⟩)
    rw [card_union_of_disjoint dis] at h
    omega
  let S := U \ P
  have hs : S ⊆ U := sdiff_subset
  have ds : Disjoint S P := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have small : S.card < g := by
    by_contra! h
    obtain ⟨A, as, ca⟩ := exists_subset_card_eq h
    have ha := as.trans hs
    have da := ds.mono_left as
    obtain ⟨z, hz, za, cost⟩ := hbad A ha ca
    by_cases zp : z ∈ P
    · apply extend A ha da (by omega)
      have h := hinc A {z} P (singleton_subset_iff.mpr zp) hp ha da
      rw [union_comm A {z}, singleton_union] at h
      rw [ca]
      linarith [hsafe z hz, nonneg A ha]
    · have hu := insert_subset_iff.mpr ⟨hz, ha⟩
      have dis := disjoint_insert_left.mpr ⟨zp, da⟩
      apply extend (insert z A) hu dis (card_pos.mpr (insert_nonempty z A))
      have h := hinc (insert z A) ∅ P (empty_subset P) hp hu dis
      rw [union_empty, hzero] at h
      rw [card_insert_of_notMem za, ca, Nat.cast_add, Nat.cast_one]
      linarith [nonneg A ha]
  -- For a nonempty remainder, pad it to g points and use the reserve w Y.
  have full : S ∪ P = U := sdiff_union_of_subset hp
  have cards : (S.card : R) + P.card = U.card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint ds, full]
  have remaining : S.card * ρ ≤ w U - w P + w Y := by
    by_cases empty : S = ∅
    · rw [empty, card_empty, Nat.cast_zero, zero_mul]
      linarith [hmono hp (Subset.refl _), nonneg Y hy]
    obtain ⟨A, sa, ha, ca⟩ := exists_subsuperset_card_eq hs small.le hm.le
    obtain ⟨z, hz, za, cost⟩ := hbad A ha ca
    let T := insert z (A \ S)
    have inside (v : V) (hv : v ∈ U) (vn : v ∉ S) : v ∈ P :=
      by_contra fun h => vn (mem_sdiff.mpr ⟨hv, h⟩)
    have tp : T ⊆ P := by
      refine insert_subset_iff.mpr ⟨inside z hz (fun h => za (sa h)), fun v hv => ?_⟩
      obtain ⟨va, vn⟩ := mem_sdiff.mp hv
      exact inside v (ha va) vn
    have ct : T.card ≤ g := by
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      rw [show T = insert z (A \ S) from rfl, card_insert_of_notMem (fun h => za (sdiff_subset h)),
        card_sdiff_of_subset sa, ca]
      omega
    obtain ⟨B, tb, hb, cb⟩ := exists_subsuperset_card_eq (tp.trans hp) ct hm.le
    have reserve := (hmono tb hb).trans (best B (mem_powersetCard.mpr ⟨hb, cb⟩))
    have step := hinc S T P tp hp hs ds
    have eq : S ∪ T = insert z A := by rw [show T = _ from rfl, union_insert, union_sdiff_of_subset sa]
    rw [eq, full] at step
    have bound := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small.le) hr
    linarith [nonneg A ha]
  rw [← cards]
  linarith

/-- Failure at each smaller suffix forces the displayed lower bound.
The singleton hypothesis may be non-strict. -/
theorem suffix_loss (U : Finset V) (w : Finset V → R) (g : ℕ) (δ α : R)
    (hg : 0 < g) (hm : g < U.card) (hd : 0 ≤ δ) (ha : 0 ≤ α)
    (hzero : w ∅ = 0) (hmono : ∀ ⦃S T : Finset V⦄, S ⊆ T → T ⊆ U → w S ≤ w T)
    (hinc : ∀ S T P : Finset V, T ⊆ P → P ⊆ U → S ⊆ U → Disjoint S P →
      w (S ∪ T) - w T ≤ w (S ∪ P) - w P)
    (hsafe : ∀ x ∈ U, w {x} ≤ δ)
    (hbad : ∀ Y : Finset V, Y ⊆ U → Y.card = g →
      ∃ x ∈ U, x ∉ Y ∧ δ + α ≤ w (insert x Y) - w Y) :
    min ((U.card : R) * δ) (δ + ((U.card : R) - 1) * α / g) ≤
        δ + α + ((U.card : R) - g - 1) * min δ (α / g) ∧
    δ + α + ((U.card : R) - g - 1) * min δ (α / g) ≤ w U := by
  have pos : (0 : R) < g := Nat.cast_pos.mpr hg
  exact ⟨rate_bound U.card g δ α hg,
    processed U w g δ α _ hg hm hd (le_min hd (div_nonneg ha pos.le))
      (min_le_left _ _) ((le_div_iff₀ pos).mp (min_le_right _ _)) hzero hmono hinc hsafe hbad⟩

end Stars
