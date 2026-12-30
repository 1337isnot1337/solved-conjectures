import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# The finite window test of `PROOF.md`, Section 1

The definitions `window`, `Choices`, `Component` and `Beats` transcribe Steps 1–4 of the
finite test (they agree with the formal reading of the test used by the prove2me mission
`bugeaud-lacunary-irrationality`).

* `window n m H` is `W(m,H) = {n_j : m/H < n_j ≤ H m}`.
* `Choices W S c m H`: `S` is the set of shifts (it contains `0`, has at most `H`
  elements, each shift `s` satisfies `s ≤ m - m/H` and is a signed sum of at most `H`
  elements of `W`), `c s` is a nonzero integer of absolute value at most `H` for `s ∈ S`,
  and the leading part check `|∑_{s ≤ H} c_s 2^(H-s)| ≥ 2^(H-1)` holds.
* `Component U H l r`: `[l, r]` is a group of Step 3, i.e. a maximal run of the position set
  `U` whose consecutive gaps are at most `H`.
* `Beats n m H y`: the score `T_H(m)` (capped at `H m`) is greater than `y m`; that is,
  `y m < H m` and some choice has every surviving group starting past `m` start past `y m`.
  Contributions are summed over pairs, so multiplicities are retained.

The lemmas show that groups exist, are unique, and have diameter at most `H * |U|`.
-/

namespace BugeaudLacunaryIrrationality

open Finset

open scoped Classical in
/-- `W(m, H) = {n_j : m / H < n_j ≤ H m}`. -/
noncomputable def window (n : ℕ → ℕ) (m H : ℕ) : Finset ℕ :=
  (Finset.range (H * m + 1)).filter fun x => m < H * x ∧ x ∈ Set.range n

/-- Steps 1 and 2 of the finite test. -/
def Choices (W S : Finset ℕ) (c : ℕ → ℤ) (m H : ℕ) : Prop :=
  0 ∈ S ∧ S.card ≤ H ∧
  (∀ s ∈ S, H * s + m ≤ H * m ∧ c s ≠ 0 ∧ (c s).natAbs ≤ H ∧
    ∃ (l : ℕ) (f : Fin l → ℤ), l ≤ H ∧ (∀ i, (f i).natAbs ∈ W) ∧
      (s : ℤ) = ∑ i, f i) ∧
  (2 : ℤ) ^ (H - 1) ≤ |∑ s ∈ S.filter (· ≤ H), c s * 2 ^ (H - s)|

/-- `[l, r]` is a group: a maximal run of `U` with consecutive gaps at most `H`. -/
def Component (U : Finset ℕ) (H l r : ℕ) : Prop :=
  l ≤ r ∧ l ∈ U ∧ r ∈ U ∧
  (∀ u ∈ U, u < l → u + H < l) ∧ (∀ u ∈ U, r < u → r + H < u) ∧
  ∀ u ∈ U, l ≤ u → u < r → ∃ v ∈ U, u < v ∧ v ≤ u + H ∧ v ≤ r

/-- The score `T_H(m)` exceeds `y m` (Steps 3 and 4 of the finite test). -/
def Beats (n : ℕ → ℕ) (m H : ℕ) (y : ℝ) : Prop :=
  let W := window n m H
  y * m < (H : ℝ) * m ∧ ∃ (S : Finset ℕ) (c : ℕ → ℤ), Choices W S c m H ∧
    ∀ l r, Component ((S ×ˢ W).image fun p => p.1 + p.2) H l r → m < l →
      (∑ p ∈ (S ×ˢ W).filter (fun p => l ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r),
        c p.1 * 2 ^ (r - (p.1 + p.2))) ≠ 0 → y * m < (l : ℝ)

/-- Two groups containing a common point coincide. -/
theorem Component.unique {U : Finset ℕ} {H l r l' r' u : ℕ} (h : Component U H l r)
    (h' : Component U H l' r') (hu : l ≤ u ∧ u ≤ r) (hu' : l' ≤ u ∧ u ≤ r') :
    l = l' ∧ r = r' := by
  obtain ⟨hlr, hl, hr, hgl, hgr, hch⟩ := h
  obtain ⟨hlr', hl', hr', hgl', hgr', hch'⟩ := h'
  have hrr : r = r' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨v, hv, h1, h2, -⟩ := hch' r hr (by omega) hlt
      have := hgr v hv h1; omega
    · obtain ⟨v, hv, h1, h2, -⟩ := hch r' hr' (by omega) hlt
      have := hgr' v hv h1; omega
  refine ⟨?_, hrr⟩
  -- the left ends
  have key : ∀ {a b a' b' : ℕ}, a < a' → a' ≤ b → a ∈ U → b ∈ U →
      (∀ u ∈ U, a ≤ u → u < b → ∃ v ∈ U, u < v ∧ v ≤ u + H ∧ v ≤ b) →
      (∀ u ∈ U, u < a' → u + H < a') → False := by
    intro a b a' b' hlt hle ha hb hchain hgap
    set A := U.filter fun w => a ≤ w ∧ w < a'
    have hA : A.Nonempty := ⟨a, by simp [A, ha, hlt]⟩
    set v := A.max' hA
    have hvA : v ∈ A := A.max'_mem hA
    simp only [A, Finset.mem_filter] at hvA
    obtain ⟨w, hw, h1, h2, h3⟩ := hchain v hvA.1 hvA.2.1 (by omega)
    by_cases hwa : w < a'
    · have : w ≤ v := A.le_max' w (by simp [A, hw, hwa]; omega)
      omega
    · have := hgap v hvA.1 hvA.2.2; omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key (b' := r') hlt (by omega) hl hr hch hgl'
  · exact key (b' := r) hlt (by omega) hl' hr' hch' hgl

/-- Every point of `U` lies in a group. -/
theorem Component.exists {U : Finset ℕ} (H : ℕ) {u : ℕ} (hu : u ∈ U) :
    ∃ l r, Component U H l r ∧ l ≤ u ∧ u ≤ r := by
  have hne : U.Nonempty := ⟨u, hu⟩
  set R := U.filter fun v => u ≤ v ∧ ∀ w ∈ U, v < w → v + H < w
  have hR : R.Nonempty := by
    refine ⟨U.max' hne, ?_⟩
    simp only [R, Finset.mem_filter]
    refine ⟨U.max'_mem hne, U.le_max' u hu, fun w hw hlt => ?_⟩
    have := U.le_max' w hw; omega
  set L := U.filter fun v => v ≤ u ∧ ∀ w ∈ U, w < v → w + H < v
  have hL : L.Nonempty := by
    refine ⟨U.min' hne, ?_⟩
    simp only [L, Finset.mem_filter]
    refine ⟨U.min'_mem hne, U.min'_le u hu, fun w hw hlt => ?_⟩
    have := U.min'_le w hw; omega
  set r := R.min' hR
  set l := L.max' hL
  have hrR : r ∈ R := R.min'_mem hR
  have hlL : l ∈ L := L.max'_mem hL
  simp only [R, L, Finset.mem_filter] at hrR hlL
  refine ⟨l, r, ⟨by omega, hlL.1, hrR.1, hlL.2.2, hrR.2.2, ?_⟩, hlL.2.1, hrR.2.1⟩
  intro w hw hlw hwr
  by_cases hwu : u ≤ w
  · have hnot : w ∉ R := fun hwR => by have := R.min'_le w hwR; omega
    simp only [R, Finset.mem_filter, not_and, not_forall, not_lt] at hnot
    obtain ⟨v, hv, h1, h2⟩ := hnot hw hwu
    by_cases hvr : v ≤ r
    · exact ⟨v, hv, h1, h2, hvr⟩
    · exact ⟨r, hrR.1, hwr, by omega, le_rfl⟩
  · push Not at hwu
    set Z := U.filter fun z => w < z
    have hZ : Z.Nonempty := ⟨u, by simp [Z, hu, hwu]⟩
    set z := Z.min' hZ
    have hzZ : z ∈ Z := Z.min'_mem hZ
    simp only [Z, Finset.mem_filter] at hzZ
    have hzu : z ≤ u := Z.min'_le u (by simp [Z, hu, hwu])
    by_cases hzH : z ≤ w + H
    · exact ⟨z, hzZ.1, hzZ.2, hzH, by omega⟩
    · exfalso
      have hnot : z ∉ L := fun hzL => by have := L.le_max' z hzL; omega
      simp only [L, Finset.mem_filter, not_and, not_forall, not_lt] at hnot
      obtain ⟨y, hy, h1, h2⟩ := hnot hzZ.1 hzu
      have hyw : y ≤ w := by
        by_contra hc
        have := Z.min'_le y (by simp [Z, hy]; omega)
        omega
      omega

/-- A group has diameter at most `H * |U|`. -/
theorem Component.diam_le {U : Finset ℕ} {H l r : ℕ} (h : Component U H l r) :
    r ≤ l + H * U.card := by
  obtain ⟨hlr, hl, hr, -, -, hch⟩ := h
  have hsub : Finset.Ico l r ⊆ U.biUnion fun v => Finset.Ico v (v + H) := by
    intro z hz
    rw [Finset.mem_Ico] at hz
    set A := U.filter fun w => l ≤ w ∧ w ≤ z
    have hA : A.Nonempty := ⟨l, by simp [A, hl]; omega⟩
    set v := A.max' hA
    have hvA : v ∈ A := A.max'_mem hA
    simp only [A, Finset.mem_filter] at hvA
    obtain ⟨w, hw, h1, h2, h3⟩ := hch v hvA.1 hvA.2.1 (by omega)
    have hwz : z < w := by
      by_contra hc
      have := A.le_max' w (by simp [A, hw]; omega)
      omega
    rw [Finset.mem_biUnion]
    exact ⟨v, hvA.1, by rw [Finset.mem_Ico]; omega⟩
  have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Nat.card_Ico, add_tsub_cancel_left, Finset.sum_const, smul_eq_mul] at this
  rw [mul_comm] at this
  omega

end BugeaudLacunaryIrrationality
