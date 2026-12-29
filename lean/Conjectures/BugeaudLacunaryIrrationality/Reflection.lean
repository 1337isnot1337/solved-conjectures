import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-!
# The gap bound (8) for reflected lists of normal indices (`EXAMPLES.md`, Section 2)

The combinatorial part of the reflection argument. Appending a term at position `p` to a
list `L` of normal indices adjoins `p - a` for every listed `a` with `2a < p` (rule (7));
`reflectStep L p` is the resulting list. We prove:

* `reflectStep_gap`: if `L` contains `0`, ends at `b < p`, and every listed `u < b` has a
  listed successor within `G`, then `reflectStep L p` ends at `p` and has every gap at most
  `max G (p - 2b)` (the extension argument, valid for any list ending at `b`);
* `reflectList_gap`: starting from `{0}` and appending `p_1 < p_2 < ⋯`, the list after `i`
  steps ends at `p_i` and has gaps at most `max({p_1} ∪ {p_{k+1} - 2 p_k : k < i})`, which is
  (8).

The algebraic fact (7) that the adjoined indices are normal (nonvanishing Hankel
determinants with independent coefficients) is not formalized.
-/

namespace BugeaudLacunaryIrrationality

open Finset

/-- Rule (7): adjoin `p - a` for every listed `a` with `2a < p`. -/
def reflectStep (L : Finset ℕ) (p : ℕ) : Finset ℕ :=
  L ∪ (L.filter fun a => 2 * a < p).image fun a => p - a

/-- Every listed `u` below the end `e` has a listed successor within `G`. -/
def GapsLe (L : Finset ℕ) (e G : ℕ) : Prop :=
  ∀ u ∈ L, u < e → ∃ v ∈ L, u < v ∧ v ≤ u + G

theorem reflectStep_gap {L : Finset ℕ} {b p G : ℕ} (h0 : 0 ∈ L) (hb : b ∈ L)
    (hle : ∀ a ∈ L, a ≤ b) (hbp : b < p) (hgap : GapsLe L b G) :
    0 ∈ reflectStep L p ∧ p ∈ reflectStep L p ∧ (∀ a ∈ reflectStep L p, a ≤ p) ∧
      GapsLe (reflectStep L p) p (max G (p - 2 * b)) := by
  have hmemR : ∀ a ∈ L, 2 * a < p → p - a ∈ reflectStep L p := fun a ha h2 =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, h2⟩, rfl⟩)
  have hmemL : ∀ a ∈ L, a ∈ reflectStep L p := fun a ha => Finset.mem_union_left _ ha
  refine ⟨hmemL 0 h0, by simpa using hmemR 0 h0 (by omega), ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact (hle a h).trans hbp.le
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h; omega
  -- the largest listed element below a threshold
  have hmax : ∀ x, 0 < x → ∃ a' ∈ L, a' < x ∧ ∀ w ∈ L, w < x → w ≤ a' := by
    intro x hx
    set A := L.filter fun w => w < x
    have hA : A.Nonempty := ⟨0, by simp [A, h0, hx]⟩
    exact ⟨A.max' hA, (Finset.mem_filter.1 (A.max'_mem hA)).1,
      (Finset.mem_filter.1 (A.max'_mem hA)).2,
      fun w hw hwx => A.le_max' w (by simp [A, hw, hwx])⟩
  intro u hu hup
  rcases Finset.mem_union.1 hu with huL | huR
  · by_cases hub : u < b
    · obtain ⟨v, hv, h1, h2⟩ := hgap u huL hub
      exact ⟨v, hmemL v hv, h1, by omega⟩
    · -- `u = b`: reflect the largest listed `a* < p - b`
      have hub' : u = b := le_antisymm (hle u huL) (not_lt.1 hub)
      subst hub'
      obtain ⟨a, ha, hlt, hmx⟩ := hmax (p - u) (by omega)
      have hau : a ≤ u := hle a ha
      refine ⟨p - a, hmemR a ha (by omega), by omega, ?_⟩
      by_cases hpu : u < p - u
      · have : u ≤ a := hmx u huL hpu
        omega
      · obtain ⟨w, hw, h1, h2⟩ := hgap a ha (by omega)
        have hw' : p - u ≤ w := by
          by_contra hc; have := hmx w hw (by omega); omega
        omega
  · obtain ⟨a, haF, rfl⟩ := Finset.mem_image.1 huR
    obtain ⟨ha, h2a⟩ := Finset.mem_filter.1 haF
    have ha0 : 0 < a := by omega
    obtain ⟨a', ha', hlt, hmx⟩ := hmax a ha0
    obtain ⟨w, hw, h1, h2⟩ := hgap a' ha' (by have := hle a ha; omega)
    have hwa : a ≤ w := by
      by_contra hc; have := hmx w hw (by omega); omega
    exact ⟨p - a', hmemR a' ha' (by omega), by omega, by omega⟩

/-- The list after appending `p 0 < p 1 < ⋯ < p i` to `{0}`. -/
def reflectList (p : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => reflectStep {0} (p 0)
  | i + 1 => reflectStep (reflectList p i) (p (i + 1))

/-- The bound `max({p_1} ∪ {p_{k+1} - 2 p_k : k < i})` of (8). -/
def gapBound (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0
  | i + 1 => max (gapBound p i) (p (i + 1) - 2 * p i)

/-- **(8) of `EXAMPLES.md`.** For positions `0 < p 0 < p 1 < ⋯`, the reflected list after
`i + 1` terms contains `0`, ends at `p i`, and every listed element below `p i` has a listed
successor within `gapBound p i`. -/
theorem reflectList_gap (p : ℕ → ℕ) (hp : StrictMono p) (hp0 : 0 < p 0) (i : ℕ) :
    0 ∈ reflectList p i ∧ p i ∈ reflectList p i ∧ (∀ a ∈ reflectList p i, a ≤ p i) ∧
      GapsLe (reflectList p i) (p i) (gapBound p i) := by
  induction i with
  | zero =>
    have h := reflectStep_gap (L := {0}) (b := 0) (p := p 0) (G := 0) (by simp) (by simp)
      (by simp) hp0 (by intro u hu hlt; simp at hu; omega)
    simpa [reflectList, gapBound] using h
  | succ i ih =>
    obtain ⟨h0, hb, hle, hg⟩ := ih
    have h := reflectStep_gap h0 hb hle (hp (Nat.lt_succ_self i)) hg
    simpa [reflectList, gapBound] using h

end BugeaudLacunaryIrrationality
