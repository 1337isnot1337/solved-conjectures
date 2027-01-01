import Conjectures.MinimalSpanningForests.FreeWords
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The free product of two groups of order three

`C` is the free product `⟨η⟩ * ⟨η'⟩`. The letter `ltr true u` is a power of `η` and `ltr false u` is
a power of `η'`. `len g` is the number of syllables of `g`, and `pt t g` is the first syllable if it
has the type `t`, and `1` otherwise. `cc` is the element `c = η η'`.
-/

open Monoid Monoid.CoprodI
open MinimalSpanningForests (FP ltr idx len idx_one idx_cons len_cons idx_ltr fp_induction fp_cases
  idx_eq_none ltr_eq_one idx_mul_ltr)

namespace UniquenessThresholdSpanningTrees

section Generic

open scoped Classical

variable {ι M : Type*} [Group M]

lemma len_one : len (1 : FP ι M) = 0 := by
  have h : Word.equiv (1 : FP ι M) = Word.empty := by
    have := MinimalSpanningForests.equiv_prod (ι := ι) (M := M) Word.empty
    rwa [Word.prod_empty] at this
  rw [len, h]; rfl

/-- The first syllable, if it has the type `t`. -/
noncomputable def pt (t : ι) (g : FP ι M) : M := (Word.equivPair t (Word.equiv g)).head

lemma pt_ltr_mul (t : ι) (u : M) (g : FP ι M) : pt t (ltr t u * g) = u * pt t g := by
  have h : Word.equiv (ltr t u * g) = CoprodI.of (M := fun _ : ι ↦ M) (i := t) u • Word.equiv g :=
    mul_smul (CoprodI.of (M := fun _ : ι ↦ M) (i := t) u) g (Word.empty (M := fun _ : ι ↦ M))
  rw [pt, h, Word.equivPair_smul_same]; rfl

lemma pt_of_idx {t : ι} {g : FP ι M} (h : idx g ≠ some t) : pt t g = 1 := by
  rw [pt, Word.equivPair_eq_of_fstIdx_ne h]

lemma len_eq_zero {g : FP ι M} : len g = 0 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, len_one]⟩
  rcases fp_cases g with h1 | ⟨i, m, w, h1, h2, rfl⟩
  · exact h1
  · rw [len_cons h1 h2] at h; omega

lemma len_ltr {t : ι} {u : M} (hu : u ≠ 1) : len (ltr t u : FP ι M) = 1 := by
  have := len_cons (i := t) hu (w := (1 : FP ι M)) (by simp)
  rwa [mul_one, len_one] at this

lemma len_ltr_le (t : ι) (u : M) : len (ltr t u : FP ι M) ≤ 1 := by
  by_cases hu : u = 1
  · rw [hu, map_one, len_one]; omega
  · rw [len_ltr hu]

lemma len_ltr_mul_le (t : ι) (u : M) (g : FP ι M) : len (ltr t u * g) ≤ len g + 1 := by
  by_cases hu : u = 1
  · rw [hu, map_one, one_mul]; omega
  by_cases hi : idx g = some t
  · rcases fp_cases g with rfl | ⟨i, m, w, h1, h2, rfl⟩
    · simp at hi
    · rw [idx_cons h1 h2] at hi
      obtain rfl := Option.some.inj hi
      rw [← mul_assoc, ← map_mul, len_cons h1 h2]
      by_cases h : u * m = 1
      · rw [h, map_one, one_mul]; omega
      · rw [len_cons h h2]; omega
  · rw [len_cons hu hi]

lemma len_mul_le (g h : FP ι M) : len (g * h) ≤ len g + len h := by
  induction g using fp_induction with
  | h1 => rw [one_mul, len_one]; omega
  | h2 i m w h1 h2 ih =>
    rw [mul_assoc, len_cons h1 h2]
    have := len_ltr_mul_le i m (w * h)
    omega

private lemma len_inv_le (g : FP ι M) : len g⁻¹ ≤ len g := by
  induction g using fp_induction with
  | h1 => rw [inv_one]
  | h2 i m w h1 h2 ih =>
    rw [mul_inv_rev, ← map_inv, len_cons h1 h2]
    have := len_mul_le w⁻¹ (ltr i m⁻¹)
    have := len_ltr_le i m⁻¹
    omega

lemma len_inv (g : FP ι M) : len g⁻¹ = len g :=
  le_antisymm (len_inv_le g) (by have := len_inv_le g⁻¹; rwa [inv_inv] at this)

lemma len_mul_ltr {g : FP ι M} {t : ι} {u : M} (hu : u ≠ 1) (h : idx g⁻¹ ≠ some t) :
    len (g * ltr t u) = len g + 1 := by
  rw [← len_inv, mul_inv_rev, ← map_inv, len_cons (inv_ne_one.2 hu) h, len_inv]

@[simp] lemma pt_one (t : ι) : pt t (1 : FP ι M) = 1 := pt_of_idx (by simp)

@[simp] lemma pt_ltr (t : ι) (u : M) : pt t (ltr t u : FP ι M) = u := by
  have := pt_ltr_mul t u 1
  rwa [mul_one, pt_one, mul_one] at this

lemma idx_of_pt {t : ι} {g : FP ι M} (h : pt t g ≠ 1) : idx g = some t := by
  by_contra h'; exact h (pt_of_idx h')

lemma pt_ne_one_iff {t : ι} {g : FP ι M} : pt t g ≠ 1 ↔ idx g = some t := by
  refine ⟨idx_of_pt, fun h ↦ ?_⟩
  rcases fp_cases g with rfl | ⟨i, m, w, h1, h2, rfl⟩
  · simp at h
  · rw [idx_cons h1 h2] at h
    obtain rfl := Option.some.inj h
    rwa [pt_ltr_mul, pt_of_idx h2, mul_one]

lemma pt_ltr_ne {s t : ι} (h : s ≠ t) (u : M) : pt t (ltr s u : FP ι M) = 1 := by
  refine pt_of_idx ?_
  by_cases hu : u = 1
  · rw [hu, map_one, idx_one]; exact Option.some_ne_none _ |>.symm
  · rw [idx_ltr hu]; exact fun e ↦ h (Option.some.inj e)

private lemma pt_cons_ne {t i : ι} (hi : i ≠ t) {m : M} (hm : m ≠ 1) {w : FP ι M}
    (hw : idx w ≠ some i) (s : ι) (u : M) : pt t (ltr i m * w * ltr s u) = 1 := by
  refine pt_of_idx ?_
  have h1 : ltr i m * w ≠ 1 := fun h ↦ by
    have := idx_cons hm hw; rw [h, idx_one] at this; cases this
  by_cases h2 : ltr i m * w * ltr s u = 1
  · rw [h2, idx_one]; exact (Option.some_ne_none _).symm
  · rw [idx_mul_ltr h1 h2, idx_cons hm hw]; exact fun e ↦ hi (Option.some.inj e)

/-- A letter of the other type at the end does not change the first syllable of type `t`. -/
lemma pt_mul_ne {s t : ι} (h : s ≠ t) (g : FP ι M) (u : M) : pt t (g * ltr s u) = pt t g := by
  induction g using fp_induction with
  | h1 => rw [one_mul, pt_ltr_ne h, pt_one]
  | h2 i m w h1 h2 ih =>
    by_cases hi : i = t
    · subst hi; rw [mul_assoc, pt_ltr_mul, pt_ltr_mul, ih]
    · rw [pt_cons_ne hi h1 h2, pt_of_idx]
      rw [idx_cons h1 h2]; exact fun e ↦ hi (Option.some.inj e)

/-- A letter of type `t` at the end changes the first syllable of type `t` only if the word is a
single letter. -/
lemma pt_mul_eq {t : ι} {g : FP ι M} (hg : ∀ v, g ≠ ltr t v) (u : M) :
    pt t (g * ltr t u) = pt t g := by
  induction g using fp_induction with
  | h1 => exact (hg 1 (map_one _).symm).elim
  | h2 i m w h1 h2 ih =>
    by_cases hi : i = t
    · subst hi
      rw [mul_assoc, pt_ltr_mul, pt_ltr_mul, ih]
      intro v hv
      by_cases h : v = 1
      · refine hg m ?_; rw [hv, h, map_one, mul_one]
      · rw [hv, idx_ltr h] at h2; exact h2 rfl
    · rw [pt_cons_ne hi h1 h2, pt_of_idx]
      rw [idx_cons h1 h2]; exact fun e ↦ hi (Option.some.inj e)

/-! ## Induction from the right -/

/-- Induction on the number of letters, appending letters on the right. -/
lemma c_induction {P : FP ι M → Prop} (h1 : P 1) (h2 : ∀ g t u, P g → P (g * ltr t u)) : ∀ g, P g := by
  have key : ∀ g : FP ι M, ∀ h, P h → P (h * g) := by
    intro g
    induction g using fp_induction with
    | h1 => intro h hh; rwa [mul_one]
    | h2 i m w _ _ ih => intro h hh; rw [← mul_assoc]; exact ih _ (h2 _ _ _ hh)
  intro g
  have := key g 1 h1
  rwa [one_mul] at this


end Generic

/-- The cyclic group of order three. -/
abbrev Z3 := Multiplicative (ZMod 3)

/-- The generator of the cyclic group of order three. -/
def gn : Z3 := Multiplicative.ofAdd 1

/-- The free product of two groups of order three. -/
abbrev C := FP Bool Z3

lemma z3_cases (u : Z3) : u = 1 ∨ u = gn ∨ u = gn⁻¹ := by revert u; decide

lemma gn_ne_one : gn ≠ 1 := by decide

lemma gn_ne_inv : gn ≠ gn⁻¹ := by decide

/-- The element `c = η η'`. -/
noncomputable def cc : C := ltr true gn * ltr false gn

/-! ## Powers of `c` -/

lemma cc_pow_succ (n : ℕ) : pt true (cc ^ (n + 1)) = gn ∧ idx (cc ^ (n + 1)) = some true := by
  have key : ∀ w : C, idx w ≠ some false → pt true (cc * w) = gn ∧ idx (cc * w) = some true := by
    intro w hw
    have h1 := idx_cons gn_ne_one hw
    have h2 : idx (ltr false gn * w) ≠ some true := by rw [h1]; decide
    rw [cc, mul_assoc]
    exact ⟨by rw [pt_ltr_mul, pt_of_idx h2, mul_one], idx_cons gn_ne_one h2⟩
  induction n with
  | zero => rw [pow_succ']; exact key _ (by simp)
  | succ n ih => rw [pow_succ']; exact key _ (by rw [ih.2]; decide)

lemma cc_inv_pow_succ (n : ℕ) :
    pt false (cc⁻¹ ^ (n + 1)) = gn⁻¹ ∧ idx (cc⁻¹ ^ (n + 1)) = some false := by
  have key : ∀ w : C, idx w ≠ some true →
      pt false (cc⁻¹ * w) = gn⁻¹ ∧ idx (cc⁻¹ * w) = some false := by
    intro w hw
    have h1 := idx_cons (inv_ne_one.2 gn_ne_one) hw
    have h2 : idx (ltr true gn⁻¹ * w) ≠ some false := by rw [h1]; decide
    rw [cc, mul_inv_rev, ← map_inv, ← map_inv, mul_assoc]
    exact ⟨by rw [pt_ltr_mul, pt_of_idx h2, mul_one], idx_cons (inv_ne_one.2 gn_ne_one) h2⟩
  induction n with
  | zero => rw [pow_succ']; exact key _ (by simp)
  | succ n ih => rw [pow_succ']; exact key _ (by rw [ih.2]; decide)

lemma cc_zpow_cases (k : ℤ) : cc ^ k = 1 ∧ k = 0 ∨
    (0 < k ∧ pt true (cc ^ k) = gn ∧ idx (cc ^ k) = some true) ∨
    (k < 0 ∧ pt false (cc ^ k) = gn⁻¹ ∧ idx (cc ^ k) = some false) := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · right; right
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact ⟨h, cc_inv_pow_succ n⟩
  · left; simp
  · right; left
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [zpow_natCast]
    exact ⟨h, cc_pow_succ n⟩

lemma cc_zpow_eq_one {k : ℤ} (h : cc ^ k = 1) : k = 0 := by
  rcases cc_zpow_cases k with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, h'⟩
  · exact h'
  · rw [h, idx_one] at h'; cases h'
  · rw [h, idx_one] at h'; cases h'

lemma cc_zpow_injective : Function.Injective fun k : ℤ ↦ cc ^ k := fun a b h ↦ by
  have : cc ^ (a - b) = 1 := by rw [zpow_sub]; exact mul_inv_eq_one.2 h
  have := cc_zpow_eq_one this; omega

instance {ι M : Type*} [Group M] [Countable ι] [Countable M] : Countable (FP ι M) := by
  have : Countable (FreeMonoid ((_ : ι) × M)) :=
    inferInstanceAs (Countable (List ((_ : ι) × M)))
  exact Quotient.countable

end UniquenessThresholdSpanningTrees
