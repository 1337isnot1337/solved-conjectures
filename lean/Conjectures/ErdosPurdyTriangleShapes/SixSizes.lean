import Mathlib.Tactic.IntervalCases
import Conjectures.ErdosPurdyTriangleShapes.Sizes

/-!
# Optimal sizes of three circles

For `n = 12 k + J` with `|J| ≤ 6` sizes `4 k + b i` are compared through the coefficient of `4 k` and
the constant term of the score.  Only finitely many deviations `b` matter.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

/-- The defect modulo four on integers. -/
def eZ (b : ℤ) : ℤ := if 4 ∣ b then 0 else 1

/-- The linear coefficient of the score. -/
def cf (b : Fin 3 → ℤ) : ℤ := b 0 * b 1 + b 0 * b 2 + b 1 * b 2 - 2 * (eZ (b 0) + eZ (b 1) + eZ (b 2))

/-- The constant term of the score. -/
def kf (b : Fin 3 → ℤ) : ℤ := 2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) + b 0 * b 1 * b 2 -
  (eZ (b 0) * (b 1 + b 2) + eZ (b 1) * (b 0 + b 2) + eZ (b 2) * (b 0 + b 1))

/-- The internal triangles on integers. -/
def iE (x : ℤ) : ℤ := 4 * (x / 12) + max 0 (x % 12 - 8)

/-- The part of the score that depends only on `m = 4 k` and `J`. -/
def base (m J : ℤ) : ℤ := m ^ 3 + (6 + J) * m ^ 2 + 4 * J * m

/-- The deviations of the balanced sizes. -/
def bZ (J : ℤ) (i : Fin 3) : ℤ := 2 * ((J + 6) / 6) - 2 +
  if (i : ℤ) < (J + 6) % 6 / 2 then 2 else if (i : ℤ) < (J + 6) % 6 / 2 + J % 2 then 1 else 0

lemma bZ_sum {J : ℤ} (hJ : -6 ≤ J ∧ J ≤ 6) : bZ J 0 + bZ J 1 + bZ J 2 = J := by
  obtain ⟨h1, h2⟩ := hJ
  interval_cases J <;> decide

lemma balanced_cast {n : ℕ} {k J : ℤ} (hn : (n : ℤ) = 12 * k + J)
    (i : Fin 3) : (balanced 3 n i : ℤ) = 4 * k + bZ J i := by
  unfold balanced bZ
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
  push_cast
  split_ifs <;> omega

lemma internal_cast {x : ℕ} {a : ℤ} (h : (x : ℤ) = a) : (internalEquilaterals x : ℤ) = iE a := by
  subst h
  unfold internalEquilaterals iE
  omega

lemma eps_cast {x : ℕ} {k b : ℤ} (h : (x : ℤ) = 4 * k + b) : eps x = eZ b := by
  unfold eps eZ
  split_ifs <;> omega

lemma iE_shift (k b : ℤ) : iE (4 * k + b) = 4 * (k / 3) + iE (4 * (k % 3) + b) := by
  unfold iE; omega

/-- The score in terms of the deviations. -/
lemma score_six {n : ℕ} {k J : ℤ} (hn : (n : ℤ) = 12 * k + J) {u : Fin 3 → ℕ} {b : Fin 3 → ℤ}
    (hu : ∀ i, (u i : ℤ) = 4 * k + b i) (hb : b 0 + b 1 + b 2 = J) (t : ℤ) :
    (n : ℤ) ^ 3 + ∑ i, gz t n (u i) = 6 * (base (4 * k) J + cf b * (4 * k) + kf b +
      t * (iE (4 * k + b 0) + iE (4 * k + b 1) + iE (4 * k + b 2))) := by
  rw [Fin.sum_univ_three]
  unfold gz
  rw [internal_cast (hu 0), internal_cast (hu 1), internal_cast (hu 2), eps_cast (hu 0),
    eps_cast (hu 1), eps_cast (hu 2), hu, hu, hu, hn, ← hb]
  unfold base cf kf
  ring

/-- The finite comparison of deviations. -/
lemma finite_best : ∀ J ∈ Icc (-6 : ℤ) 6, ∀ x ∈ Icc (-6 : ℤ) 6, ∀ y ∈ Icc (-6 : ℤ) 6,
    -6 ≤ J - x - y → J - x - y ≤ 6 →
    cf ![x, y, J - x - y] < cf (bZ J) ∨ (cf ![x, y, J - x - y] = cf (bZ J) ∧
      ((∃ e : Equiv.Perm (Fin 3), ∀ i, ![x, y, J - x - y] i = bZ J (e i)) ∨
        (kf ![x, y, J - x - y] < kf (bZ J) ∧ ∀ s ∈ Icc (0 : ℤ) 2,
          kf ![x, y, J - x - y] + (iE (4 * s + x) + iE (4 * s + y) + iE (4 * s + (J - x - y))) <
            kf (bZ J) + (iE (4 * s + bZ J 0) + iE (4 * s + bZ J 1) + iE (4 * s + bZ J 2))))) := by
  decide +kernel

lemma kf_bound {b : Fin 3 → ℤ} (h : ∀ i, -6 ≤ b i ∧ b i ≤ 6) : -1000 ≤ kf b ∧ kf b ≤ 1000 := by
  have e : ∀ x, eZ x = 0 ∨ eZ x = 1 := fun x => by unfold eZ; split_ifs <;> simp
  have prod : ∀ x y : ℤ, -6 ≤ x ∧ x ≤ 6 → -6 ≤ y ∧ y ≤ 6 → -36 ≤ x * y ∧ x * y ≤ 36 := by
    intro x y hx hy
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1),
      mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.2),
      mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.1),
      mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2)]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have p1 := prod _ _ h0 h1
  have p2 := prod _ _ h0 h2
  have p3 := prod _ _ h1 h2
  have p4 : -216 ≤ b 0 * b 1 * b 2 ∧ b 0 * b 1 * b 2 ≤ 216 := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 p1.1) (sub_nonneg.2 h2.1),
      mul_nonneg (sub_nonneg.2 p1.1) (sub_nonneg.2 h2.2),
      mul_nonneg (sub_nonneg.2 p1.2) (sub_nonneg.2 h2.1),
      mul_nonneg (sub_nonneg.2 p1.2) (sub_nonneg.2 h2.2)]
  unfold kf
  rcases e (b 0) with a | a <;> rcases e (b 1) with c | c <;> rcases e (b 2) with d | d <;>
    rw [a, c, d] <;> constructor <;> linarith

lemma bZ_bound {J : ℤ} (hJ : -6 ≤ J ∧ J ≤ 6) (i : Fin 3) : -6 ≤ bZ J i ∧ bZ J i ≤ 6 := by
  unfold bZ; split_ifs <;> omega

lemma iE_bound {s b : ℤ} (hs : 0 ≤ s ∧ s ≤ 2) (hb : -6 ≤ b ∧ b ≤ 6) :
    -4 ≤ iE (4 * s + b) ∧ iE (4 * s + b) ≤ 4 := by unfold iE; omega

/-- Every size is `4 k + J` with `|J|` at most six. -/
lemma exists_kJ (n : ℕ) : ∃ k J : ℤ, (n : ℤ) = 12 * k + J ∧ -6 ≤ J ∧ J ≤ 6 :=
  ⟨(n + 6) / 12, n - 12 * ((n + 6) / 12), by ring, by omega, by omega⟩

/-- The best sizes of three circles. -/
theorem Best.balanced_of_three {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 1) {n : ℕ} {u : Fin 3 → ℕ}
    (hu : Best t n u) (hn : 10000 ≤ n) : ∃ e : Equiv.Perm (Fin 3), u = balanced 3 n ∘ e := by
  obtain ⟨k, J, hnk, hJ⟩ := exists_kJ n
  set b : Fin 3 → ℤ := fun i => u i - 4 * k with hbdef
  have hub : ∀ i, (u i : ℤ) = 4 * k + b i := fun i => by rw [hbdef]; ring
  have hsum : b 0 + b 1 + b 2 = J := by
    have h1 : (∑ i, (u i : ℤ)) = n := by rw [← hu.1]; push_cast; rfl
    rw [Fin.sum_univ_three, hub, hub, hub] at h1
    linarith
  have hsp := hu.spread ht le_rfl (by omega)
  have hb : ∀ i, -6 ≤ b i ∧ b i ≤ 6 := by
    have a1 := hsp 0 1
    have a2 := hsp 0 2
    have a3 := hsp 1 0
    have a4 := hsp 1 2
    have a5 := hsp 2 0
    have a6 := hsp 2 1
    have c0 := hub 0
    have c1 := hub 1
    have c2 := hub 2
    intro i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases this with rfl | rfl | rfl <;> omega
  have hbal : ∑ i, balanced 3 n i = n := by
    have h1 : ((∑ i, balanced 3 n i : ℕ) : ℤ) = n := by
      push_cast
      rw [Fin.sum_univ_three, balanced_cast hnk, balanced_cast hnk, balanced_cast hnk, hnk]
      linarith [bZ_sum hJ]
    exact_mod_cast h1
  have hle := hu.2 _ hbal
  have s1 := score_six hnk hub hsum t
  have s2 := score_six hnk (balanced_cast hnk) (bZ_sum hJ) t
  have hcmp : cf (bZ J) * (4 * k) + kf (bZ J) +
      t * (iE (4 * k + bZ J 0) + iE (4 * k + bZ J 1) + iE (4 * k + bZ J 2)) ≤
      cf b * (4 * k) + kf b + t * (iE (4 * k + b 0) + iE (4 * k + b 1) + iE (4 * k + b 2)) := by
    linarith
  have hb' : b = ![b 0, b 1, J - b 0 - b 1] := by
    funext i; fin_cases i <;> simp; linarith
  have hfin := finite_best J (mem_Icc.2 hJ) (b 0) (mem_Icc.2 (hb 0)) (b 1) (mem_Icc.2 (hb 1))
    (by have := hb 2; omega) (by have := hb 2; omega)
  rw [← hb', show J - b 0 - b 1 = b 2 by linarith] at hfin
  have hmod : 0 ≤ k % 3 ∧ k % 3 ≤ 2 := by omega
  have ht' : t = 0 ∨ t = 1 := by omega
  rw [iE_shift k (b 0), iE_shift k (b 1), iE_shift k (b 2), iE_shift k (bZ J 0),
    iE_shift k (bZ J 1), iE_shift k (bZ J 2)] at hcmp
  rcases hfin with h | ⟨h, ⟨e, he⟩ | ⟨h1, h2⟩⟩
  · exfalso
    have c1 := kf_bound hb
    have c2 := kf_bound (bZ_bound hJ)
    have i0 := iE_bound hmod (hb 0)
    have i1 := iE_bound hmod (hb 1)
    have i2 := iE_bound hmod (hb 2)
    have j0 := iE_bound hmod (bZ_bound hJ 0)
    have j1 := iE_bound hmod (bZ_bound hJ 1)
    have j2 := iE_bound hmod (bZ_bound hJ 2)
    have h3 : (cf b + 1) * (4 * k) ≤ cf (bZ J) * (4 * k) :=
      mul_le_mul_of_nonneg_right h (by omega)
    rcases ht' with rfl | rfl <;> linarith
  · refine ⟨e, ?_⟩
    funext i
    have h1 := balanced_cast hnk (e i)
    have h2 := hub i
    rw [he i, ← h1] at h2
    exact_mod_cast h2
  · exfalso
    have h3 := h2 (k % 3) (mem_Icc.2 hmod)
    rw [h] at hcmp
    rcases ht' with rfl | rfl <;> linarith

/-- The balanced sizes are the only best ones, for every number of circles. -/
theorem best_iff {r : ℕ} {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 1) (hr : 3 ≤ r) {n : ℕ}
    (hn : max 10000 (100 * r) ≤ n) {u : Fin r → ℕ} :
    Best t n u ↔ ∃ e : Equiv.Perm (Fin r), u = balanced r n ∘ e := by
  have key : ∀ {u : Fin r → ℕ}, Best t n u → ∃ e : Equiv.Perm (Fin r), u = balanced r n ∘ e := by
    intro u hu
    rcases hr.eq_or_lt with h | h
    · subst h; exact hu.balanced_of_three ht (le_of_max_le_left hn)
    · exact hu.balanced_of_four ht h (le_of_max_le_right hn)
  refine ⟨key, ?_⟩
  rintro ⟨e, rfl⟩
  obtain ⟨v, hv⟩ := exists_best (r := r) (by omega) t n
  obtain ⟨e', he'⟩ := key hv
  have inv : ∀ (f : ℕ → ℤ) (e : Equiv.Perm (Fin r)),
      ∑ i, f ((balanced r n ∘ e) i) = ∑ i, f (balanced r n i) := fun f e =>
    Equiv.sum_comp e fun i => f (balanced r n i)
  have invN : ∀ e : Equiv.Perm (Fin r), ∑ i, (balanced r n ∘ e) i = ∑ i, balanced r n i := fun e =>
    Equiv.sum_comp e fun i => balanced r n i
  rw [he'] at hv
  refine ⟨by rw [invN, ← invN e']; exact hv.1, fun w hw => ?_⟩
  rw [inv (gz t n), ← inv (gz t n) e']
  exact hv.2 w hw

end ErdosPurdyTriangleShapes
