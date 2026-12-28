import Conjectures.FullStarMatching.Clone
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike

/-!
# Partitions of the center links

Lower degree bounds for an extremal covered system, the Andrásfai–Erdős–Sós theorem, and the
resulting partitions with their missing pairs.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Sys

variable {s m q : ℕ} {S : Sys (Fin s) (Fin m)}

theorem Ext.sum_dg_ge (hS : S.Ext q) (hq : 1 ≤ q) (hm : 0 < m) (x : Fin m) :
    s * lam q * m - 2 * S.W q / m - s - s * (s - 1) / 2 ≤ ∑ a, (dg (S.G a) x : ℝ) := by
  have h1 := hS.dH_ge hq hm x
  have h2 := ne_le_half (S.D x)
  rw [dH] at h1; push_cast at h1
  linarith

theorem sum_sqrt_le (hq : 1 ≤ q) (hS : S.Free q) :
    ∑ a, √(S.eps q a + 1) ≤ √(s * (S.W q + s)) := by
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin s)))
    (f := fun a => √(S.eps q a + 1))
  refine h.trans (le_of_eq ?_)
  rw [sum_congr rfl fun a _ => Real.sq_sqrt (by linarith [eps_nonneg hq hS a])]
  simp [sum_add_distrib, W]

theorem Ext.dg_ge (hS : S.Ext q) (hq : 2 ≤ q) (hm : 0 < m) (hW : S.W q ≤ s ^ 2 * m)
    (a : Fin s) (x : Fin m) :
    lam q * m - 3 * s ^ 2 - 2 * √(s * (S.W q + s)) ≤ dg (S.G a) x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : (1 : ℝ) ≤ s := by
    have : 0 < s := a.pos
    exact_mod_cast this
  have h1 := hS.sum_dg_ge (by omega) hm x
  have h2 : 2 * S.W q / m ≤ 2 * s ^ 2 := by
    rw [div_le_iff₀ hm']; linarith
  have h3 := sum_sqrt_le (by omega) hS.free
  have h4 : ∑ c ∈ univ.erase a, (dg (S.G c) x : ℝ) ≤
      ∑ c ∈ univ.erase a, (lam q * m + 2 * √(S.eps q c + 1)) :=
    sum_le_sum fun c _ => dg_le hq hS.free c x
  rw [← add_sum_erase _ _ (mem_univ a)] at h1 h3
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by exact_mod_cast hs), ← mul_sum] at h4
  have h5 : 0 ≤ √(S.eps q a + 1) := Real.sqrt_nonneg _
  push_cast at h4
  nlinarith

/-- Proper partitions of all center links into `q` parts. -/
def Proper (S : Sys (Fin s) (Fin m)) (c : Fin s → Fin m → Fin q) : Prop :=
  ∀ a x y, (S.G a).Adj x y → c a x ≠ c a y

theorem exists_proper (hq : 2 ≤ q) (hm : 0 < m) (hS : S.Free q)
    (h : ∀ a x, (3 * q - 4 : ℝ) * m < dg (S.G a) x * (3 * q - 1)) :
    ∃ c : Fin s → Fin m → Fin q, S.Proper c := by
  have : ∀ a, ∃ c : Fin m → Fin q, ∀ x y, (S.G a).Adj x y → c x ≠ c y := by
    intro a
    have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hc : (S.G a).Colorable q := by
      refine SimpleGraph.colorable_of_cliqueFree_lt_minDegree (free_G hS a) ?_
      obtain ⟨x, hx⟩ := (S.G a).exists_minimal_degree_vertex
      rw [hx, ← dg_eq, Fintype.card_fin, Nat.div_lt_iff_lt_mul (by omega)]
      have h1 := h a x
      have h2 : ((3 * q - 4 : ℕ) : ℝ) = 3 * q - 4 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : ((3 * q - 1 : ℕ) : ℝ) = 3 * q - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h2, ← h3] at h1
      exact_mod_cast h1
    obtain ⟨c⟩ := hc
    exact ⟨c, fun x y h => c.valid h⟩
  choose c hc using this
  exact ⟨c, hc⟩

/-- Missing cross pairs at `x`, over all centers. -/
noncomputable def wx (S : Sys (Fin s) (Fin m)) (c : Fin s → Fin m → Fin q) (x : Fin m) : ℕ :=
  ∑ a, miss (S.G a) (c a) x

/-- The sum of the squared deviations of the part sizes. -/
noncomputable def dev2 (c : Fin s → Fin m → Fin q) : ℝ := ∑ a, ∑ j, dev (c a) j ^ 2

theorem dev2_nonneg (c : Fin s → Fin m → Fin q) : 0 ≤ dev2 c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem dev_sq_le (c : Fin s → Fin m → Fin q) (a : Fin s) (j : Fin q) :
    dev (c a) j ^ 2 ≤ dev2 c :=
  (single_le_sum (f := fun j => dev (c a) j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ j, dev (c a) j ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))

/-- Equation (19). -/
theorem W_eq (hq : 1 ≤ q) {c : Fin s → Fin m → Fin q} (hc : S.Proper c) :
    S.W q = (∑ x, (S.wx c x : ℝ)) / 2 + dev2 c / 2 := by
  have h : ∀ a, S.eps q a =
      (∑ x, (miss (S.G a) (c a) x : ℝ)) / 2 + (∑ j, dev (c a) j ^ 2) / 2 := by
    intro a
    have := defect_eq hq (S.G a) (c a) (hc a)
    rwa [Fintype.card_fin] at this
  simp only [W, h, sum_add_distrib, div_eq_mul_inv, ← sum_mul, dev2, wx]
  push_cast
  rw [sum_comm]

theorem wx_eq {c : Fin s → Fin m → Fin q} (hc : S.Proper c) (x : Fin m) :
    (S.wx c x : ℝ) = s * lam q * m - ∑ a, dev (c a) (c a x) - ∑ a, (dg (S.G a) x : ℝ) := by
  have h : ∀ a, (miss (S.G a) (c a) x : ℝ) = lam q * m - dev (c a) (c a x) - dg (S.G a) x := by
    intro a
    have h := dg_add_miss (S.G a) (c a) (hc a) x
    have h' : (dg (S.G a) x + miss (S.G a) (c a) x + sz (c a) (c a x) : ℝ) = m := by
      rw [Fintype.card_fin] at h; exact_mod_cast h
    rw [dev, lam, Fintype.card_fin]
    have : (1 - 1 / (q : ℝ)) * m = m - m / q := by ring
    rw [this]; linarith
  rw [wx]; push_cast
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem Ext.wx_le (hS : S.Ext q) (hq : 1 ≤ q) (hm : 0 < m) {c : Fin s → Fin m → Fin q}
    (hc : S.Proper c) (x : Fin m) :
    (S.wx c x : ℝ) ≤ 2 * S.W q / m + s + s * (s - 1) / 2 + √(s * dev2 c) := by
  have h1 := hS.sum_dg_ge hq hm x
  have h2 : -∑ a, dev (c a) (c a x) ≤ √(s * dev2 c) := by
    apply Real.le_sqrt_of_sq_le
    rw [neg_sq]
    refine (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin s)))).trans ?_
    rw [card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum fun a _ =>
      single_le_sum (f := fun j => dev (c a) j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  rw [wx_eq hc]
  linarith

theorem miss_le_wx (c : Fin s → Fin m → Fin q) (a : Fin s) (x : Fin m) :
    miss (S.G a) (c a) x ≤ S.wx c x :=
  single_le_sum (f := fun a => miss (S.G a) (c a) x) (fun _ _ => Nat.zero_le _) (mem_univ a)

theorem adj_of_wx {c : Fin s → Fin m → Fin q} {x y : Fin m} (h : S.wx c x = 0) (a : Fin s)
    (hxy : c a x ≠ c a y) : (S.G a).Adj x y := by
  refine adj_of_miss_eq_zero (c := c a) ?_ hxy
  have := miss_le_wx (S := S) c a x
  omega

end Sys

end FullStarMatching
