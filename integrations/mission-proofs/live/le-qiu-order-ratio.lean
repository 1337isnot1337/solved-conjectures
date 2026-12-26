import Definitions.Def_Prove2MeCyclicOrders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical
open Prove2MeCyclicOrders


/-!
# Lê–Qiu's order ratio for cyclic groups

For a finite set `A` in an abelian group, `kfold A k` is the `k`-fold sumset with
repetition (`0A = {0}`); the strong order is the least `t ≥ 1` with `tA = G`, the weak
order is the least `h` with `⋃_{i ≤ h} iA = G`, and `g G` is the supremum (a maximum,
over a finite set) of `t / h` over all subsets with both orders finite.

Main results (namespace `LeQiuOrderRatio`):

* `wong_coppersmith`: if every element of a finite abelian group is `i • a + j • b` with
  `i + j ≤ h`, then `3 |G| ≤ (h + 2)²` (proved here from scratch).
* `exists_consec_small_weak`: for `n ≥ 100000` some `{a, a+1} ⊆ ℤ/nℤ` has weak order at most
  `√(3n) + 6 n^{1/4} + 15` (an explicit L-shaped construction, proved here).
* `le_g` (unconditional): `√(n/3) - 7 n^{1/4} ≤ g (ZMod n)` for `n ≥ 100000`.
* `g_le` (assuming `KneserHypothesis`): `g (ZMod n) ≤ √(n/3) + 1` for `n ≥ 3`.
* `g_asymptotic`, `g_isBigO` (assuming `KneserHypothesis`):
  `|g (ZMod n) - √(n/3)| ≤ 7 n^{1/4}` for `n ≥ 100000`.

`KneserHypothesis` is Kneser's addition theorem for `ℤ/nℤ`, which is not in Mathlib; it is
an explicit hypothesis, used only for sets of size at least three.
-/

open Finset
open scoped Pointwise

namespace LeQiuOrderRatio

section General

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `kfold A k` is the `k`-fold sumset `kA` (repetition allowed), with `0A = {0}`. -/
def kfold (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => kfold A k + A

/-- `upTo A h = ⋃_{i ≤ h} iA`. -/
def upTo (A : Finset G) (h : ℕ) : Finset G := (range (h + 1)).biUnion (kfold A)

/-- `t` is the strong order of `A`: the least positive `t` with `tA = G`. -/
def IsStrongOrder (A : Finset G) (t : ℕ) : Prop :=
  0 < t ∧ (∀ x, x ∈ kfold A t) ∧ ∀ s, 0 < s → s < t → ∃ x, x ∉ kfold A s

/-- `h` is the weak order of `A`: the least `h` with `⋃_{i ≤ h} iA = G`. -/
def IsWeakOrder (A : Finset G) (h : ℕ) : Prop :=
  (∀ x, x ∈ upTo A h) ∧ ∀ s, s < h → ∃ x, x ∉ upTo A s

variable (G) in
/-- The ratios `t / h` over all subsets with both orders finite. -/
def ratioSet : Set ℝ :=
  {r | ∃ (A : Finset G) (t h : ℕ), IsStrongOrder A t ∧ IsWeakOrder A h ∧ r = (t : ℝ) / h}

variable (G) in
/-- Lê–Qiu's `g(G)`: the maximum of strong order over weak order. -/
noncomputable def g : ℝ := sSup (ratioSet G)

theorem kfold_zero (A : Finset G) : kfold A 0 = {0} := rfl

theorem kfold_succ (A : Finset G) (k : ℕ) : kfold A (k + 1) = kfold A k + A := rfl

theorem kfold_add (A : Finset G) (i j : ℕ) : kfold A (i + j) = kfold A i + kfold A j := by
  induction j with
  | zero => ext x; simp [kfold_zero, mem_add]
  | succ j ih => rw [← add_assoc, kfold_succ, ih, kfold_succ, add_assoc]

theorem kfold_nonempty {A : Finset G} (hA : A.Nonempty) (k : ℕ) : (kfold A k).Nonempty := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ]; exact ih.add hA

theorem mem_upTo {A : Finset G} {h : ℕ} {x : G} :
    x ∈ upTo A h ↔ ∃ k ≤ h, x ∈ kfold A k := by
  simp [upTo]

theorem mem_kfold_pair (a b : G) (k : ℕ) (x : G) :
    x ∈ kfold {a, b} k ↔ ∃ i j : ℕ, i + j = k ∧ x = i • a + j • b := by
  induction k generalizing x with
  | zero =>
    simp only [kfold_zero, mem_singleton]
    constructor
    · intro hx; exact ⟨0, 0, rfl, by simp [hx]⟩
    · rintro ⟨i, j, hij, rfl⟩
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp
  | succ k ih =>
    rw [kfold_succ, mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨i, j, hij, rfl⟩ := (ih y).1 hy
      rcases mem_insert.1 hz with rfl | hz
      · exact ⟨i + 1, j, by omega, by rw [succ_nsmul]; abel⟩
      · rw [mem_singleton] at hz; subst hz
        exact ⟨i, j + 1, by omega, by rw [succ_nsmul]; abel⟩
    · rintro ⟨i, j, hij, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · refine ⟨0 • a + k • b, (ih _).2 ⟨0, k, by omega, rfl⟩, b, by simp, ?_⟩
        obtain rfl : j = k + 1 := by omega
        rw [succ_nsmul]; abel
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        refine ⟨i' • a + j • b, (ih _).2 ⟨i', j, by omega, rfl⟩, a, by simp, ?_⟩
        rw [succ_nsmul]; abel

/-! ## The Wong–Coppersmith lower bound for two steps -/

end General

section WCsec

variable {G : Type*} [AddCommGroup G] (a b : G)

/-- The group element represented by a lattice point. -/
def val (z : ℕ × ℕ) : G := z.1 • a + z.2 • b

/-- Order by degree, then by the second coordinate. -/
def keyLe (z z' : ℕ × ℕ) : Prop :=
  z.1 + z.2 < z'.1 + z'.2 ∨ (z.1 + z.2 = z'.1 + z'.2 ∧ z.2 ≤ z'.2)

/-- `z` is the least representation of its value. -/
def IsMinRep (z : ℕ × ℕ) : Prop := ∀ z', val a b z' = val a b z → keyLe z z'

variable {a b}

theorem minRep_mono {u v u' v' : ℕ} (hz : IsMinRep a b (u, v)) (h1 : u' ≤ u) (h2 : v' ≤ v) :
    IsMinRep a b (u', v') := by
  intro w hw
  obtain ⟨d1, rfl⟩ : ∃ d, u = u' + d := ⟨u - u', by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d, v = v' + d := ⟨v - v', by omega⟩
  have hv : val a b (w.1 + d1, w.2 + d2) = val a b (u' + d1, v' + d2) := by
    simp only [val] at hw ⊢
    rw [add_nsmul, add_nsmul, add_nsmul, add_nsmul]
    calc w.1 • a + d1 • a + (w.2 • b + d2 • b) = (w.1 • a + w.2 • b) + (d1 • a + d2 • b) := by
          abel
      _ = (u' • a + v' • b) + (d1 • a + d2 • b) := by rw [hw]
      _ = u' • a + d1 • a + (v' • b + d2 • b) := by abel
  have := hz _ hv
  simp only [keyLe] at this ⊢
  omega

theorem minRep_inj {z z' : ℕ × ℕ} (hz : IsMinRep a b z) (hz' : IsMinRep a b z')
    (h : val a b z = val a b z') : z = z' := by
  have h1 := hz z' h.symm
  have h2 := hz' z h
  simp only [keyLe] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem exists_minRep {x : G} (hx : ∃ z, val a b z = x) : ∃ z, IsMinRep a b z ∧ val a b z = x := by
  classical
  have hd : ∃ d, ∃ j, j ≤ d ∧ val a b (d - j, j) = x := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact ⟨i + j, j, by omega, by simp⟩
  set d := Nat.find hd with hd_def
  have hj : ∃ j, j ≤ d ∧ val a b (d - j, j) = x := Nat.find_spec hd
  set j := Nat.find hj with hj_def
  obtain ⟨hjd, hjx⟩ : j ≤ d ∧ val a b (d - j, j) = x := Nat.find_spec hj
  refine ⟨(d - j, j), ?_, hjx⟩
  intro z' hz'
  have hz'x : val a b z' = x := hz'.trans hjx
  have h1 : d ≤ z'.1 + z'.2 := Nat.find_min' hd ⟨z'.2, by omega, by simpa using hz'x⟩
  simp only [keyLe]
  rcases lt_or_eq_of_le h1 with h1 | h1
  · left; omega
  · right
    refine ⟨by omega, ?_⟩
    have : j ≤ z'.2 := Nat.find_min' hj ⟨by omega, by rw [h1]; simpa using hz'x⟩
    simpa using this

theorem minRep_deg_le {h : ℕ} (hcov : ∀ x : G, ∃ i j : ℕ, i + j ≤ h ∧ x = i • a + j • b)
    {z : ℕ × ℕ} (hz : IsMinRep a b z) : z.1 + z.2 ≤ h := by
  obtain ⟨i, j, hij, hx⟩ := hcov (val a b z)
  have := hz (i, j) (by simp only [val] at hx ⊢; exact hx.symm)
  simp only [keyLe] at this
  omega

theorem zero_minRep : IsMinRep a b (0, 0) := by
  intro z' _
  simp only [keyLe]
  omega

/-- Arithmetic heart of the Wong–Coppersmith bound. -/
theorem wc_arith (L H X Y A : ℤ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXL : X < L) (hYH : Y < H)
    (h1 : L + H - Y ≤ A) (h2 : L + H - X ≤ A) : 3 * (L * H - X * Y) ≤ A ^ 2 := by
  rcases le_or_gt (L + H - A) 0 with hs | hs
  · nlinarith [sq_nonneg (L - H), mul_nonneg hX hY]
  · have hXs : L + H - A ≤ X := by linarith
    have hYs : L + H - A ≤ Y := by linarith
    have hxy : (L + H - A) * (L + H - A) ≤ X * Y :=
      mul_le_mul hXs hYs (by linarith) (by linarith)
    nlinarith [sq_nonneg (L - H), sq_nonneg (A - 3 * (L + H - A))]

variable [Fintype G]

/-- **Wong–Coppersmith.** If every element is `i • a + j • b` with `i + j ≤ h`,
then `3 |G| ≤ (h + 2)²`. -/
theorem wong_coppersmith (h : ℕ)
    (hcov : ∀ x : G, ∃ i j : ℕ, i + j ≤ h ∧ x = i • a + j • b) :
    3 * Fintype.card G ≤ (h + 2) ^ 2 := by
  classical
  have rep : ∀ x : G, ∃ z, IsMinRep a b z ∧ val a b z = x := fun x =>
    exists_minRep (by obtain ⟨i, j, -, hx⟩ := hcov x; exact ⟨(i, j), hx.symm⟩)
  have deg := fun {z} (hz : IsMinRep a b z) => minRep_deg_le hcov hz
  -- the first gap on each axis
  have exL : ∃ i, ¬ IsMinRep a b (i, 0) := ⟨h + 1, fun hm => by have := deg hm; simp at this⟩
  have exH : ∃ j, ¬ IsMinRep a b (0, j) := ⟨h + 1, fun hm => by have := deg hm; simp at this⟩
  set l := Nat.find exL
  set k := Nat.find exH
  have hl : ¬ IsMinRep a b (l, 0) := Nat.find_spec exL
  have hk : ¬ IsMinRep a b (0, k) := Nat.find_spec exH
  have axU : ∀ i < l, IsMinRep a b (i, 0) := fun i hi => not_not.1 (Nat.find_min exL hi)
  have axV : ∀ j < k, IsMinRep a b (0, j) := fun j hj => not_not.1 (Nat.find_min exH hj)
  have l_pos : 0 < l := Nat.pos_of_ne_zero fun h0 => hl (by rw [h0]; exact zero_minRep)
  have k_pos : 0 < k := Nat.pos_of_ne_zero fun h0 => hk (by rw [h0]; exact zero_minRep)
  have collide : ∀ i j, i < l → j < k → i • a = j • b → i = 0 ∧ j = 0 := by
    intro i j hi hj hij
    have := minRep_inj (axU i hi) (axV j hj) (by simp [val, hij])
    simp only [Prod.mk.injEq] at this
    omega
  -- the representative of (l, 0) lies on the second axis
  obtain ⟨⟨x1, y⟩, hz1, hz1v⟩ := rep (val a b (l, 0))
  have hkey1 := hz1 (l, 0) hz1v.symm
  have hx1 : x1 = 0 := by
    by_contra hne
    have hv : val a b (x1 - 1, y) = val a b (l - 1, 0) := by
      simp only [val] at hz1v ⊢
      have e1 : x1 = (x1 - 1) + 1 := by omega
      have e2 : l = (l - 1) + 1 := by omega
      rw [e1, e2, succ_nsmul, succ_nsmul] at hz1v
      simp only [zero_smul, add_zero] at hz1v ⊢
      have : (x1 - 1) • a + y • b + a = (l - 1) • a + a := by rw [← hz1v]; abel
      exact add_right_cancel this
    have := axU (l - 1) (by omega) _ hv
    simp only [keyLe] at this hkey1
    have hx1l : x1 = l := by omega
    have hy0 : y = 0 := by omega
    exact hl (hx1l ▸ hy0 ▸ hz1)
  subst hx1
  have hy_lt : y < k := by
    by_contra hge
    exact hk (minRep_mono hz1 le_rfl (by omega))
  have hla : l • a = y • b := by simpa [val] using hz1v.symm
  -- the representative of (0, k) lies on the first axis
  obtain ⟨⟨x, y2⟩, hz2, hz2v⟩ := rep (val a b (0, k))
  have hkey2 := hz2 (0, k) hz2v.symm
  have hy2 : y2 = 0 := by
    by_contra hne
    have hv : val a b (x, y2 - 1) = val a b (0, k - 1) := by
      simp only [val] at hz2v ⊢
      have e1 : y2 = (y2 - 1) + 1 := by omega
      have e2 : k = (k - 1) + 1 := by omega
      rw [e1, e2, succ_nsmul, succ_nsmul] at hz2v
      simp only [zero_smul, zero_add] at hz2v ⊢
      have : x • a + (y2 - 1) • b + b = (k - 1) • b + b := by rw [← hz2v]; abel
      exact add_right_cancel this
    have := axV (k - 1) (by omega) _ hv
    simp only [keyLe] at this hkey2
    have hxk : x = 0 := by omega
    have hy2k : y2 = k := by omega
    exact hk (hxk ▸ hy2k ▸ hz2)
  subst hy2
  have hx_lt : x < l := by
    by_contra hge
    exact hl (minRep_mono hz2 (by omega) le_rfl)
  have hkb : k • b = x • a := by simpa [val] using hz2v.symm
  -- the corner relation
  have corner0 : (l - x) • a + (k - y) • b = 0 := by
    have e1 : l = (l - x) + x := by omega
    have e2 : k = (k - y) + y := by omega
    rw [e1, add_nsmul] at hla
    rw [e2, add_nsmul] at hkb
    have : (l - x) • a + (k - y) • b + (x • a + y • b) = 0 + (x • a + y • b) := by
      calc (l - x) • a + (k - y) • b + (x • a + y • b)
          = ((l - x) • a + x • a) + ((k - y) • b + y • b) := by abel
        _ = y • b + x • a := by rw [hla, hkb]
        _ = 0 + (x • a + y • b) := by abel
    exact add_right_cancel this
  -- the L-shaped region
  let inR : ℕ × ℕ → Prop := fun z => z.1 < l ∧ z.2 < k ∧ ¬ (l - x ≤ z.1 ∧ k - y ≤ z.2)
  have S_sub_R : ∀ z, IsMinRep a b z → inR z := by
    rintro ⟨u, v⟩ hz
    refine ⟨?_, ?_, ?_⟩
    · by_contra hge; exact hl (minRep_mono hz (by simp at hge ⊢; omega) (Nat.zero_le _))
    · by_contra hge; exact hk (minRep_mono hz (Nat.zero_le _) (by simp at hge ⊢; omega))
    · rintro ⟨hu, hv⟩
      simp only at hu hv
      have hval : val a b (u - (l - x), v - (k - y)) = val a b (u, v) := by
        simp only [val]
        have e1 : u = (u - (l - x)) + (l - x) := by omega
        have e2 : v = (v - (k - y)) + (k - y) := by omega
        conv_rhs => rw [e1, e2, add_nsmul, add_nsmul]
        calc (u - (l - x)) • a + (v - (k - y)) • b
            = (u - (l - x)) • a + (v - (k - y)) • b + ((l - x) • a + (k - y) • b) := by
              rw [corner0, add_zero]
          _ = _ := by abel
      have := hz _ hval
      simp only [keyLe] at this
      omega
  have R_sub_S : ∀ z, inR z → IsMinRep a b z := by
    rintro ⟨u, v⟩ ⟨hu, hv, hc⟩
    simp only at hu hv hc
    obtain ⟨⟨u', v'⟩, hs, hsv⟩ := rep (val a b (u, v))
    obtain ⟨hu', hv', -⟩ := S_sub_R _ hs
    simp only at hu' hv'
    by_contra hnot
    have hne : (u', v') ≠ (u, v) := fun he => hnot (he ▸ hs)
    simp only [val] at hsv
    rcases le_or_gt u' u with h1 | h1 <;> rcases le_or_gt v' v with h2 | h2
    · -- the difference represents zero
      obtain ⟨α, rfl⟩ : ∃ α, u = u' + α := ⟨u - u', by omega⟩
      obtain ⟨β, rfl⟩ : ∃ β, v = v' + β := ⟨v - v', by omega⟩
      have h0 : α • a + β • b = 0 := by
        rw [add_nsmul, add_nsmul] at hsv
        have : α • a + β • b + (u' • a + v' • b) = 0 + (u' • a + v' • b) := by
          calc α • a + β • b + (u' • a + v' • b) = u' • a + α • a + (v' • b + β • b) := by abel
            _ = u' • a + v' • b := hsv.symm
            _ = 0 + (u' • a + v' • b) := (zero_add _).symm
        exact add_right_cancel this
      rcases Nat.eq_zero_or_pos β with hβ | hβ
      · subst hβ
        have := collide α 0 (by omega) (by omega) (by simpa using h0)
        exact hne (by simp [this.1])
      rcases Nat.eq_zero_or_pos α with hα | hα
      · subst hα
        have := collide 0 β (by omega) (by omega) (by simpa using h0.symm)
        omega
      have hA : (l - α) • a = (y + β) • b := by
        have e1 : l = (l - α) + α := by omega
        rw [e1, add_nsmul] at hla
        rw [add_nsmul]
        calc (l - α) • a = (l - α) • a + (α • a + β • b) := by rw [h0, add_zero]
          _ = ((l - α) • a + α • a) + β • b := by abel
          _ = y • b + β • b := by rw [hla]
      have hB : (k - β) • b = (x + α) • a := by
        have e2 : k = (k - β) + β := by omega
        rw [e2, add_nsmul] at hkb
        rw [add_nsmul]
        calc (k - β) • b = (k - β) • b + (α • a + β • b) := by rw [h0, add_zero]
          _ = ((k - β) • b + β • b) + α • a := by abel
          _ = x • a + α • a := by rw [hkb]
      have hyβ : k ≤ y + β := by
        by_contra hlt
        have := collide (l - α) (y + β) (by omega) (by omega) hA
        omega
      have hxα : l ≤ x + α := by
        by_contra hlt
        have := collide (x + α) (k - β) (by omega) (by omega) hB.symm
        omega
      exact hc ⟨by omega, by omega⟩
    · -- u' ≤ u, v < v'
      obtain ⟨α, rfl⟩ : ∃ α, u = u' + α := ⟨u - u', by omega⟩
      obtain ⟨β, rfl⟩ : ∃ β, v' = v + β := ⟨v' - v, by omega⟩
      have hab : α • a = β • b := by
        rw [add_nsmul, add_nsmul] at hsv
        have : α • a + (u' • a + v • b) = β • b + (u' • a + v • b) := by
          calc α • a + (u' • a + v • b) = u' • a + α • a + v • b := by abel
            _ = u' • a + (v • b + β • b) := hsv.symm
            _ = β • b + (u' • a + v • b) := by abel
        exact add_right_cancel this
      have := collide α β (by omega) (by omega) hab
      omega
    · -- u < u', v' ≤ v
      obtain ⟨α, rfl⟩ : ∃ α, u' = u + α := ⟨u' - u, by omega⟩
      obtain ⟨β, rfl⟩ : ∃ β, v = v' + β := ⟨v - v', by omega⟩
      have hab : α • a = β • b := by
        rw [add_nsmul, add_nsmul] at hsv
        have : α • a + (u • a + v' • b) = β • b + (u • a + v' • b) := by
          calc α • a + (u • a + v' • b) = u • a + α • a + v' • b := by abel
            _ = u • a + (v' • b + β • b) := hsv
            _ = β • b + (u • a + v' • b) := by abel
        exact add_right_cancel this
      have := collide α β (by omega) (by omega) hab
      omega
    · exact hnot (minRep_mono hs h1.le h2.le)
  -- counting
  let box : Finset (ℕ × ℕ) := range l ×ˢ range k
  let Rf := box.filter (fun z => ¬ (l - x ≤ z.1 ∧ k - y ≤ z.2))
  have memRf : ∀ z, z ∈ Rf ↔ inR z := by
    intro z; simp [Rf, box, inR, and_assoc]
  have hcard : Rf.card = Fintype.card G := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun z _ => val a b z) (fun _ _ => mem_univ _) ?_ ?_
    · intro z1 hz1 z2 hz2 he
      exact minRep_inj (R_sub_S _ ((memRf _).1 hz1)) (R_sub_S _ ((memRf _).1 hz2)) he
    · intro g _
      obtain ⟨z, hz, hzv⟩ := rep g
      exact ⟨z, (memRf _).2 (S_sub_R _ hz), hzv⟩
  have hcorner : (box.filter (fun z => l - x ≤ z.1 ∧ k - y ≤ z.2)) = Ico (l - x) l ×ˢ Ico (k - y) k := by
    ext ⟨u, v⟩; simp [box]; omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := box) (fun z : ℕ × ℕ => l - x ≤ z.1 ∧ k - y ≤ z.2)
  rw [hcorner] at hsplit
  simp only [card_product, Nat.card_Ico, box, card_range] at hsplit
  have hRf : Rf.card + (l - (l - x)) * (k - (k - y)) = l * k := by
    rw [← hsplit]; simp only [Rf, box]; ring
  have d1 := deg (R_sub_S (l - 1, k - y - 1) ⟨by simp only; omega, by simp only; omega,
    by simp only; omega⟩)
  have d2 := deg (R_sub_S (l - x - 1, k - 1) ⟨by simp only; omega, by simp only; omega,
    by simp only; omega⟩)
  simp only at d1 d2
  have e3 : l - (l - x) = x := by omega
  have e4 : k - (k - y) = y := by omega
  rw [e3, e4, hcard] at hRf
  have key := wc_arith l k x y (h + 2) (by positivity) (by positivity) (by exact_mod_cast hx_lt)
    (by exact_mod_cast hy_lt) (by omega) (by omega)
  have hRfz : (Fintype.card G : ℤ) = l * k - x * y := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hRf
    push_cast at this; linarith
  have : (3 * Fintype.card G : ℤ) ≤ ((h + 2 : ℕ) : ℤ) ^ 2 := by
    rw [hRfz]; push_cast; exact key
  exact_mod_cast this

end WCsec

/-! ## Uniqueness and existence of the orders -/

section Orders

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem strongOrder_unique {A : Finset G} {t t' : ℕ} (h1 : IsStrongOrder A t)
    (h2 : IsStrongOrder A t') : t = t' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx⟩ := h2.2.2 t h1.1 hlt; exact hx (h1.2.1 x)
  · obtain ⟨x, hx⟩ := h1.2.2 t' h2.1 hlt; exact hx (h2.2.1 x)

theorem weakOrder_unique {A : Finset G} {h h' : ℕ} (h1 : IsWeakOrder A h)
    (h2 : IsWeakOrder A h') : h = h' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx⟩ := h2.2 h hlt; exact hx (h1.1 x)
  · obtain ⟨x, hx⟩ := h1.2 h' hlt; exact hx (h2.1 x)

theorem kfold_subset_upTo {A : Finset G} {k h : ℕ} (hk : k ≤ h) : kfold A k ⊆ upTo A h :=
  fun _ hx => mem_upTo.2 ⟨k, hk, hx⟩

theorem exists_weakOrder {A : Finset G} (hex : ∃ h, ∀ x, x ∈ upTo A h) :
    ∃ h, IsWeakOrder A h := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun s hs => ?_⟩
  have := Nat.find_min hex hs
  push Not at this
  exact this

theorem exists_weakOrder_of_strong {A : Finset G} {t : ℕ} (ht : IsStrongOrder A t) :
    ∃ h, IsWeakOrder A h :=
  exists_weakOrder ⟨t, fun x => kfold_subset_upTo le_rfl (ht.2.1 x)⟩

theorem weakOrder_le {A : Finset G} {h t : ℕ} (hh : IsWeakOrder A h)
    (hcov : ∀ x, x ∈ upTo A t) : h ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := hh.2 t hlt
  exact hx (hcov x)

theorem ratioSet_finite [Fintype G] : (ratioSet G).Finite := by
  classical
  have hsub : ratioSet G ⊆ ⋃ A : Finset G,
      {r : ℝ | ∃ t h, IsStrongOrder A t ∧ IsWeakOrder A h ∧ r = (t : ℝ) / h} := by
    rintro r ⟨A, t, h, ht, hh, rfl⟩
    exact Set.mem_iUnion.2 ⟨A, t, h, ht, hh, rfl⟩
  refine (Set.finite_iUnion fun A => ?_).subset hsub
  apply Set.Subsingleton.finite
  rintro r1 ⟨t1, h1, ht1, hh1, rfl⟩ r2 ⟨t2, h2, ht2, hh2, rfl⟩
  rw [strongOrder_unique ht1 ht2, weakOrder_unique hh1 hh2]

end Orders

/-! ## Two-point sets in `ZMod n` -/

section Cyclic

variable {n : ℕ} [NeZero n]

theorem card_univ_zmod : (univ : Finset (ZMod n)).card = n := by
  rw [card_univ, ZMod.card]

omit [NeZero n] in
theorem nsmul_mod (d : ZMod n) (j : ℕ) : j • d = (j % n) • d := by
  simp only [nsmul_eq_mul, ZMod.natCast_mod]

omit [NeZero n] in
/-- A pair of finite strong order has strong order at most `n - 1`. -/
theorem pair_strong_le {a b : ZMod n} {t : ℕ}
    (ht : IsStrongOrder ({a, b} : Finset (ZMod n)) t) (hn : 2 ≤ n) : t ≤ n - 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz⟩ := ht.2.2 (n - 1) (by omega) hlt
  apply hz
  rw [mem_kfold_pair]
  obtain ⟨i, j, hij, hx⟩ := (mem_kfold_pair a b t _).1 (ht.2.1 (z - (n - 1) • a + t • a))
  have hj : j % n ≤ n - 1 := by have := Nat.mod_lt j (by omega : 0 < n); omega
  refine ⟨n - 1 - j % n, j % n, by omega, ?_⟩
  have h1 : z = (n - 1) • a + j • (b - a) := by
    have e : i • a + j • b = t • a + j • (b - a) := by
      rw [← hij, add_nsmul, nsmul_sub]; abel
    rw [e] at hx
    calc z = (z - (n - 1) • a + t • a) + (n - 1) • a - t • a := by abel
      _ = (t • a + j • (b - a)) + (n - 1) • a - t • a := by rw [hx]
      _ = (n - 1) • a + j • (b - a) := by abel
  rw [h1, nsmul_mod (b - a) j]
  have e : n - 1 = (n - 1 - j % n) + j % n := by omega
  conv_lhs => rw [e, add_nsmul]
  rw [nsmul_sub]; abel

/-- The weak order of a pair satisfies the Wong–Coppersmith bound. -/
theorem pair_weak_bound {a b : ZMod n} {h : ℕ}
    (hh : IsWeakOrder ({a, b} : Finset (ZMod n)) h) : 3 * n ≤ (h + 2) ^ 2 := by
  have := wong_coppersmith (a := a) (b := b) h (fun x => by
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hh.1 x)
    obtain ⟨i, j, hij, rfl⟩ := (mem_kfold_pair a b k x).1 hx
    exact ⟨i, j, by omega, rfl⟩)
  rwa [ZMod.card] at this

omit [NeZero n] in
theorem mem_kfold_consec (a : ZMod n) (k : ℕ) (x : ZMod n) :
    x ∈ kfold {a, a + 1} k ↔ ∃ j ≤ k, x = k • a + (j : ZMod n) := by
  rw [mem_kfold_pair]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨j, by omega, ?_⟩
    rw [← hij, add_nsmul, nsmul_add, nsmul_eq_mul (j) (1 : ZMod n), mul_one]; abel
  · rintro ⟨j, hj, rfl⟩
    refine ⟨k - j, j, by omega, ?_⟩
    have e : k = (k - j) + j := by omega
    conv_lhs => rw [e, add_nsmul]
    rw [nsmul_add, nsmul_eq_mul (j) (1 : ZMod n), mul_one]; abel

omit [NeZero n] in
theorem weakOrder_pos {A : Finset (ZMod n)} {h : ℕ} (hh : IsWeakOrder A h) (hn : 2 ≤ n) :
    1 ≤ h := by
  by_contra h0
  have h0 : h = 0 := by omega
  subst h0
  have h01 := hh.1 1
  have h00 := hh.1 0
  rw [mem_upTo] at h01
  obtain ⟨k, hk, hx⟩ := h01
  obtain rfl : k = 0 := by omega
  rw [kfold_zero, mem_singleton] at hx
  have : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa using hx
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.zero_mod] at this
  exact one_ne_zero this

/-- A consecutive pair `{a, a+1}` has strong order `n - 1`. -/
theorem consec_strong (a : ZMod n) (hn : 2 ≤ n) :
    IsStrongOrder ({a, a + 1} : Finset (ZMod n)) (n - 1) := by
  classical
  refine ⟨by omega, fun x => ?_, fun s _ hs => ?_⟩
  · refine (mem_kfold_consec a (n - 1) x).2 ⟨(x - (n - 1) • a).val, ?_, ?_⟩
    · have := ZMod.val_lt (x - (n - 1) • a); omega
    · rw [ZMod.natCast_zmod_val]; abel
  · by_contra hall
    push Not at hall
    have hsub : (univ : Finset (ZMod n)) ⊆ (range (s + 1)).image (fun j : ℕ => s • a + (j : ZMod n)) := by
      intro x _
      obtain ⟨j, hj, rfl⟩ := (mem_kfold_consec a s x).1 (hall x)
      exact mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩
    have := (card_le_card hsub).trans card_image_le
    rw [card_univ_zmod, card_range] at this
    omega

omit [NeZero n] in
/-- Sets of finite strong order in `ZMod n`, `n ≥ 2`, have at least two elements. -/
theorem two_le_card_of_strong {A : Finset (ZMod n)} {t : ℕ} (ht : IsStrongOrder A t)
    (hn : 2 ≤ n) : 2 ≤ A.card := by
  by_contra hlt
  have hc : A.card = 0 ∨ A.card = 1 := by omega
  rcases hc with hc | hc
  · rw [card_eq_zero] at hc
    subst hc
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := ht.1; omega⟩
    have := ht.2.1 0
    rw [ht', kfold_succ, add_empty] at this
    simp at this
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hc
    have hk : ∀ k, kfold ({a} : Finset (ZMod n)) k = {k • a} := by
      intro k
      induction k with
      | zero => simp [kfold_zero]
      | succ k ih => rw [kfold_succ, ih, singleton_add_singleton, succ_nsmul]
    have h0 := ht.2.1 0
    have h1 := ht.2.1 1
    rw [hk, mem_singleton] at h0 h1
    have : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa [← h0] using h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.zero_mod] at this
    exact one_ne_zero this

end Cyclic
/-! ## The L-shaped construction for consecutive pairs -/

section Lshape

variable (l H x y : ℤ)

/-- `(u, v) - (U, V)` lies in the lattice spanned by `(l, -y)` and `(-x, H)`. -/
def Shift (U V u v : ℤ) : Prop :=
  ∃ k1 k2 : ℤ, u = U + k1 * l - k2 * x ∧ v = V - k1 * y + k2 * H

/-- The box `[0, l) × [0, H)`. -/
def Box (u v : ℤ) : Prop := 0 ≤ u ∧ u < l ∧ 0 ≤ v ∧ v < H

/-- The L-shape: the box minus the corner `[l - x, l) × [H - y, H)`. -/
def InL (u v : ℤ) : Prop := Box l H u v ∧ ¬ (l - x ≤ u ∧ H - y ≤ v)

variable {l H x y}

theorem shift_of {U V u v : ℤ} (k1 k2 : ℤ) (hu : u = U + k1 * l - k2 * x)
    (hv : v = V - k1 * y + k2 * H) : Shift l H x y U V u v := ⟨k1, k2, hu, hv⟩

theorem shift_refl (U V : ℤ) : Shift l H x y U V U V := shift_of 0 0 (by ring) (by ring)

theorem shift_trans {U V U' V' u v : ℤ} (h1 : Shift l H x y U V U' V')
    (h2 : Shift l H x y U' V' u v) : Shift l H x y U V u v := by
  obtain ⟨a1, b1, e1, f1⟩ := h1
  obtain ⟨a2, b2, e2, f2⟩ := h2
  exact ⟨a1 + a2, b1 + b2, by rw [e2, e1]; ring, by rw [f2, f1]; ring⟩

variable (hx : 0 ≤ x) (hy : 0 ≤ y) (hxl : x < l) (hyH : y < H)
include hx hy hxl hyH

theorem phase_pos : ∀ N : ℕ, ∀ U V : ℤ, 0 ≤ U → U ≤ N → 0 ≤ V → V < H →
    ∃ u v, Box l H u v ∧ Shift l H x y U V u v := by
  intro N
  induction N with
  | zero =>
    intro U V h0 hN hV0 hVH
    exact ⟨U, V, ⟨h0, by push_cast at hN; omega, hV0, hVH⟩, shift_refl U V⟩
  | succ N ih =>
    intro U V h0 hN hV0 hVH
    push_cast at hN
    by_cases hU : U < l
    · exact ⟨U, V, ⟨h0, hU, hV0, hVH⟩, shift_refl U V⟩
    · by_cases hV : V + y < H
      · obtain ⟨u, v, hb, hs⟩ := ih (U - l) (V + y) (by omega) (by omega) (by omega) hV
        exact ⟨u, v, hb, shift_trans (shift_of (-1) 0 (by ring) (by ring)) hs⟩
      · obtain ⟨u, v, hb, hs⟩ := ih (U - l + x) (V + y - H) (by omega) (by omega) (by omega)
          (by omega)
        exact ⟨u, v, hb, shift_trans (shift_of (-1) (-1) (by ring) (by ring)) hs⟩

theorem phase_neg : ∀ N : ℕ, ∀ U V : ℤ, U < 0 → -U ≤ N → 0 ≤ V → V < H →
    ∃ u v, Box l H u v ∧ Shift l H x y U V u v := by
  intro N
  induction N with
  | zero => intro U V h0 hN; push_cast at hN; omega
  | succ N ih =>
    intro U V h0 hN hV0 hVH
    push_cast at hN
    by_cases hV : y ≤ V
    · have hs1 : Shift l H x y U V (U + l) (V - y) := shift_of 1 0 (by ring) (by ring)
      by_cases hU : 0 ≤ U + l
      · exact ⟨U + l, V - y, ⟨hU, by omega, by omega, by omega⟩, hs1⟩
      · obtain ⟨u, v, hb, hs⟩ := ih (U + l) (V - y) (by omega) (by omega) (by omega) (by omega)
        exact ⟨u, v, hb, shift_trans hs1 hs⟩
    · have hs1 : Shift l H x y U V (U + l - x) (V - y + H) := shift_of 1 1 (by ring) (by ring)
      by_cases hU : 0 ≤ U + l - x
      · exact ⟨U + l - x, V - y + H, ⟨hU, by omega, by omega, by omega⟩, hs1⟩
      · obtain ⟨u, v, hb, hs⟩ := ih (U + l - x) (V - y + H) (by omega) (by omega) (by omega)
          (by omega)
        exact ⟨u, v, hb, shift_trans hs1 hs⟩

omit hx hy in
theorem phase_corner : ∀ N : ℕ, ∀ u v : ℤ, Box l H u v → u + v ≤ N →
    ∃ u' v', InL l H x y u' v' ∧ Shift l H x y u v u' v' := by
  intro N
  induction N with
  | zero =>
    intro u v hb hN
    obtain ⟨h1, h2, h3, h4⟩ := hb
    push_cast at hN
    exact ⟨u, v, ⟨⟨h1, h2, h3, h4⟩, by omega⟩, shift_refl u v⟩
  | succ N ih =>
    intro u v hb hN
    obtain ⟨h1, h2, h3, h4⟩ := hb
    push_cast at hN
    by_cases hc : l - x ≤ u ∧ H - y ≤ v
    · obtain ⟨u', v', hL, hs⟩ := ih (u - l + x) (v + y - H)
        ⟨by omega, by omega, by omega, by omega⟩ (by omega)
      exact ⟨u', v', hL, shift_trans (shift_of (-1) (-1) (by ring) (by ring)) hs⟩
    · exact ⟨u, v, ⟨⟨h1, h2, h3, h4⟩, hc⟩, shift_refl u v⟩

/-- Every lattice point is congruent to a point of the L-shape. -/
theorem reduce_L (U V : ℤ) : ∃ u v, InL l H x y u v ∧ Shift l H x y U V u v := by
  have hH0 : 0 < H := by omega
  have hs1 : Shift l H x y U V (U + V / H * x) (V % H) :=
    shift_of 0 (-(V / H)) (by ring) (by have := Int.mul_ediv_add_emod V H; linear_combination this)
  have hm0 : 0 ≤ V % H := Int.emod_nonneg V (by omega)
  have hm1 : V % H < H := Int.emod_lt_of_pos V hH0
  obtain ⟨u, v, hb, hs2⟩ : ∃ u v, Box l H u v ∧ Shift l H x y (U + V / H * x) (V % H) u v := by
    by_cases hU : 0 ≤ U + V / H * x
    · exact phase_pos hx hy hxl hyH (U + V / H * x).toNat _ _ hU (by omega) hm0 hm1
    · exact phase_neg hx hy hxl hyH (-(U + V / H * x)).toNat _ _ (by omega) (by omega) hm0 hm1
  have hb' := hb
  obtain ⟨h1, -, h3, -⟩ := hb'
  obtain ⟨u', v', hL, hs3⟩ := phase_corner hxl hyH (u + v).toNat u v hb (by omega)
  exact ⟨u', v', hL, shift_trans hs1 (shift_trans hs2 hs3)⟩

end Lshape

/-- **Covering by the L-shape.** With `n = p(p+1) + p x + (p+1) y` and
`a = -(p + 1 + x + y)`, every residue is `(u+v) • a + v` with
`u + v ≤ 2p - 1 + max x y`. -/
theorem cover_consec (n : ℕ) [NeZero n] (p x y : ℤ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxl : x < p + y) (hyh : y < p + 1 + x)
    (hn : (n : ℤ) = p * (p + 1) + p * x + (p + 1) * y) (r : ZMod n) :
    ∃ u v : ℕ, ((u + v : ℕ) : ℤ) ≤ 2 * p - 1 + max x y ∧
      r = (u + v) • (((-(p + 1 + x + y) : ℤ) : ZMod n)) + (v : ZMod n) := by
  have hN : (((p * (p + 1) + p * x + (p + 1) * y : ℤ)) : ZMod n) = 0 := by
    rw [← hn]; simp
  obtain ⟨u, v, ⟨⟨hu0, hul, hv0, hvH⟩, hc⟩, k1, k2, hu, hv⟩ :=
    reduce_L (l := p + y) (H := p + 1 + x) (x := x) (y := y) hx0 hy0 (by omega) (by omega)
      (-(r.val : ℤ)) (r.val : ℤ)
  refine ⟨u.toNat, v.toNat, ?_, ?_⟩
  · push_cast
    rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0]
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; omega
    · rw [max_eq_left hxy]; omega
  · have cu : ((u.toNat : ℕ) : ZMod n) = ((u : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hu0]
    have cv : ((v.toNat : ℕ) : ZMod n) = ((v : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hv0]
    rw [nsmul_eq_mul, Nat.cast_add, cu, cv, hu, hv]
    push_cast at hN ⊢
    rw [ZMod.natCast_zmod_val]
    linear_combination ((k1 : ZMod n) + (k2 : ZMod n)) * hN

end LeQiuOrderRatio

/-!
# Plagne's Conjecture 28 for `h ≥ 48` (Plagne, AIF 2004)

This module proves Conjecture 28 of Plagne (Ann. Inst. Fourier 54 (2004)) for every
order `h ≥ 48` (`conjecture28_of_ge_48`), unconditionally: Kneser's addition theorem is
proved here (`kneser_general`, `kneserHypothesis_holds`). It does not cover Conjecture 28
for `h ≤ 47`, and it neither states nor proves Plagne's Conjecture 2.
-/

universe u

namespace PlagneExactOrder

open Finset Pointwise

variable {n : ℕ}

/-- The number of ordered representations of `x` as a sum of exactly `k` elements of `A`
(ordered `k`-tuples of elements of `A` summing to `x`). -/
def reps (A : Finset (ZMod n)) (k : ℕ) (x : ZMod n) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => A).filter fun f => ∑ i, f i = x).card

theorem mem_nsmul_iff (A : Finset (ZMod n)) (k : ℕ) (x : ZMod n) :
    x ∈ k • A ↔ ∃ f : Fin k → ZMod n, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  induction k generalizing x with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
    · rintro ⟨_, _, h⟩; exact h.symm
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih y).1 hy
      refine ⟨Fin.snoc f a, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hf j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ i : Fin k, f i.castSucc, (ih _).2 ⟨_, fun i => hf _, rfl⟩,
        f (Fin.last k), hf _, ?_⟩
      simp [Fin.sum_univ_castSucc]

theorem mem_reps_filter {A : Finset (ZMod n)} {k : ℕ} {x : ZMod n} {f : Fin k → ZMod n} :
    f ∈ (Fintype.piFinset fun _ : Fin k => A).filter (fun f => ∑ i, f i = x) ↔
      (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  simp [Fintype.mem_piFinset]

/-- A chosen representation of an element of `k • A`. -/
noncomputable def rep (A : Finset (ZMod n)) (k : ℕ) (y : ZMod n) : Fin k → ZMod n :=
  if hy : y ∈ k • A then Classical.choose ((mem_nsmul_iff A k y).1 hy) else fun _ => 0

theorem rep_spec {A : Finset (ZMod n)} {k : ℕ} {y : ZMod n} (hy : y ∈ k • A) :
    (∀ i, rep A k y i ∈ A) ∧ ∑ i, rep A k y i = y := by
  unfold rep
  simp only [hy, dite_true]
  exact Classical.choose_spec ((mem_nsmul_iff A k y).1 hy)

theorem card_pairs_le_reps (A : Finset (ZMod n)) (k l : ℕ) (x : ZMod n) :
    ((k • A).filter (fun y => x - y ∈ l • A)).card ≤ reps A (k + l) x := by
  unfold reps
  refine Finset.card_le_card_of_injOn
    (fun y => Fin.append (rep A k y) (rep A l (x - y))) ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 := rep_spec hy1
    have h2 := rep_spec hy2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using h1.1 j
      · simpa using h2.1 j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [h1.2, h2.2]
      exact add_sub_cancel y x
  · intro y hy y' hy' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    have h1 := rep_spec hy.1
    have h1' := rep_spec hy'.1
    have : ∀ j : Fin k, rep A k y j = rep A k y' j := by
      intro j
      have := congrFun heq (Fin.castAdd l j)
      simpa using this
    rw [← h1.2, ← h1'.2]
    exact Finset.sum_congr rfl (fun j _ => this j)

theorem one_le_reps {A : Finset (ZMod n)} {k : ℕ} {x : ZMod n} (hx : x ∈ k • A) :
    1 ≤ reps A k x := by
  unfold reps
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  exact ⟨rep A k x, mem_reps_filter.2 (rep_spec hx)⟩

theorem reps_le_reps_add {A : Finset (ZMod n)} (k l : ℕ) (y w : ZMod n) (hw : w ∈ l • A) :
    reps A k y ≤ reps A (k + l) (y + w) := by
  unfold reps
  have hw' := rep_spec hw
  refine Finset.card_le_card_of_injOn (fun f => Fin.append f (rep A l w)) ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, mem_reps_filter] at hf
    rw [Finset.mem_coe, mem_reps_filter]
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hf.1 j
      · simpa using hw'.1 j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [hf.2, hw'.2]
  · intro f _ f' _ heq
    funext j
    have := congrFun heq (Fin.castAdd l j)
    simpa using this


/-! ## The fiber lemma -/

/-- A finite set `H` closed under `0`, addition and negation (a finite subgroup). -/
structure IsFinSub (H : Finset (ZMod n)) : Prop where
  zero_mem : (0 : ZMod n) ∈ H
  add_mem : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H
  neg_mem : ∀ a ∈ H, -a ∈ H

theorem IsFinSub.card_image_add {H : Finset (ZMod n)} (c : ZMod n) :
    (H.image (c + ·)).card = H.card :=
  Finset.card_image_of_injective _ (add_right_injective c)

theorem subset_add_of_zero_mem {H X : Finset (ZMod n)} (h0 : (0 : ZMod n) ∈ H) : X ⊆ X + H := by
  intro x hx
  exact Finset.mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩

/-- Inside an occupied coset, a large fiber pair fills the sum coset twice. -/
theorem fiber_two {H X Y : Finset (ZMod n)} (hH : IsFinSub H)
    (hcard : (X + H).card + (Y + H).card + 2 ≤ X.card + Y.card + H.card) :
    ∀ x0 ∈ X, ∀ y0 ∈ Y, ∀ g ∈ H, 2 ≤ (X.filter (fun x => x0 + y0 + g - x ∈ Y)).card := by
  intro x0 hx0 y0 hy0 g hg
  set C := H.image (x0 + ·) with hC
  set D := H.image (y0 + ·) with hD
  have hCc : C.card = H.card := IsFinSub.card_image_add (H := H) x0
  have hDc : D.card = H.card := IsFinSub.card_image_add (H := H) y0
  have hXC : X.card + C.card ≤ (X + H).card + (X ∩ C).card := by
    have hsub : X ∪ C ⊆ X + H := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact subset_add_of_zero_mem hH.zero_mem hz
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_add.2 ⟨x0, hx0, a, ha, rfl⟩
    have := Finset.card_union_add_card_inter X C
    have := Finset.card_le_card hsub
    omega
  have hYD : Y.card + D.card ≤ (Y + H).card + (Y ∩ D).card := by
    have hsub : Y ∪ D ⊆ Y + H := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact subset_add_of_zero_mem hH.zero_mem hz
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_add.2 ⟨y0, hy0, a, ha, rfl⟩
    have := Finset.card_union_add_card_inter Y D
    have := Finset.card_le_card hsub
    omega
  set z := x0 + y0 + g with hz
  set Q := C.filter (fun x => z - x ∈ Y) with hQ
  have hQc : (Y ∩ D).card ≤ Q.card := by
    have hsub : (Y ∩ D).image (fun y => z - y) ⊆ Q := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hyY, hyD⟩ := Finset.mem_inter.1 hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hyD
      rw [hQ, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hC, Finset.mem_image]
        refine ⟨g + -a, hH.add_mem _ hg _ (hH.neg_mem _ ha), ?_⟩
        rw [hz]; abel
      · have : z - (z - (y0 + a)) = y0 + a := sub_sub_cancel z _
        rw [this]; exact hyY
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (sub_right_injective)] at this
    exact this
  have hunion : ((X ∩ C) ∪ Q).card ≤ C.card := by
    apply Finset.card_le_card
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · exact (Finset.mem_inter.1 hw).2
    · exact (Finset.mem_filter.1 hw).1
  have hui := Finset.card_union_add_card_inter (X ∩ C) Q
  have hfin : (X ∩ C) ∩ Q ⊆ X.filter (fun x => z - x ∈ Y) := by
    intro w hw
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hw).1).1,
      (Finset.mem_filter.1 (Finset.mem_inter.1 hw).2).2⟩
  have := Finset.card_le_card hfin
  omega

/-! ## Kneser's theorem in `ZMod n` (statement; proved below as `kneserHypothesis_holds`) -/

/-- The stabilizer (period) of a subset of `ZMod n`. -/
def stab [NeZero n] (E : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter (fun g => E.image (g + ·) = E)

/-- **Kneser's addition theorem** in the finite cyclic groups `ZMod n`:
if `H` is the stabilizer of `A + B`, then `|A + H| + |B + H| ≤ |A + B| + |H|`.
This classical theorem (Kneser 1953; Plagne's Theorem 7) is not in Mathlib. It is stated
here as a `Prop` so that the reduction `conjecture28_of_ge_48_of_kneser` can be read on its
own; the module proves it as `kneserHypothesis_holds` (via `kneser_general`), so the final
theorem `conjecture28_of_ge_48` is unconditional. -/
def KneserHypothesis : Prop :=
  ∀ (n : ℕ) [NeZero n] (A B : Finset (ZMod n)), A.Nonempty → B.Nonempty →
    (A + stab (A + B)).card + (B + stab (A + B)).card ≤ (A + B).card + (stab (A + B)).card

theorem stab_isFinSub [NeZero n] (E : Finset (ZMod n)) : IsFinSub (stab E) where
  zero_mem := by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
    exact Finset.image_id'
  add_mem a ha b hb := by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    have : E.image (fun x => a + b + x) = (E.image (fun x => b + x)).image (fun x => a + x) := by
      rw [Finset.image_image]
      congr 1
      funext x
      simp [Function.comp, add_assoc]
    rw [this, hb, ha]
  neg_mem a ha := by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    conv_lhs => rw [← ha]
    rw [Finset.image_image]
    have : ((fun x => -a + x) ∘ fun x => a + x) = id := by
      funext x; simp
    rw [this, Finset.image_id]

theorem add_stab_subset [NeZero n] (E : Finset (ZMod n)) {z g : ZMod n} (hz : z ∈ E)
    (hg : g ∈ stab E) : z + g ∈ E := by
  simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rw [← hg]
  exact Finset.mem_image.2 ⟨z, hz, add_comm g z⟩

/-- Consequence of Kneser used in the proof: if `|X + Y| ≤ |X| + |Y| - 2`, or
`|X - Y| ≤ |X| + |Y| - 2`, then there is a finite subgroup `H` with at least two elements such
that every element of `(X + Y) + H` has at least two representations `x + y`. -/
theorem kneser_step (hK : KneserHypothesis) [NeZero n] {X Y : Finset (ZMod n)}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hsmall : (X + Y).card + 2 ≤ X.card + Y.card ∨ (X - Y).card + 2 ≤ X.card + Y.card) :
    ∃ H : Finset (ZMod n), IsFinSub H ∧ 2 ≤ H.card ∧
      ∀ x0 ∈ X, ∀ y0 ∈ Y, ∀ g ∈ H, 2 ≤ (X.filter (fun x => x0 + y0 + g - x ∈ Y)).card := by
  rcases hsmall with hs | hs
  · have hk := hK n X Y hX hY
    have hH := stab_isFinSub (X + Y)
    have h1 := Finset.card_le_card (subset_add_of_zero_mem (X := X) hH.zero_mem)
    have h2 := Finset.card_le_card (subset_add_of_zero_mem (X := Y) hH.zero_mem)
    refine ⟨stab (X + Y), hH, by omega, fiber_two hH (by omega)⟩
  · have hY' : (-Y).Nonempty := hY.neg
    have hk := hK n X (-Y) hX hY'
    rw [← sub_eq_add_neg] at hk
    have hH := stab_isFinSub (X - Y)
    have hnegH : -stab (X - Y) = stab (X - Y) := by
      ext x
      simp only [Finset.mem_neg]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hH.neg_mem y hy
      · intro hx
        exact ⟨-x, hH.neg_mem x hx, neg_neg x⟩
    have hYH : (-Y + stab (X - Y)).card = (Y + stab (X - Y)).card := by
      rw [← Finset.card_neg (-Y + stab (X - Y)), neg_add, neg_neg, hnegH]
    rw [hYH] at hk
    have h1 := Finset.card_le_card (subset_add_of_zero_mem (X := X) hH.zero_mem)
    have h2 := Finset.card_le_card (subset_add_of_zero_mem (X := Y) hH.zero_mem)
    refine ⟨stab (X - Y), hH, by omega, fiber_two hH (by omega)⟩


/-! ## Proof of Kneser's theorem (DeVos's argument) -/

section KneserProof

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A finite set closed under `0`, addition and negation. -/
structure IsSubgrp (H : Finset G) : Prop where
  zero_mem : (0 : G) ∈ H
  add_mem : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H
  neg_mem : ∀ a ∈ H, -a ∈ H

omit [DecidableEq G] in
theorem IsSubgrp.sub_mem {H : Finset G} (hH : IsSubgrp H) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    a - b ∈ H := by
  rw [sub_eq_add_neg]; exact hH.add_mem _ ha _ (hH.neg_mem _ hb)

/-- The stabilizer (period) of a finite set, as a finite set. -/
def stabG (E : Finset G) : Finset G := (E - E).filter (fun g => E.image (g + ·) = E)

theorem image_add_eq_of_forall {E : Finset G} {g : G} (h : ∀ x ∈ E, g + x ∈ E) :
    E.image (g + ·) = E :=
  eq_of_subset_of_card_le (image_subset_iff.2 h)
    (card_image_of_injective _ (add_right_injective g)).ge

theorem mem_stabG {E : Finset G} (hE : E.Nonempty) {g : G} :
    g ∈ stabG E ↔ ∀ x ∈ E, g + x ∈ E := by
  unfold stabG
  rw [mem_filter]
  constructor
  · rintro ⟨_, h⟩ x hx
    rw [← h]; exact mem_image_of_mem _ hx
  · intro h
    refine ⟨?_, image_add_eq_of_forall h⟩
    obtain ⟨e, he⟩ := hE
    exact mem_sub.2 ⟨g + e, h e he, e, he, by abel⟩

theorem stabG_isSubgrp {E : Finset G} (hE : E.Nonempty) : IsSubgrp (stabG E) where
  zero_mem := (mem_stabG hE).2 (fun x hx => by simpa using hx)
  add_mem a ha b hb := by
    rw [mem_stabG hE] at ha hb ⊢
    intro x hx
    rw [add_assoc]; exact ha _ (hb x hx)
  neg_mem a ha := by
    rw [mem_stabG hE] at ha ⊢
    have himg := image_add_eq_of_forall ha
    intro x hx
    rw [← himg] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    simpa using hy

theorem stabG_add_mem {E : Finset G} (hE : E.Nonempty) {g x : G} (hg : g ∈ stabG E)
    (hx : x ∈ E) : x + g ∈ E := by
  rw [add_comm]; exact (mem_stabG hE).1 hg x hx

/-- Cosets. -/
def coset (c : G) (H : Finset G) : Finset G := H.image (c + ·)

theorem card_coset (c : G) (H : Finset G) : (coset c H).card = H.card :=
  card_image_of_injective _ (add_right_injective c)

theorem mem_coset {H : Finset G} (_hH : IsSubgrp H) {c x : G} : x ∈ coset c H ↔ x - c ∈ H := by
  unfold coset
  rw [mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩; simpa using hh
  · intro hx; exact ⟨x - c, hx, by abel⟩

theorem self_mem_coset {H : Finset G} (hH : IsSubgrp H) (c : G) : c ∈ coset c H := by
  rw [mem_coset hH, sub_self]; exact hH.zero_mem

theorem coset_eq_of_mem {H : Finset G} (hH : IsSubgrp H) {c x : G} (hx : x ∈ coset c H) :
    coset x H = coset c H := by
  ext y
  rw [mem_coset hH, mem_coset hH] at *
  constructor
  · intro hy
    have := hH.add_mem _ hy _ hx
    simpa using this
  · intro hy
    have := hH.sub_mem hy hx
    simpa using this

theorem coset_subset_of_periodic {H S : Finset G} (hS : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) {c : G}
    (hc : c ∈ S) : coset c H ⊆ S := by
  intro y hy
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hy
  exact hS c hc h hh

theorem add_subgrp_periodic {H : Finset G} (hH : IsSubgrp H) (U : Finset G) :
    ∀ x ∈ U + H, ∀ h ∈ H, x + h ∈ U + H := by
  intro x hx h hh
  obtain ⟨u, hu, h', hh', rfl⟩ := mem_add.1 hx
  exact mem_add.2 ⟨u, hu, h' + h, hH.add_mem _ hh' _ hh, by abel⟩

theorem subset_add_subgrp {H : Finset G} (hH : IsSubgrp H) (U : Finset G) : U ⊆ U + H :=
  fun x hx => mem_add.2 ⟨x, hx, 0, hH.zero_mem, add_zero x⟩

theorem add_subgrp_mono {H H' : Finset G} (hsub : H' ⊆ H) (U : Finset G) : U + H' ⊆ U + H :=
  add_subset_add_left hsub

/-- The additive subgroup with carrier a finite subgroup. -/
def IsSubgrp.toAddSubgroup {H : Finset G} (hH : IsSubgrp H) : AddSubgroup G where
  carrier := ↑H
  add_mem' := fun {a b} ha hb => hH.add_mem a ha b hb
  zero_mem' := hH.zero_mem
  neg_mem' := fun {a} ha => hH.neg_mem a ha

/-- A set periodic under a finite subgroup `H` has cardinality `|H|` times the number of
cosets it meets. -/
theorem periodic_card {H : Finset G} (hH : IsSubgrp H) {S : Finset G}
    (hS : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) [DecidableEq (G ⧸ hH.toAddSubgroup)] :
    S.card = (S.image (QuotientAddGroup.mk' hH.toAddSubgroup)).card * H.card := by
  rw [card_eq_sum_card_image (QuotientAddGroup.mk' hH.toAddSubgroup) S]
  apply sum_const_nat
  intro c hc
  obtain ⟨s0, hs0, rfl⟩ := mem_image.1 hc
  have : S.filter (fun x => QuotientAddGroup.mk' hH.toAddSubgroup x =
      QuotientAddGroup.mk' hH.toAddSubgroup s0) = coset s0 H := by
    ext x
    rw [mem_filter, mem_coset hH, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq]
    constructor
    · rintro ⟨_, hx⟩
      have := hH.neg_mem _ hx
      have e : -(-x + s0) = x - s0 := by abel
      rw [e] at this; exact this
    · intro hx
      refine ⟨?_, ?_⟩
      · have := hS s0 hs0 _ hx
        simpa using this
      · have := hH.neg_mem _ hx
        have e : -(x - s0) = -x + s0 := by abel
        rw [e] at this; exact this
  rw [this, card_coset]

theorem dvd_card_of_periodic {H : Finset G} (hH : IsSubgrp H) {S : Finset G}
    (hS : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) : H.card ∣ S.card := by
  classical
  rw [periodic_card hH hS]
  exact Dvd.intro_left _ rfl

/-- The coset inequality: `|U + H| - |U + H'| ≥ |H| - |(U ∩ (c + H)) + H'|` when `H' ⊆ H` and
`U` meets `c + H`. -/
theorem coset_ineq {H H' U : Finset G} (hH : IsSubgrp H) (hsub : H' ⊆ H) {c : G}
    (hc : (U ∩ coset c H).Nonempty) :
    H.card + (U + H').card ≤ (U + H).card + ((U ∩ coset c H) + H').card := by
  have h1 : (U + H') ∪ coset c H ⊆ U + H := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact add_subgrp_mono hsub U hx
    · obtain ⟨v, hv⟩ := hc
      rw [mem_inter] at hv
      rw [mem_coset hH] at hx
      have hv2 := (mem_coset hH).1 hv.2
      refine mem_add.2 ⟨v, hv.1, x - v, ?_, by abel⟩
      have := hH.sub_mem hx hv2
      have e : x - c - (v - c) = x - v := by abel
      rwa [e] at this
  have h2 : (U + H') ∩ coset c H ⊆ (U ∩ coset c H) + H' := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨u, hu, h', hh', rfl⟩ := mem_add.1 hx.1
    refine mem_add.2 ⟨u, mem_inter.2 ⟨hu, ?_⟩, h', hh', rfl⟩
    rw [mem_coset hH] at hx ⊢
    have := hH.sub_mem hx.2 (hsub hh')
    have e : u + h' - c - h' = u - c := by abel
    rwa [e] at this
  have h3 := card_union_add_card_inter (U + H') (coset c H)
  have h4 := card_le_card h1
  have h5 := card_le_card h2
  rw [card_coset] at h3
  omega



/-- The Kneser inequality `|X + K| + |Y + K| ≤ |X + Y| + |K|` for `K = stab(X + Y)`. -/
def KneserIneq (X Y : Finset G) : Prop :=
  (X + stabG (X + Y)).card + (Y + stabG (X + Y)).card ≤ (X + Y).card + (stabG (X + Y)).card

theorem inter_add_union_subset (X Y : Finset G) : (X ∩ Y) + (X ∪ Y) ⊆ X + Y := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
  rw [mem_inter] at hu
  rcases mem_union.1 hv with hv | hv
  · exact mem_add.2 ⟨v, hv, u, hu.2, add_comm v u⟩
  · exact mem_add.2 ⟨u, hu.1, v, hv, rfl⟩

omit [DecidableEq G] in
theorem add_dvd_le {a b c d : ℕ} (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c)
    (h : a + b < c) : a + b + d ≤ c := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  have : a' + b' < c' := by
    by_contra hne
    have : d * c' ≤ d * a' + d * b' := by rw [← mul_add]; exact Nat.mul_le_mul_left d (by omega)
    omega
  have : d * a' + d * b' + d = d * (a' + b' + 1) := by ring
  rw [this]
  exact Nat.mul_le_mul_left d (by omega)

theorem mem_coset_add {H : Finset G} (hH : IsSubgrp H) {p q x y : G} (hx : x ∈ coset p H)
    (hy : y ∈ coset q H) : x + y ∈ coset (p + q) H := by
  rw [mem_coset hH] at *
  have := hH.add_mem _ hx _ hy
  have e : x - p + (y - q) = x + y - (p + q) := by abel
  rwa [e] at this

/-- DeVos's argument when `stab(X + Y)` is trivial and `∅ ≠ X ∩ Y ≠ X`. -/
theorem devos_main (X Y : Finset G)
    (IH : ∀ X' Y' : Finset G, X'.Nonempty → Y'.Nonempty →
      (X' + Y').card + X'.card < (X + Y).card + X.card → KneserIneq X' Y')
    (hstab : ∀ g, (∀ z ∈ X + Y, g + z ∈ X + Y) → g = 0)
    (hXY : (X ∩ Y).Nonempty) (hXY' : X ∩ Y ≠ X) :
    X.card + Y.card ≤ (X + Y).card + 1 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hX : X.Nonempty := hXY.mono Finset.inter_subset_left
  have hU : (X ∪ Y).Nonempty := hX.mono Finset.subset_union_left
  have hcardIU := card_union_add_card_inter X Y
  -- portions
  set IsPortion : Finset G → Prop := fun Z => Z ⊆ X + Y ∧ Z.Nonempty ∧
    (X ∩ Y).card + ((X ∪ Y) + stabG Z).card ≤ Z.card + (stabG Z).card with hIsPortion
  have hZ0 : IsPortion ((X ∩ Y) + (X ∪ Y)) := by
    refine ⟨inter_add_union_subset X Y, hXY.add hU, ?_⟩
    have hm : ((X ∩ Y) + (X ∪ Y)).card + (X ∩ Y).card < (X + Y).card + X.card := by
      have h1 := card_le_card (inter_add_union_subset X Y)
      have h2 : (X ∩ Y).card < X.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, hXY'⟩)
      omega
    have hk := IH _ _ hXY hU hm
    unfold KneserIneq at hk
    have := card_le_card (subset_add_subgrp (stabG_isSubgrp (hXY.add hU)) (X ∩ Y))
    omega
  obtain ⟨Z, hZP, hZmin⟩ := exists_min_image ((X + Y).powerset.filter IsPortion)
    (fun Z => (stabG Z).card) ⟨_, mem_filter.2 ⟨mem_powerset.2 hZ0.1, hZ0⟩⟩
  rw [mem_filter] at hZP
  obtain ⟨_, hZsub, hZne, hZpor⟩ := hZP
  have hmin : ∀ Z', IsPortion Z' → (stabG Z).card ≤ (stabG Z').card := fun Z' hZ' =>
    hZmin Z' (mem_filter.2 ⟨mem_powerset.2 hZ'.1, hZ'⟩)
  set H := stabG Z with hHdef
  have hH : IsSubgrp H := stabG_isSubgrp hZne
  have hZper : ∀ x ∈ Z, ∀ h ∈ H, x + h ∈ Z := fun x hx h hh => stabG_add_mem hZne hh hx
  -- H is nontrivial
  have hH2 : 2 ≤ H.card := by
    by_contra hH1
    have h1 := card_le_card (subset_add_subgrp hH (X ∪ Y))
    have h2 := card_le_card hZsub
    omega
  -- a coset of H not contained in X + Y
  obtain ⟨a, ha, b, hb, hC⟩ : ∃ a ∈ X, ∃ b ∈ Y, ¬ coset (a + b) H ⊆ X + Y := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have : H ⊆ {0} := by
      intro g hg
      rw [mem_singleton]
      apply hstab
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      apply hall x hx y hy
      rw [mem_coset hH]; simpa using hg
    have := card_le_card this
    rw [card_singleton] at this
    omega
  set C := coset (a + b) H with hCdef
  have hZC : ∀ z ∈ Z, z ∉ C := by
    intro z hz hzC
    apply hC
    rw [hCdef, ← coset_eq_of_mem hH hzC]
    exact (coset_subset_of_periodic hZper hz).trans hZsub
  have hZcard : 1 ≤ Z.card := card_pos.2 hZne
  -- the key claim for a pair of fibers
  have key : ∀ P Q : Finset G, P ⊆ X → Q ⊆ Y → P.Nonempty → Q.Nonempty → P + Q ⊆ C →
      stabG (P + Q) ⊆ H ∧ IsSubgrp (stabG (P + Q)) ∧
      ((X ∪ Y) + H).card + (P + stabG (P + Q)).card + (Q + stabG (P + Q)).card <
        H.card + ((X ∪ Y) + stabG (P + Q)).card ∧
      (P + stabG (P + Q)).card + (Q + stabG (P + Q)).card ≤ (P + Q).card + (stabG (P + Q)).card ∧
      Z.card + (P + Q).card ≤ (X + Y).card := by
    intro P Q hPX hQY hP hQ hWC
    have hWne : (P + Q).Nonempty := hP.add hQ
    have hWXY : P + Q ⊆ X + Y := add_subset_add hPX hQY
    have hWneC : ¬ C ⊆ P + Q := fun h => hC (h.trans hWXY)
    have hHw : IsSubgrp (stabG (P + Q)) := stabG_isSubgrp hWne
    have inH : ∀ g w, w ∈ C → g + w ∈ C → g ∈ H := by
      intro g w hw hgw
      rw [hCdef, mem_coset hH] at hw hgw
      have := hH.sub_mem hgw hw
      have e : g + w - (a + b) - (w - (a + b)) = g := by abel
      rwa [e] at this
    have c1 : stabG (P + Q) ⊆ H := by
      intro g hg
      obtain ⟨w, hw⟩ := id hWne
      exact inH g w (hWC hw) (hWC ((mem_stabG hWne).1 hg w hw))
    have c2 : (stabG (P + Q)).card < H.card := by
      rcases lt_or_eq_of_le (card_le_card c1) with h | h
      · exact h
      · exfalso
        have heq : stabG (P + Q) = H := eq_of_subset_of_card_le c1 h.ge
        obtain ⟨w, hw⟩ := id hWne
        apply hWneC
        rw [hCdef, ← coset_eq_of_mem hH (hWC hw)]
        apply coset_subset_of_periodic _ hw
        intro x hx h hh
        rw [← heq] at hh
        exact stabG_add_mem hWne hh hx
    have hZWne : (Z ∪ (P + Q)).Nonempty := hZne.mono Finset.subset_union_left
    have hdisj : Disjoint Z (P + Q) := by
      rw [Finset.disjoint_left]
      intro x hxZ hxW
      exact hZC x hxZ (hWC hxW)
    have c3 : stabG (Z ∪ (P + Q)) = stabG (P + Q) := by
      ext g
      constructor
      · intro hg
        have hgZW := (mem_stabG hZWne).1 hg
        have hng := (mem_stabG hZWne).1 ((stabG_isSubgrp hZWne).neg_mem _ hg)
        obtain ⟨w0, hw0⟩ := id hWne
        have hgH : g ∈ H := by
          rcases mem_union.1 (hgZW w0 (mem_union_right _ hw0)) with h1 | h1
          · exfalso
            apply hWneC
            rw [hCdef, ← coset_eq_of_mem hH (hWC hw0)]
            intro y hy
            obtain ⟨h, hh, rfl⟩ := mem_image.1 hy
            have h2 : g + w0 + h ∈ Z := hZper _ h1 h hh
            have h3 := hng _ (mem_union_left _ h2)
            have e : -g + (g + w0 + h) = w0 + h := by abel
            rw [e] at h3
            rcases mem_union.1 h3 with h4 | h4
            · exfalso
              apply hZC _ h4
              rw [hCdef, ← coset_eq_of_mem hH (hWC hw0)]
              exact mem_image_of_mem _ hh
            · exact h4
          · exact inH g w0 (hWC hw0) (hWC h1)
        rw [mem_stabG hWne]
        intro w hw
        rcases mem_union.1 (hgZW w (mem_union_right _ hw)) with h1 | h1
        · exfalso
          apply hZC _ h1
          rw [hCdef, mem_coset hH]
          have := hH.add_mem _ hgH _ ((mem_coset hH).1 (hWC hw))
          have e : g + (w - (a + b)) = g + w - (a + b) := by abel
          rwa [e] at this
        · exact h1
      · intro hg
        have hgH := c1 hg
        rw [mem_stabG hZWne]
        intro x hx
        rcases mem_union.1 hx with h1 | h1
        · exact mem_union_left _ (by rw [add_comm]; exact hZper x h1 g hgH)
        · exact mem_union_right _ ((mem_stabG hWne).1 hg x h1)
    have c5 : Z.card + (P + Q).card ≤ (X + Y).card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset hZsub hWXY)
    have c4 : (P + stabG (P + Q)).card + (Q + stabG (P + Q)).card ≤
        (P + Q).card + (stabG (P + Q)).card := by
      have hm : (P + Q).card + P.card < (X + Y).card + X.card := by
        have := card_le_card hPX
        omega
      exact IH P Q hP hQ hm
    have hnotpor : ¬ IsPortion (Z ∪ (P + Q)) := by
      intro hpor
      have := hmin _ hpor
      rw [c3] at this
      omega
    have c6 : (Z ∪ (P + Q)).card + (stabG (P + Q)).card <
        (X ∩ Y).card + ((X ∪ Y) + stabG (P + Q)).card := by
      by_contra hne
      apply hnotpor
      refine ⟨union_subset hZsub hWXY, hZWne, ?_⟩
      rw [c3]
      omega
    rw [card_union_of_disjoint hdisj] at c6
    refine ⟨c1, hHw, ?_, c4, c5⟩
    omega
  -- the four fibers
  have haC : a ∈ coset a H := self_mem_coset hH a
  have hbC : b ∈ coset b H := self_mem_coset hH b
  have hX1ne : (X ∩ coset a H).Nonempty := ⟨a, mem_inter.2 ⟨ha, haC⟩⟩
  have hY1ne : (Y ∩ coset b H).Nonempty := ⟨b, mem_inter.2 ⟨hb, hbC⟩⟩
  have hW1C : (X ∩ coset a H) + (Y ∩ coset b H) ⊆ C := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    exact mem_coset_add hH (mem_inter.1 hx).2 (mem_inter.1 hy).2
  have hW2C : (X ∩ coset b H) + (Y ∩ coset a H) ⊆ C := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have := mem_coset_add hH (mem_inter.1 hx).2 (mem_inter.1 hy).2
    rwa [add_comm b a] at this
  obtain ⟨k1a, k1b, k1c, k1d, k1e⟩ := key _ _ Finset.inter_subset_left Finset.inter_subset_left
    hX1ne hY1ne hW1C
  have hUa : ((X ∪ Y) ∩ coset a H).Nonempty := ⟨a, mem_inter.2 ⟨mem_union_left _ ha, haC⟩⟩
  have hUb : ((X ∪ Y) ∩ coset b H).Nonempty := ⟨b, mem_inter.2 ⟨mem_union_right _ hb, hbC⟩⟩
  have hinterA : (X ∪ Y) ∩ coset a H = (X ∩ coset a H) ∪ (Y ∩ coset a H) :=
    union_inter_distrib_right X Y _
  have hinterB : (X ∪ Y) ∩ coset b H = (X ∩ coset b H) ∪ (Y ∩ coset b H) :=
    union_inter_distrib_right X Y _
  have hY2ne : (Y ∩ coset a H).Nonempty := by
    by_contra hY2e
    rw [not_nonempty_iff_eq_empty] at hY2e
    have := coset_ineq hH k1a hUa
    rw [hinterA, hY2e, union_empty] at this
    omega
  have hX2ne : (X ∩ coset b H).Nonempty := by
    by_contra hX2e
    rw [not_nonempty_iff_eq_empty] at hX2e
    have := coset_ineq hH k1a hUb
    rw [hinterB, hX2e, empty_union] at this
    omega
  have hab : coset a H ≠ coset b H := by
    intro hab
    have h1 := coset_ineq hH k1a hUa
    set H1 := stabG ((X ∩ coset a H) + (Y ∩ coset b H)) with hH1
    have hsub : ((X ∪ Y) ∩ coset a H) + H1 ⊆ ((X ∩ coset a H) + H1) ∪ ((Y ∩ coset b H) + H1) := by
      intro z hz
      obtain ⟨u, hu, h, hh, rfl⟩ := mem_add.1 hz
      rw [mem_inter] at hu
      rcases mem_union.1 hu.1 with hu1 | hu1
      · exact mem_union_left _ (mem_add.2 ⟨u, mem_inter.2 ⟨hu1, hu.2⟩, h, hh, rfl⟩)
      · refine mem_union_right _ (mem_add.2 ⟨u, mem_inter.2 ⟨hu1, ?_⟩, h, hh, rfl⟩)
        rw [← hab]; exact hu.2
    have h2 := card_le_card hsub
    have h3 := card_union_le ((X ∩ coset a H) + H1) ((Y ∩ coset b H) + H1)
    omega
  have habdisj : Disjoint (coset a H) (coset b H) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((coset_eq_of_mem hH hxa).symm.trans (coset_eq_of_mem hH hxb))
  obtain ⟨k2a, k2b, k2c, k2d, k2e⟩ := key _ _ Finset.inter_subset_left Finset.inter_subset_left
    hX2ne hY2ne hW2C
  -- inequality (2)
  have two : ∀ (P Q K : Finset G), IsSubgrp K → K ⊆ H →
      ((X ∪ Y) + H).card + (P + K).card + (Q + K).card < H.card + ((X ∪ Y) + K).card →
      P.card + Q.card + K.card ≤ H.card := by
    intro P Q K hK hKH h1
    have h2 := card_le_card (add_subgrp_mono hKH (X ∪ Y))
    have h3 : (P + K).card + (Q + K).card < H.card := by omega
    have h4 := add_dvd_le (dvd_card_of_periodic hK (add_subgrp_periodic hK P))
      (dvd_card_of_periodic hK (add_subgrp_periodic hK Q))
      (dvd_card_of_periodic hK (fun x hx h hh => hH.add_mem _ hx _ (hKH hh))) h3
    have h5 := card_le_card (subset_add_subgrp hK P)
    have h6 := card_le_card (subset_add_subgrp hK Q)
    omega
  have two1 := two _ _ _ k1b k1a k1c
  have two2 := two _ _ _ k2b k2a k2c
  -- the uncovered parts of the two cosets
  have hcosU : ∀ c ∈ X ∪ Y, coset c H ⊆ (X ∪ Y) + H := by
    intro c hc x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    exact mem_add.2 ⟨c, hc, h, hh, rfl⟩
  have hAB : (X ∪ Y).card + (coset a H \ (X ∪ Y)).card + (coset b H \ (X ∪ Y)).card ≤
      ((X ∪ Y) + H).card := by
    have hd1 : Disjoint (X ∪ Y) (coset a H \ (X ∪ Y)) := disjoint_sdiff
    have hd2 : Disjoint ((X ∪ Y) ∪ (coset a H \ (X ∪ Y))) (coset b H \ (X ∪ Y)) := by
      rw [disjoint_union_left]
      exact ⟨disjoint_sdiff, habdisj.mono sdiff_subset sdiff_subset⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]
    apply card_le_card
    refine union_subset (union_subset (subset_add_subgrp hH _) ?_) ?_
    · exact sdiff_subset.trans (hcosU a (mem_union_left _ ha))
    · exact sdiff_subset.trans (hcosU b (mem_union_right _ hb))
  have hcovA : H.card ≤ (coset a H \ (X ∪ Y)).card + (X ∩ coset a H).card +
      (Y ∩ coset a H).card := by
    have : coset a H ⊆ (coset a H \ (X ∪ Y)) ∪ (X ∩ coset a H) ∪ (Y ∩ coset a H) := by
      intro x hx
      by_cases hxU : x ∈ X ∪ Y
      · rcases mem_union.1 hxU with h | h
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨h, hx⟩))
        · exact mem_union_right _ (mem_inter.2 ⟨h, hx⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hx, hxU⟩))
    have h1 := card_le_card this
    have h2 := card_union_le ((coset a H \ (X ∪ Y)) ∪ (X ∩ coset a H)) (Y ∩ coset a H)
    have h3 := card_union_le (coset a H \ (X ∪ Y)) (X ∩ coset a H)
    rw [card_coset] at h1
    omega
  have hcovB : H.card ≤ (coset b H \ (X ∪ Y)).card + (X ∩ coset b H).card +
      (Y ∩ coset b H).card := by
    have : coset b H ⊆ (coset b H \ (X ∪ Y)) ∪ (X ∩ coset b H) ∪ (Y ∩ coset b H) := by
      intro x hx
      by_cases hxU : x ∈ X ∪ Y
      · rcases mem_union.1 hxU with h | h
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨h, hx⟩))
        · exact mem_union_right _ (mem_inter.2 ⟨h, hx⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hx, hxU⟩))
    have h1 := card_le_card this
    have h2 := card_union_le ((coset b H \ (X ∪ Y)) ∪ (X ∩ coset b H)) (Y ∩ coset b H)
    have h3 := card_union_le (coset b H \ (X ∪ Y)) (X ∩ coset b H)
    rw [card_coset] at h1
    omega
  have e1 := card_le_card (subset_add_subgrp k1b (X ∩ coset a H))
  have e2 := card_le_card (subset_add_subgrp k1b (Y ∩ coset b H))
  have e3 := card_le_card (subset_add_subgrp k2b (X ∩ coset b H))
  have e4 := card_le_card (subset_add_subgrp k2b (Y ∩ coset a H))
  omega



theorem add_singleton_zero' (X : Finset G) : X + {0} = X := by
  ext x; simp [mem_add]

theorem add_image_add_right (X Y : Finset G) (t : G) :
    X + Y.image (· + t) = (X + Y).image (· + t) := by
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y + t, ⟨y, hy, rfl⟩, by abel⟩

end KneserProof

/-- **Kneser's addition theorem** (abelian groups), following DeVos's proof:
for finite nonempty `X, Y` with `K = stab(X + Y)`, `|X + K| + |Y + K| ≤ |X + Y| + |K|`. -/
theorem kneser_general : ∀ (m : ℕ) (G : Type u) [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G), X.Nonempty → Y.Nonempty → (X + Y).card + X.card = m → KneserIneq X Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro G _ _ X Y hX hY hm
  have IH : ∀ X' Y' : Finset G, X'.Nonempty → Y'.Nonempty →
      (X' + Y').card + X'.card < (X + Y).card + X.card → KneserIneq X' Y' :=
    fun X' Y' h1 h2 h3 => IHm _ (by omega) G X' Y' h1 h2 rfl
  have hXYne := hX.add hY
  have hK := stabG_isSubgrp hXYne
  have hper : ∀ x ∈ X + Y, ∀ h ∈ stabG (X + Y), x + h ∈ X + Y :=
    fun x hx h hh => stabG_add_mem hXYne hh hx
  by_cases hK2 : 2 ≤ (stabG (X + Y)).card
  · -- pass to the quotient by the stabilizer
    classical
    set φ := QuotientAddGroup.mk' hK.toAddSubgroup with hφ
    have hsum : X.image φ + Y.image φ = (X + Y).image φ := (image_add (f := φ)).symm
    have hcXY := periodic_card hK hper
    have himgX : (X + stabG (X + Y)).image φ = X.image φ := by
      ext c
      simp only [mem_image, mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, h, hh, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h0 : φ h = 0 := by
          rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hh
        rw [map_add, h0, add_zero]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, 0, hK.zero_mem, add_zero x⟩, rfl⟩
    have himgY : (Y + stabG (X + Y)).image φ = Y.image φ := by
      ext c
      simp only [mem_image, mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, h, hh, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h0 : φ h = 0 := by
          rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hh
        rw [map_add, h0, add_zero]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, 0, hK.zero_mem, add_zero x⟩, rfl⟩
    have hcX := periodic_card hK (add_subgrp_periodic hK X)
    have hcY := periodic_card hK (add_subgrp_periodic hK Y)
    rw [himgX] at hcX
    rw [himgY] at hcY
    -- the stabilizer of the image is trivial
    have hst : stabG (X.image φ + Y.image φ) = {0} := by
      rw [hsum]
      have hne : ((X + Y).image φ).Nonempty := hXYne.image φ
      ext γ
      rw [mem_singleton]
      constructor
      · intro hγ
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective hK.toAddSubgroup γ
        have hg : g ∈ stabG (X + Y) := by
          rw [mem_stabG hXYne]
          intro z hz
          have h1 := (mem_stabG hne).1 hγ (φ z) (mem_image_of_mem _ hz)
          rw [← map_add] at h1
          obtain ⟨w, hw, hwe⟩ := mem_image.1 h1
          rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq] at hwe
          have := hper w hw _ hwe
          simpa using this
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hg
      · rintro rfl
        exact (stabG_isSubgrp (hne)).zero_mem
    have hmeas : (X.image φ + Y.image φ).card + (X.image φ).card < m := by
      rw [hsum]
      have h1 : 1 ≤ ((X + Y).image φ).card := card_pos.2 (hXYne.image φ)
      have h2 := card_image_le (s := X) (f := φ)
      have h3 : ((X + Y).image φ).card * 2 ≤ (X + Y).card := by
        rw [hcXY]; exact Nat.mul_le_mul_left _ hK2
      omega
    have hq := IHm _ hmeas (G ⧸ hK.toAddSubgroup) (X.image φ) (Y.image φ) (hX.image φ)
      (hY.image φ) rfl
    unfold KneserIneq at hq
    rw [hst, add_singleton_zero', add_singleton_zero', card_singleton, hsum] at hq
    unfold KneserIneq
    rw [hcX, hcY, hcXY, ← add_mul]
    calc ((X.image φ).card + (Y.image φ).card) * (stabG (X + Y)).card
        ≤ (((X + Y).image φ).card + 1) * (stabG (X + Y)).card := Nat.mul_le_mul_right _ hq
      _ = _ := by ring
  · -- trivial stabilizer
    have hK1 : stabG (X + Y) = {0} := by
      apply eq_singleton_iff_unique_mem.2
      refine ⟨hK.zero_mem, fun g hg => ?_⟩
      have := card_le_one.1 (by omega) g hg 0 hK.zero_mem
      exact this
    unfold KneserIneq
    rw [hK1, add_singleton_zero', add_singleton_zero', card_singleton]
    have hstab : ∀ g, (∀ z ∈ X + Y, g + z ∈ X + Y) → g = 0 := by
      intro g hg
      have := (mem_stabG hXYne).2 hg
      rw [hK1, mem_singleton] at this
      exact this
    by_cases hX1 : X.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hX1
      have hsx : {x} + Y = Y.image (x + ·) := by
        ext z; simp only [mem_add, mem_singleton, mem_image, exists_eq_left]
      rw [hsx, card_image_of_injective _ (add_right_injective x), card_singleton]
      omega
    · have hX1' : 1 < X.card := by
        have := card_pos.2 hX; omega
      obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.1 hX1'
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Y, y + (x' - x) ∉ Y := by
        by_contra hall
        simp only [not_exists, not_and, not_not] at hall
        have : x' - x = 0 := by
          apply hstab
          intro z hz
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
          exact mem_add.2 ⟨u, hu, v + (x' - x), hall v hv, by abel⟩
        exact hxx' (sub_eq_zero.1 this).symm
      set Y' := Y.image (· + (x - y)) with hY'
      have hXY' : X + Y' = (X + Y).image (· + (x - y)) := add_image_add_right X Y _
      have hcY' : Y'.card = Y.card := card_image_of_injective _ (add_left_injective _)
      have hcXY' : (X + Y').card = (X + Y).card := by
        rw [hXY']; exact card_image_of_injective _ (add_left_injective _)
      have hstab' : ∀ g, (∀ z ∈ X + Y', g + z ∈ X + Y') → g = 0 := by
        intro g hg
        apply hstab
        intro z hz
        have h1 := hg (z + (x - y)) (by rw [hXY']; exact mem_image_of_mem _ hz)
        rw [hXY'] at h1
        obtain ⟨w, hw, hwe⟩ := mem_image.1 h1
        have : g + z = w := by
          calc g + z = g + (z + (x - y)) - (x - y) := by abel
            _ = w + (x - y) - (x - y) := by rw [← hwe]
            _ = w := by abel
        rw [this]; exact hw
      have hxY' : x ∈ Y' := mem_image.2 ⟨y, hy, by abel⟩
      have hx'Y' : x' ∉ Y' := by
        intro h
        obtain ⟨w, hw, hwe⟩ := mem_image.1 h
        apply hy'
        have : y + (x' - x) = w := by rw [← hwe]; abel
        rw [this]; exact hw
      have hmain := devos_main X Y'
        (fun X'' Y'' h1 h2 h3 => IH X'' Y'' h1 h2 (by rw [hcXY'] at h3; exact h3))
        hstab' ⟨x, mem_inter.2 ⟨hx, hxY'⟩⟩
        (fun h => hx'Y' (mem_inter.1 (h.symm ▸ hx')).2)
      rw [hcY', hcXY'] at hmain
      exact hmain


/-!
# The exact order ratio of Lê and Qiu

`LeQiuOrderRatio` defines the strong order, the weak order and the maximum ratio `g G` for a finite
abelian group. This file proves the full theorem of the written proof, with no hypothesis. Let
`D n` be the least weak order among the pairs `{a, a+1}` in `ℤ/nℤ`.

* `ratio_le`, `ratio_eq_iff`: if `G` is a finite abelian group of order `n ≥ 10` and `A` has strong
  order `t` and weak order `h`, then `t / h ≤ (n - 1) / D n`. Equality holds exactly when `A` has
  two elements whose difference generates `G` and `h = D n`.
* `g_eq`: `g (ZMod n) = (n - 1) / D n` for `n ≥ 10`.
* `g_lt_of_not_isAddCyclic`: `g G < g (ZMod n)` for every noncyclic `G` of order `n ≥ 10`.
* `g_two`, `g_small`: `g (ZMod 2) = 1`, and `g (ZMod n) = max 2 ((n - 1) / D n)` for `3 ≤ n ≤ 9`.
* `g_asymptotic`, `g_isBigO`: `|g (ZMod n) - √(n/3)| ≤ 7 n^{1/4}` for `n ≥ 100000`.

The main step is `large_set_bound`: a set with at least three elements satisfies `2t ≤ n` and
`2t ≤ (h+1)²`. It uses Kneser's theorem, proved in `PlagneExactOrder`, and the Wong–Coppersmith
bound from `LeQiuOrderRatio`. The comparison with pairs differs from the written proof. For
`n ≥ 10000` an explicit choice of parameters in `cover_consec` replaces Rødseth's theorem. For
`10 ≤ n < 10000` the kernel evaluates a search over the same parameters, with explicit pairs for
`n = 15, 35, 49, 143`. The orders 17 and 25 need a check of all three-element subsets of `ℤ/nℤ`,
and the noncyclic group of order 25 is treated by hand. No enumeration is used for `n ≤ 9`.
-/

end PlagneExactOrder

open Finset LeQiuOrderRatio
open scoped Pointwise

namespace LeQiuExactRatio

/-! ## Sets of size at least three -/

/-- Superadditivity below `T` and a cover by `h` layers bound `T`. -/
theorem chain_bound (f : ℕ → ℤ) (m : ℤ) (T h : ℕ)
    (hsup : ∀ i j, i + j ≤ T → f i + f j ≤ f (i + j)) (hnn : ∀ k, 0 ≤ f k)
    (htop : f T + 2 ≤ m) (hcov : m ≤ ∑ i ∈ range (h + 1), (f i + 1)) (h1 : 2 ≤ f 1) :
    2 * (T + 1) ≤ (h + 1) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ : ∃ r, r = (h + 1) / 2 := ⟨_, rfl⟩
  have hs : (∑ i ∈ range (h + 1), i) * 2 = (h + 1) * h := by
    simpa using Finset.sum_range_id_mul_two (h + 1)
  have e1 : (h + 1) ^ 2 = (h + 1) * h + (h + 1) := by ring
  have hT : (∑ i ∈ range (h + 1), i) + r ≤ T := by omega
  have chain : ∀ k, (∑ i ∈ range k, i) ≤ T →
      ∑ i ∈ range k, f i ≤ f (∑ i ∈ range k, i) := by
    intro k
    induction k with
    | zero => intro _; simpa using hnn 0
    | succ k ih =>
      intro hk
      rw [sum_range_succ] at hk ⊢
      rw [sum_range_succ (fun i => i)]
      have := ih (by omega)
      have := hsup _ k hk
      linarith
  have more : ∀ j s, s + j ≤ T → f s + 2 * j ≤ f (s + j) := by
    intro j s
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have a1 := ih (by omega)
      have a2 := hsup (s + j) 1 (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  have b1 := chain (h + 1) (by omega)
  have b2 := more r _ hT
  have b3 := hsup ((∑ i ∈ range (h + 1), i) + r) (T - ((∑ i ∈ range (h + 1), i) + r)) (by omega)
  rw [show (∑ i ∈ range (h + 1), i) + r + (T - ((∑ i ∈ range (h + 1), i) + r)) = T by omega] at b3
  have b4 := hnn (T - ((∑ i ∈ range (h + 1), i) + r))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hcov
  push_cast at hcov
  omega

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem kfold_one (A : Finset G) : kfold A 1 = A := by
  rw [kfold_succ, kfold_zero]; ext x; simp [mem_add]

theorem kfold_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (f : G →+ Q) (A : Finset G)
    (k : ℕ) : kfold (A.image f) k = (kfold A k).image f := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ, ih, kfold_succ, Finset.image_add]

/-- A set of finite strong order is nonempty. -/
theorem nonempty_of_strong {A : Finset G} {t : ℕ} (ht : IsStrongOrder A t) : A.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := ht.1; omega⟩
  have := ht.2.1 0
  rw [kfold_succ, add_empty] at this
  simp at this

theorem kfold_singleton (a : G) (k : ℕ) : kfold ({a} : Finset G) k = {k • a} := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ, ih, singleton_add_singleton, succ_nsmul]

variable [Fintype G]

/-- The aperiodic case. If `TB` is a proper subset with trivial stabilizer, `(T+1)B` is the whole
group and at most `h` terms cover it, then `T(|B|-1) ≤ |G| - 2`, and
`2(T+1) ≤ (h+1)²` once `|B| ≥ 3`. -/
theorem aperiodic_bound {B : Finset G} {T h : ℕ} (hB : B.Nonempty)
    (hprop : ∃ x, x ∉ kfold B T) (hfull : ∀ x, x ∈ kfold B (T + 1)) (hw : ∀ x, x ∈ upTo B h)
    (haper : ∀ g : G, (∀ x ∈ kfold B T, g + x ∈ kfold B T) → g = 0) :
    2 ≤ B.card ∧ T * (B.card - 1) + 2 ≤ Fintype.card G ∧
      (3 ≤ B.card → 2 * (T + 1) ≤ (h + 1) ^ 2) := by
  have hne := fun k => kfold_nonempty hB k
  have hpos : ∀ k, 1 ≤ (kfold B k).card := fun k => card_pos.2 (hne k)
  have hstab : ∀ k ≤ T, PlagneExactOrder.stabG (kfold B k) = {0} := by
    intro k hk
    ext g
    rw [PlagneExactOrder.mem_stabG (hne k), mem_singleton]
    constructor
    · intro hg
      apply haper
      intro x hx
      rw [show T = k + (T - k) by omega, kfold_add] at hx ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      rw [← add_assoc]
      exact add_mem_add (hg y hy) hz
    · rintro rfl x hx; simpa using hx
  have hsup : ∀ i j, i + j ≤ T →
      (kfold B i).card + (kfold B j).card ≤ (kfold B (i + j)).card + 1 := by
    intro i j hij
    have := PlagneExactOrder.kneser_general _ G _ _ (hne i) (hne j) rfl
    unfold PlagneExactOrder.KneserIneq at this
    rw [← kfold_add, hstab _ hij] at this
    simpa using this
  have htop : (kfold B T).card + 1 ≤ Fintype.card G := by
    obtain ⟨x, hx⟩ := hprop
    exact card_lt_univ_of_notMem hx
  have hc2 : 2 ≤ B.card := by
    by_contra hlt
    obtain ⟨a, rfl⟩ := card_eq_one.1 (show B.card = 1 by have := card_pos.2 hB; omega)
    obtain ⟨x, hx⟩ := hprop
    apply hx
    rw [kfold_singleton, mem_singleton]
    have h1 := hfull (x + a)
    rw [kfold_singleton, mem_singleton, succ_nsmul] at h1
    exact add_right_cancel h1
  refine ⟨hc2, ?_, fun hc3 => ?_⟩
  · have lin : ∀ k ≤ T, k * (B.card - 1) + 1 ≤ (kfold B k).card := by
      intro k
      induction k with
      | zero => intro _; simpa using hpos 0
      | succ k ih =>
        intro hk
        have a1 := ih (by omega)
        have a2 := hsup k 1 hk
        rw [kfold_one] at a2
        rw [add_mul, one_mul]
        omega
    have := lin T le_rfl
    omega
  · refine chain_bound (fun k => ((kfold B k).card : ℤ) - 1) (Fintype.card G) T h ?_ ?_ ?_ ?_ ?_
    · intro i j hij; have := hsup i j hij; omega
    · intro k; have := hpos k; omega
    · omega
    · simp only [sub_add_cancel]
      have : Fintype.card G ≤ ∑ i ∈ range (h + 1), (kfold B i).card := by
        rw [← card_univ]
        calc (univ : Finset G).card ≤ (upTo B h).card := card_le_card fun x _ => hw x
          _ ≤ _ := card_biUnion_le
      exact_mod_cast this
    · rw [kfold_one]; omega

/-- Passage to the quotient by the stabilizer of `(t-1)A`. In the proof `m` is the order of the
quotient and `c` is the number of cosets which `A` meets. -/
theorem quotient_data {A : Finset G} {t h : ℕ} (ht : IsStrongOrder A t) (hw : IsWeakOrder A h)
    (ht2 : 2 ≤ t) : ∃ m c : ℕ, m ∣ Fintype.card G ∧ 2 ≤ c ∧ (t - 1) * (c - 1) + 2 ≤ m ∧
      (3 ≤ c → 2 * t ≤ (h + 1) ^ 2) ∧ (c = 2 → 3 * m ≤ (h + 2) ^ 2) ∧
      (m = Fintype.card G → c = A.card) := by
  classical
  have hA := nonempty_of_strong ht
  obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
  have hE := kfold_nonempty hA T
  have hS := PlagneExactOrder.stabG_isSubgrp hE
  set K := hS.toAddSubgroup with hK
  have memK : ∀ g, g ∈ K ↔ ∀ x ∈ kfold A T, g + x ∈ kfold A T := fun g =>
    PlagneExactOrder.mem_stabG hE
  set π := QuotientAddGroup.mk' K with hπ
  have hsurj : Function.Surjective π := QuotientAddGroup.mk'_surjective K
  have hback : ∀ x, π x ∈ kfold (A.image π) T → x ∈ kfold A T := by
    intro x hx
    rw [kfold_image, mem_image] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : x - y ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
      exact sub_eq_zero.2 hxy.symm
    simpa using (memK _).1 this y hy
  have hcard : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
    simpa [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_addSubgroup
  have hup : ∀ x, x ∈ upTo (A.image π) h := by
    intro q
    obtain ⟨x, rfl⟩ := hsurj q
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hw.1 x)
    exact mem_upTo.2 ⟨k, hk, by rw [kfold_image]; exact mem_image_of_mem _ hx⟩
  obtain ⟨c2, hlin, hc3⟩ := aperiodic_bound (B := A.image π) (T := T) (h := h) (hA.image _)
    (by
      obtain ⟨x, hx⟩ := ht.2.2 T (by omega) (by omega)
      exact ⟨π x, fun hx' => hx (hback x hx')⟩)
    (fun q => by
      obtain ⟨x, rfl⟩ := hsurj q
      rw [kfold_image]; exact mem_image_of_mem _ (ht.2.1 x))
    hup
    (fun q hq => by
      obtain ⟨g, rfl⟩ := hsurj q
      refine (QuotientAddGroup.eq_zero_iff g).2 ((memK g).2 fun x hx => hback _ ?_)
      rw [map_add]
      exact hq _ (by rw [kfold_image]; exact mem_image_of_mem _ hx))
  refine ⟨Fintype.card (G ⧸ K), (A.image π).card, ⟨_, hcard⟩, c2, by simpa using hlin, hc3, ?_, ?_⟩
  · intro hc
    obtain ⟨a, b, -, hab⟩ := card_eq_two.1 hc
    refine wong_coppersmith (a := a) (b := b) h fun x => ?_
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hup x)
    rw [hab] at hx
    obtain ⟨i, j, hij, rfl⟩ := (mem_kfold_pair a b k x).1 hx
    exact ⟨i, j, by omega, rfl⟩
  · intro hm
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    have h1 : Nat.card K = 1 := by
      rw [hm] at hcard
      exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
    have hbot : K = ⊥ := AddSubgroup.card_eq_one.1 h1
    apply card_image_of_injective
    intro x y hxy
    have : x - y ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
      exact sub_eq_zero.2 hxy
    rw [hbot, AddSubgroup.mem_bot] at this
    exact sub_eq_zero.1 this

theorem weakOrder_pos' {A : Finset G} {h : ℕ} (hw : IsWeakOrder A h)
    (hn : 2 ≤ Fintype.card G) : 1 ≤ h := by
  by_contra h0
  obtain rfl : h = 0 := by omega
  have : (univ : Finset G).card ≤ ({0} : Finset G).card := by
    apply card_le_card
    intro x _
    obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hw.1 x)
    obtain rfl : k = 0 := by omega
    simpa [kfold_zero] using hx
  rw [card_univ, card_singleton] at this
  omega

/-- **Larger sets.** In a finite abelian group of order `n`, a set with at least three elements,
strong order `t` and weak order `h` satisfies `t ≤ min(⌊n/2⌋, ⌊(h+1)²/2⌋)`. -/
theorem large_set_bound {A : Finset G} (hA : 3 ≤ A.card) {t h : ℕ} (ht : IsStrongOrder A t)
    (hw : IsWeakOrder A h) :
    2 * t ≤ Fintype.card G ∧ 2 * t ≤ (h + 1) ^ 2 := by
  have hn : 3 ≤ Fintype.card G := hA.trans (card_le_univ A)
  have h1 := weakOrder_pos' hw (by omega)
  have ht1 := ht.1
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · have : 2 ^ 2 ≤ (h + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · obtain ⟨m, c, ⟨k, hk⟩, hc2, hlin, hc3, hcw, hmc⟩ := quotient_data ht hw ht2
    rcases Nat.eq_or_lt_of_le hc2 with hc | hc
    · subst hc
      have hw2 := hcw rfl
      have hk2 : 2 ≤ k := by
        by_contra hlt
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · omega
        · have := hmc (by omega); omega
      have : m * 2 ≤ m * k := Nat.mul_le_mul_left m hk2
      refine ⟨by omega, ?_⟩
      have h3 : 3 * (t + 1) ≤ (h + 2) ^ 2 := by omega
      zify at h3 ⊢
      nlinarith [sq_nonneg ((h : ℤ) - 1)]
    · refine ⟨?_, hc3 hc⟩
      have : (t - 1) * 2 ≤ (t - 1) * (c - 1) := Nat.mul_le_mul_left _ (by omega)
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · omega
        · exact h0
      have : m * 1 ≤ m * k := Nat.mul_le_mul_left m hk1
      omega

end Group

/-! ## Two points -/

section Pairs

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem mem_upTo_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q) (A : Finset G)
    (h : ℕ) (x : G) : e x ∈ upTo (A.image e) h ↔ x ∈ upTo A h := by
  simp only [mem_upTo]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  have := kfold_image e.toAddMonoidHom A k
  simp only [AddEquiv.coe_toAddMonoidHom] at this
  rw [this, e.injective.mem_finset_image]

theorem mem_kfold_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q) (A : Finset G)
    (k : ℕ) (x : G) : e x ∈ kfold (A.image e) k ↔ x ∈ kfold A k := by
  have := kfold_image e.toAddMonoidHom A k
  simp only [AddEquiv.coe_toAddMonoidHom] at this
  rw [this, e.injective.mem_finset_image]

theorem isStrongOrder_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q)
    (A : Finset G) (t : ℕ) : IsStrongOrder (A.image e) t ↔ IsStrongOrder A t := by
  simp only [IsStrongOrder, e.surjective.forall, e.surjective.exists, mem_kfold_image]

theorem isWeakOrder_image {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (e : G ≃+ Q)
    (A : Finset G) (h : ℕ) : IsWeakOrder (A.image e) h ↔ IsWeakOrder A h := by
  simp only [IsWeakOrder, e.surjective.forall, e.surjective.exists, mem_upTo_image]

/-- If a pair has finite strong order, its difference generates the group. -/
theorem pair_generates {a b : G} {t : ℕ} (ht : IsStrongOrder ({a, b} : Finset G) t) :
    AddSubgroup.zmultiples (b - a) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  obtain ⟨i, j, hij, hx⟩ := (mem_kfold_pair a b t _).1 (ht.2.1 (x + t • a))
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨j, ?_⟩
  rw [← hij] at hx
  have : x = j • (b - a) := by
    apply add_right_cancel (b := (i + j) • a)
    rw [hx, add_nsmul, nsmul_sub]; abel
  rw [this, natCast_zsmul]

/-- A pair whose difference generates is the image of a consecutive pair in `ZMod n` under an
isomorphism, so it has the same orders. -/
theorem pair_transport [Finite G] {n : ℕ} (hn : Nat.card G = n) {a b : G}
    (hgen : AddSubgroup.zmultiples (b - a) = ⊤) :
    ∃ a' : ZMod n, (∀ t, IsStrongOrder ({a, b} : Finset G) t ↔ IsStrongOrder {a', a' + 1} t) ∧
      ∀ h, IsWeakOrder ({a, b} : Finset G) h ↔ IsWeakOrder {a', a' + 1} h := by
  have hg : ∀ x, x ∈ AddSubgroup.zmultiples (b - a) := fun x => by rw [hgen]; trivial
  set e := zmodAddEquivOfGenerator hg hn
  have he : e 1 = b - a := zmodAddEquivOfGenerator_apply_one hg hn
  have himg : ({a, b} : Finset G) = ({e.symm a, e.symm a + 1} : Finset (ZMod n)).image e := by
    rw [image_insert, image_singleton, map_add, e.apply_symm_apply, he, add_sub_cancel]
  refine ⟨e.symm a, fun t => ?_, fun h => ?_⟩
  · rw [himg, isStrongOrder_image]
  · rw [himg, isWeakOrder_image]

end Pairs

/-- `D n` is the least weak order of a pair `{a, a+1}` in `ℤ/nℤ`. -/
noncomputable def D (n : ℕ) : ℕ :=
  sInf {h | ∃ a : ZMod n, IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h}

/-- The minimum in the definition of `D n` is attained. -/
theorem D_attained {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ZMod n, IsWeakOrder ({a, a + 1} : Finset (ZMod n)) (D n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h, hh⟩ := exists_weakOrder_of_strong (consec_strong (0 : ZMod n) hn)
  exact Nat.sInf_mem (s := {h | ∃ a : ZMod n, IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h})
    ⟨h, 0, hh⟩

theorem D_le {n h : ℕ} {a : ZMod n} (hh : IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h) :
    D n ≤ h := Nat.sInf_le ⟨a, hh⟩

theorem D_le_of_cover {n d : ℕ} (a : ZMod n)
    (hc : ∀ x, x ∈ upTo ({a, a + 1} : Finset (ZMod n)) d) : D n ≤ d := by
  obtain ⟨h, hh⟩ := exists_weakOrder ⟨d, hc⟩
  exact (D_le hh).trans (weakOrder_le hh hc)

theorem D_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ D n := by
  obtain ⟨a, ha⟩ := D_attained hn
  exact weakOrder_pos ha hn

/-- **Two points.** A pair of finite strong order in an abelian group of order `n` has strong order
`n - 1` and weak order at least `D n`. -/
theorem pair_orders {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {n : ℕ}
    (hn : Nat.card G = n) (hn2 : 2 ≤ n) {a b : G}
    (hgen : AddSubgroup.zmultiples (b - a) = ⊤) :
    IsStrongOrder ({a, b} : Finset G) (n - 1) ∧
      ∀ h, IsWeakOrder ({a, b} : Finset G) h → D n ≤ h := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a', h1, h2⟩ := pair_transport hn hgen
  exact ⟨(h1 _).2 (consec_strong a' hn2), fun h hh => D_le ((h2 h).1 hh)⟩

/-! ## The best pair for large orders -/

/-- `cover_consec` as an upper bound for `D n`. -/
theorem D_le_of_params {n : ℕ} (hn : 1 ≤ n) (p x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxp : x < p + y) (hyp : y < p + 1 + x) (h : (n : ℤ) = p * (p + 1) + p * x + (p + 1) * y) :
    (D n : ℤ) ≤ 2 * p - 1 + max x y := by
  have : NeZero n := ⟨by omega⟩
  have h0 : 0 ≤ 2 * p - 1 + max x y := by
    have := le_max_left x y
    have := le_max_right x y
    omega
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hd]
  norm_cast
  refine D_le_of_cover (((-(p + 1 + x + y) : ℤ) : ZMod n)) fun r => ?_
  obtain ⟨u, v, huv, hr⟩ := cover_consec n p x y hx hy hxp hyp h r
  rw [hd] at huv
  exact mem_upTo.2 ⟨u + v, by exact_mod_cast huv, (mem_kfold_consec _ _ _).2 ⟨v, by omega, hr⟩⟩

/-- The same bound in terms of `s = x + y` and `e = y - x`. -/
theorem D_le_of_sum_diff {n : ℕ} (hn : 1 ≤ n) (p s e B : ℤ) (h1 : -p < e) (h2 : e ≤ p)
    (h3 : |e| ≤ s) (h : 2 * (n : ℤ) = 2 * (p * (p + 1)) + (2 * p + 1) * s + e)
    (hB : 4 * p - 2 + s + |e| ≤ 2 * B) : (D n : ℤ) ≤ B := by
  obtain ⟨y, hy⟩ : ∃ y, s + e = 2 * y := by
    refine ⟨n - p * (p + 1) - p * s, ?_⟩
    linear_combination -h
  obtain ⟨a1, a2⟩ := abs_le.1 h3
  have a3 := le_abs_self e
  have a4 := neg_abs_le e
  have := D_le_of_params hn p (s - y) y (by omega) (by omega) (by omega) (by omega) (by
    have hs : s = 2 * y - e := by omega
    have : 2 * (n : ℤ) = 2 * (p * (p + 1) + p * (s - y) + (p + 1) * y) := by
      rw [h]; linear_combination hy
    omega)
  have : max (s - y) y ≤ B - (2 * p - 1) := max_le (by omega) (by omega)
  omega

/-- For `n ≥ 10000` with `n < (r + 1)²` some pair has weak order at most `2r - 3`. -/
theorem D_le_large {n r : ℕ} (hn : 10000 ≤ n) (hr : n < (r + 1) ^ 2) :
    D n + 3 ≤ 2 * r := by
  obtain ⟨p, hp⟩ : ∃ p, p = Nat.sqrt (2 * n / 7) := ⟨_, rfl⟩
  have p1 : p * p ≤ 2 * n / 7 := hp ▸ Nat.sqrt_le _
  have p2 : 2 * n / 7 < (p + 1) * (p + 1) := hp ▸ Nat.lt_succ_sqrt _
  have hp53 : 53 ≤ p := by
    by_contra hlt
    have : (p + 1) * (p + 1) ≤ 53 * 53 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have p1' : 7 * (p * p) ≤ 2 * n := by omega
  have p2' : 2 * n < 7 * ((p + 1) * (p + 1)) := by omega
  zify at hr p1' p2' hp53 ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = p := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = r := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = n := ⟨_, rfl⟩
  rw [← hP] at p1' p2' hp53
  rw [← hR] at hr ⊢
  rw [← hN] at hr p1' p2'
  have hR0 : 0 ≤ R := by omega
  have hRP : 187 * P ≤ 100 * (R + 1) := by
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = (2 * (N - P * (P + 1)) + P) / (2 * P + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (N - P * (P + 1)) - (2 * P + 1) * s := ⟨_, rfl⟩
  have hdm := Int.mul_ediv_add_emod (2 * (N - P * (P + 1)) + P) (2 * P + 1)
  have hm0 := Int.emod_nonneg (2 * (N - P * (P + 1)) + P) (by omega : 2 * P + 1 ≠ 0)
  have hm1 := Int.emod_lt_of_pos (2 * (N - P * (P + 1)) + P) (by omega : 0 < 2 * P + 1)
  rw [← hs] at hdm
  have e1 : -P ≤ e := by linarith
  have e2 : e ≤ P := by linarith
  have s1 : 5 * P - 6 ≤ 2 * s := by
    by_contra hcon
    push Not at hcon
    have : (2 * P + 1) * (2 * s) ≤ (2 * P + 1) * (5 * P - 7) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  have s2 : 2 * s ≤ 5 * P + 11 := by
    by_contra hcon
    push Not at hcon
    have : (2 * P + 1) * (5 * P + 12) ≤ (2 * P + 1) * (2 * s) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  have key : ∀ p' s' e' : ℤ, -p' < e' → e' ≤ p' → |e'| ≤ s' →
      2 * N = 2 * (p' * (p' + 1)) + (2 * p' + 1) * s' + e' → 4 * p' + s' + |e'| + 4 ≤ 4 * R →
      (D n : ℤ) + 3 ≤ 2 * R := by
    intro p' s' e' h1 h2 h3 h4 h5
    have := D_le_of_sum_diff (n := n) (by omega) p' s' e' (2 * R - 3) h1 h2 h3
      (by rw [← hN]; exact h4)
      (by omega)
    omega
  rcases lt_or_ge (3 * P) (5 * e) with c1 | c1
  · have hab : |e - 2 * s + 4 * P + 8| ≤ s - 4 := abs_le.2 ⟨by omega, by omega⟩
    refine key (P + 1) (s - 4) (e - 2 * s + 4 * P + 8) (by omega) (by omega) hab
      (by rw [he]; ring) ?_
    rcases abs_cases (e - 2 * s + 4 * P + 8) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  rcases lt_or_ge (5 * e) (-3 * P) with c2 | c2
  · have hab : |e - 2 * s + 6 * P + 11| ≤ s - 5 := abs_le.2 ⟨by omega, by omega⟩
    refine key (P + 1) (s - 5) (e - 2 * s + 6 * P + 11) (by omega) (by omega) hab
      (by rw [he]; ring) ?_
    rcases abs_cases (e - 2 * s + 6 * P + 11) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  · refine key P s e (by omega) (by omega) (abs_le.2 ⟨by omega, by omega⟩) (by rw [he]; ring) ?_
    rcases abs_cases e with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

/-! ## Comparison of a pair with all larger sets -/

/-- The strict test: a pair of weak order `d` and strong order `n - 1` has a larger ratio than any
orders allowed by `large_set_bound`. -/
def Beats (n d : ℕ) : Prop :=
  ∀ h T : ℕ, 1 ≤ h → 2 * T ≤ n → 2 * T ≤ (h + 1) ^ 2 → T * d < (n - 1) * h

theorem Beats.mono {n d d' : ℕ} (hd : Beats n d) (h : d' ≤ d) : Beats n d' :=
  fun k T h1 h2 h3 => (Nat.mul_le_mul_left T h).trans_lt (hd k T h1 h2 h3)

theorem beats_of_sqrt {n r d : ℕ} (hr3 : 3 ≤ r) (hr : r ^ 2 ≤ n) (hd : d + 3 ≤ 2 * r) :
    Beats n d := by
  suffices hB : Beats n (2 * r - 3) from hB.mono (by omega)
  intro h T h1 h2 h3
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := by
    refine ⟨n - 1, ?_⟩
    have := Nat.pow_le_pow_left hr3 2
    omega
  rw [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge h r with hlt | hge
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, r = k + l + 2 := ⟨r - k - 2, by omega⟩
    rw [show 2 * (k + l + 2) - 3 = 2 * (k + l) + 1 by omega]
    have e : (k + 1 + 1) ^ 2 * (2 * (k + l) + 1) + (k ^ 2 + 2 * k + 2 + 2 * l * k * (k + 2) +
        2 * l ^ 2 * (k + 1)) + 2 * (k + 1) = 2 * ((k + l + 2) ^ 2 * (k + 1)) := by ring
    have a1 := Nat.mul_le_mul_right (2 * (k + l) + 1) h3
    have a2 := Nat.mul_le_mul_right (k + 1) hr
    rw [mul_assoc] at a1
    rw [add_mul N, one_mul] at a2
    generalize (k + 1 + 1) ^ 2 * (2 * (k + l) + 1) = X at *
    generalize 2 * l * k * (k + 2) + 2 * l ^ 2 * (k + 1) = Y at *
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, r = u + 3 := ⟨r - 3, by omega⟩
    rw [show 2 * (u + 3) - 3 = 2 * u + 3 by omega]
    have a1 := Nat.mul_le_mul_right (2 * u + 3) h2
    have a2 := Nat.mul_le_mul_left N hge
    have a3 : 2 * u + 9 ≤ (u + 3) ^ 2 := by nlinarith
    rw [mul_assoc] at a1
    have e1 : (N + 1) * (2 * u + 3) = 2 * (N * u) + 3 * N + 2 * u + 3 := by ring
    have e2 : N * (u + 3) = N * u + 3 * N := by ring
    omega

/-! ## The finite range -/

/-- The bound `2p - 1 + max x y` of `D_le_of_params` for the choice of `x + y` nearest to
`2(n - p(p+1))/(2p+1)`, or `n` if the side conditions fail. -/
def pairBound (n p : ℕ) : ℕ :=
  let m := n - p * (p + 1)
  let s := (2 * m + p) / (2 * p + 1)
  let y := m - p * s
  let x := s - y
  bif Nat.ble 1 p && Nat.beq n (p * (p + 1) + p * x + (p + 1) * y) && Nat.blt x (p + y) &&
      Nat.blt y (p + 1 + x) then
    2 * p - 1 + (bif Nat.ble x y then y else x) else n

theorem D_le_pairBound {n : ℕ} (hn : 2 ≤ n) (p : ℕ) : D n ≤ pairBound n p := by
  unfold pairBound
  dsimp only
  generalize n - p * (p + 1) - p * ((2 * (n - p * (p + 1)) + p) / (2 * p + 1)) = y
  generalize (2 * (n - p * (p + 1)) + p) / (2 * p + 1) - y = x
  cases hc : (Nat.ble 1 p && Nat.beq n (p * (p + 1) + p * x + (p + 1) * y) && Nat.blt x (p + y) &&
      Nat.blt y (p + 1 + x))
  rotate_left
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have hmax : (bif Nat.ble x y then y else x) = max x y := by
      rcases Nat.lt_or_ge y x with hxy | hxy
      · have : Nat.ble x y = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        rw [this, max_eq_left hxy.le, Bool.cond_false]
      · rw [Nat.ble_eq_true_of_le hxy, max_eq_right hxy, Bool.cond_true]
    rw [Bool.cond_true, hmax]
    have := D_le_of_params (n := n) (by omega) p x y (by omega) (by omega) (by omega) (by omega)
      (by exact_mod_cast h2)
    zify [show 1 ≤ 2 * p by omega]
    exact this
  · have : NeZero n := ⟨by omega⟩
    refine D_le_of_cover (0 : ZMod n) fun x => ?_
    exact kfold_subset_upTo (Nat.sub_le n 1) ((consec_strong (0 : ZMod n) hn).2.1 x)

/-- An executable test which implies `Beats n d`. It is used with `r = ⌊√n⌋`. -/
def beatsTest (n r d : ℕ) : Bool :=
  Nat.blt (n / 2 * d) ((n - 1) * r) &&
    (List.range r).all fun h => h == 0 || Nat.blt ((h + 1) ^ 2 / 2 * d) ((n - 1) * h)

theorem beats_of_test {n r d : ℕ} (h : beatsTest n r d = true) : Beats n d := by
  simp only [beatsTest, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro k T hk a1 a2
  rcases Nat.lt_or_ge k r with hlt | hge
  · rcases h2 k hlt with h0 | h0
    · omega
    · exact (Nat.mul_le_mul_right d (by omega)).trans_lt h0
  · exact (Nat.mul_le_mul_right d (by omega : T ≤ n / 2)).trans_lt
      (h1.trans_le (Nat.mul_le_mul_left _ hge))

/-- The orders `n ≥ 10` which the search over `pairBound` leaves open. -/
def exceptional : List ℕ := [15, 17, 25, 35, 49, 143]

/-- For `n ≥ 10` outside `exceptional`, some `p` gives a bound at most `2r - 3`, or one that
passes the strict test. -/
def orderTest (r n : ℕ) : Bool :=
  Nat.blt n 10 || exceptional.contains n || (List.range r).any fun i =>
    let d := pairBound n (r / 2 + i)
    Nat.ble (d + 3) (2 * r) || beatsTest n r d

/-- `orderTest` for all `n` with `r² ≤ n ≤ r² + 2r`. -/
def rowTest (r : ℕ) : Bool := (List.range (2 * r + 1)).all fun j => orderTest r (r ^ 2 + j)

theorem rows_ok₁ : ((List.range' 3 47).all rowTest) = true := by decide +kernel

theorem rows_ok₂ : ((List.range' 50 20).all rowTest) = true := by decide +kernel

theorem rows_ok₃ : ((List.range' 70 15).all rowTest) = true := by decide +kernel

theorem rows_ok₄ : ((List.range' 85 15).all rowTest) = true := by decide +kernel

theorem rowTest_ok {r : ℕ} (h3 : 3 ≤ r) (h : r < 100) : rowTest r = true := by
  rcases Nat.lt_or_ge r 50 with h1 | h1
  · exact List.all_eq_true.1 rows_ok₁ r (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge r 70 with h2 | h2
  · exact List.all_eq_true.1 rows_ok₂ r (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge r 85 with h4 | h4
  · exact List.all_eq_true.1 rows_ok₃ r (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 rows_ok₄ r (List.mem_range'_1.2 (by omega))

/-- Executable test that at most `d` terms from `{a, a+1}` cover `ZMod n`. -/
def coverTest (n a d : ℕ) : Bool :=
  (List.range n).all fun x => (List.range (d + 1)).any fun k => Nat.ble ((x + k * (n - a)) % n) k

theorem D_le_of_coverTest {n a d : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) (h : coverTest n a d = true) :
    D n ≤ d := by
  have : NeZero n := ⟨by omega⟩
  simp only [coverTest, List.all_eq_true, List.any_eq_true, List.mem_range, Nat.ble_eq] at h
  refine D_le_of_cover (a : ZMod n) fun x => ?_
  obtain ⟨k, hk, hj⟩ := h x.val (ZMod.val_lt x)
  refine mem_upTo.2 ⟨k, by omega, (mem_kfold_consec _ _ _).2 ⟨_, hj, ?_⟩⟩
  rw [ZMod.natCast_mod]
  push_cast [Nat.cast_sub ha]
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self, nsmul_eq_mul]
  ring

/-- For every `n ≥ 10` other than 17 and 25 the best pair passes the strict test. -/
theorem beats_D {n : ℕ} (hn : 10 ≤ n) (h17 : n ≠ 17) (h25 : n ≠ 25) : Beats n (D n) := by
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt n := ⟨_, rfl⟩
  have r1 : r * r ≤ n := hr ▸ Nat.sqrt_le n
  have r2 : n < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt n
  have r3 : 3 ≤ r := by
    by_contra hlt
    have hr3 : r + 1 ≤ 3 := by omega
    have := Nat.mul_le_mul hr3 hr3
    omega
  rcases Nat.lt_or_ge n 10000 with hlt | hge
  · have r4 : r < 100 := by
      by_contra hcon
      have := Nat.mul_le_mul (not_lt.1 hcon) (not_lt.1 hcon); omega
    have e1 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
    have hrow := rowTest_ok r3 r4
    have htest := List.all_eq_true.1 hrow (n - r * r) (List.mem_range.2 (by omega))
    rw [sq, show r * r + (n - r * r) = n by omega] at htest
    simp only [orderTest, Bool.or_eq_true, List.any_eq_true, Nat.ble_eq, Nat.blt_eq] at htest
    rcases htest with (h10 | hex) | ⟨i, -, h | h⟩
    · omega
    · simp only [exceptional, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hex
      rcases hex with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (beats_of_test (r := 3) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 3) (d := 5) (by omega) (by omega) (by decide +kernel))
      · omega
      · omega
      · exact (beats_of_test (r := 5) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 5) (d := 9) (by omega) (by omega) (by decide +kernel))
      · exact (beats_of_test (r := 7) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 18) (d := 11) (by omega) (by omega) (by decide +kernel))
      · exact (beats_of_test (r := 11) (by decide +kernel)).mono
          (D_le_of_coverTest (a := 30) (d := 19) (by omega) (by omega) (by decide +kernel))
    · exact beats_of_sqrt r3 (by rw [sq]; exact r1)
        ((Nat.add_le_add_right (D_le_pairBound (by omega) _) 3).trans h)
    · exact (beats_of_test h).mono (D_le_pairBound (by omega) _)
  · exact beats_of_sqrt r3 (by rw [sq]; exact r1) (D_le_large hge (by rw [sq]; exact r2))

/-! ## Three-element sets in `ZMod 17` and `ZMod 25`

Subsets of `ZMod n` are stored as `n`-bit natural numbers, as in the written verifier. -/

/-- Cyclic shift of an `n`-bit set by `a < n`. -/
def rot (n a S : ℕ) : ℕ := (S <<< a ||| (S <<< a) >>> n) % 2 ^ n

/-- The bits of `kfold {a, b, c} k`. -/
def layer (n a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => rot n a (layer n a b c k) ||| (rot n b (layer n a b c k) ||| rot n c (layer n a b c k))

/-- The bits of `upTo {a, b, c} k`. -/
def layers (n a b c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => layers n a b c k ||| layer n a b c (k + 1)

/-- `S` is the bit pattern of `X`. -/
def Codes (n S : ℕ) (X : Finset (ZMod n)) : Prop :=
  S < 2 ^ n ∧ ∀ i < n, S.testBit i = true ↔ (i : ZMod n) ∈ X

theorem Codes.union {n S S' : ℕ} {X X' : Finset (ZMod n)} (h : Codes n S X) (h' : Codes n S' X') :
    Codes n (S ||| S') (X ∪ X') := by
  refine ⟨Nat.or_lt_two_pow h.1 h'.1, fun i hi => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true, h.2 i hi, h'.2 i hi, mem_union]

theorem Codes.rot {n S a : ℕ} {X : Finset (ZMod n)} (h : Codes n S X) (ha : a < n) :
    Codes n (rot n a S) (X + {(a : ZMod n)}) := by
  refine ⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩
  have hmem : (i : ZMod n) ∈ X + {(a : ZMod n)} ↔ (i : ZMod n) - a ∈ X := by
    rw [mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, hyz⟩
      rw [mem_singleton] at hz
      rw [← hyz, hz, add_sub_cancel_right]; exact hy
    · intro hx; exact ⟨_, hx, a, mem_singleton_self _, sub_add_cancel _ _⟩
  rw [hmem, LeQiuExactRatio.rot, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  simp only [hi, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_or_ge i a with hia | hia
  · have e : ((n + i - a : ℕ) : ZMod n) = (i : ZMod n) - a := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    rw [← e, ← h.2 _ (by omega)]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · omega
      · exact h2
    · intro h2; exact Or.inr ⟨by omega, h2⟩
  · rw [← Nat.cast_sub hia, ← h.2 _ (by omega)]
    constructor
    · rintro (⟨-, h1⟩ | ⟨-, h2⟩)
      · exact h1
      · rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at h2
        exact absurd h2 (by simp)
    · intro h1; exact Or.inl ⟨hia, h1⟩

theorem codes_zero {n : ℕ} (hn : 2 ≤ n) : Codes n 1 ({0} : Finset (ZMod n)) := by
  refine ⟨Nat.one_lt_two_pow (by omega), fun i hi => ?_⟩
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero, mem_singleton, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => h ▸ dvd_zero n, fun h => Nat.eq_zero_of_dvd_of_lt h hi⟩

theorem codes_layer {n a b c : ℕ} (hn : 2 ≤ n) (ha : a < n) (hb : b < n) (hc : c < n) (k : ℕ) :
    Codes n (layer n a b c k) (kfold {(a : ZMod n), (b : ZMod n), (c : ZMod n)} k) := by
  induction k with
  | zero => exact codes_zero hn
  | succ k ih =>
    have := (ih.rot ha).union ((ih.rot hb).union (ih.rot hc))
    rwa [← add_union, ← add_union, ← insert_eq, ← insert_eq] at this

theorem codes_layers {n a b c : ℕ} (hn : 2 ≤ n) (ha : a < n) (hb : b < n) (hc : c < n) (k : ℕ) :
    Codes n (layers n a b c k) (upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} k) := by
  induction k with
  | zero =>
    have e : upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} 0 = {0} := by simp [upTo, kfold_zero]
    rw [e]; exact codes_zero hn
  | succ k ih =>
    have := ih.union (codes_layer hn ha hb hc (k + 1))
    have e : upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} (k + 1) =
        upTo {(a : ZMod n), (b : ZMod n), (c : ZMod n)} k ∪
          kfold {(a : ZMod n), (b : ZMod n), (c : ZMod n)} (k + 1) := by
      rw [upTo, range_add_one, biUnion_insert, union_comm]; rfl
    rw [e]; exact this

theorem Codes.full_iff {n S : ℕ} [NeZero n] {X : Finset (ZMod n)} (h : Codes n S X) :
    S = 2 ^ n - 1 ↔ ∀ x, x ∈ X := by
  constructor
  · rintro rfl x
    have := (h.2 x.val (ZMod.val_lt x)).1 (by
      rw [Nat.testBit_two_pow_sub_one]; simpa using ZMod.val_lt x)
    rwa [ZMod.natCast_zmod_val] at this
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [(h.2 i hi).2 (hall _)]; simpa using hi
    · rw [Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by omega) hi))]
      simpa using hi

/-- No triple `a < b < c` whose sums of at most `w` terms cover `ZMod n` misses an element with
exactly `s` terms. -/
def tripleTest (n w s : ℕ) : Bool :=
  (List.range n).all fun c => (List.range c).all fun b => (List.range b).all fun a =>
    !Nat.beq (layers n a b c w) (2 ^ n - 1) || Nat.beq (layer n a b c s) (2 ^ n - 1)

theorem triples_17 : tripleTest 17 3 7 = true := by decide +kernel

theorem triples_25 : tripleTest 25 4 11 = true := by decide +kernel

theorem exists_sorted {n : ℕ} [NeZero n] {A : Finset (ZMod n)} (hA : A.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < n ∧ A = {(a : ZMod n), (b : ZMod n), (c : ZMod n)} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hA
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  have ex := ZMod.natCast_zmod_val x
  have ey := ZMod.natCast_zmod_val y
  have ez := ZMod.natCast_zmod_val z
  have nxy : x.val ≠ y.val := fun h => hxy (ZMod.val_injective n h)
  have nxz : x.val ≠ z.val := fun h => hxz (ZMod.val_injective n h)
  have nyz : y.val ≠ z.val := fun h => hyz (ZMod.val_injective n h)
  rcases Nat.lt_or_gt_of_ne nxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne nxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne nyz with h3 | h3
  · exact ⟨_, _, _, h1, h3, hz, by rw [ex, ey, ez]⟩
  · exact ⟨_, _, _, h2, h3, hy, by rw [ex, ey, ez, pair_comm]⟩
  · omega
  · exact ⟨_, _, _, h2, h1, hy, by rw [ex, ey, ez]; ext; simp; tauto⟩
  · exact ⟨_, _, _, h1, h2, hz, by rw [ex, ey, ez]; ext; simp; tauto⟩
  · omega
  · exact ⟨_, _, _, h3, h2, hx, by rw [ex, ey, ez]; ext; simp; tauto⟩
  · exact ⟨_, _, _, h3, h1, hx, by rw [ex, ey, ez]; ext; simp; tauto⟩

theorem no_triple {n w s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (htest : tripleTest n w s = true)
    {A : Finset (ZMod n)} (hA : A.card = 3) (ht : IsStrongOrder A (s + 1))
    (hw : IsWeakOrder A w) : False := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, b, c, hab, hbc, hc, rfl⟩ := exists_sorted hA
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 htest c
    (List.mem_range.2 hc)) b (List.mem_range.2 hbc)) a (List.mem_range.2 hab)
  rw [(codes_layers hn (by omega) (by omega) hc w).full_iff.2 hw.1] at h
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.beq_eq] at h
  obtain ⟨x, hx⟩ := ht.2.2 s (by omega) (by omega)
  exact hx ((codes_layer hn (by omega) (by omega) hc s).full_iff.1 h x)

theorem no_triple_cyclic {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G] {n w s : ℕ}
    (hcard : Nat.card G = n) (hcyc : IsAddCyclic G) (hn : 2 ≤ n) (hs : 1 ≤ s)
    (htest : tripleTest n w s = true) {A : Finset G} (hA : A.card = 3)
    (ht : IsStrongOrder A (s + 1)) (hw : IsWeakOrder A w) : False := by
  subst hcard
  let e := (zmodAddCyclicAddEquiv hcyc).symm
  exact no_triple hn hs htest (A := A.image e)
    (by rw [card_image_of_injective _ e.injective, hA])
    ((isStrongOrder_image e A _).2 ht) ((isWeakOrder_image e A _).2 hw)

section Exponent

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem nsmul_mem_kfold {A : Finset G} {a : G} (ha : a ∈ A) (k : ℕ) : k • a ∈ kfold A k := by
  induction k with
  | zero => simp [kfold_zero]
  | succ k ih => rw [kfold_succ, succ_nsmul]; exact add_mem_add ih ha

/-- In a group of exponent dividing five, a triple of finite strong order has strong order at
most eight. -/
theorem triple_exponent_five (h5 : ∀ x : G, 5 • x = 0) {A : Finset G} (hA : A.card = 3) {t : ℕ}
    (ht : IsStrongOrder A t) : t ≤ 8 := by
  obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 hA
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := ht.2.2 8 (by omega) hlt
  apply hx
  have rep : ∀ k y, y ∈ kfold {a, b, c} k → ∃ i j : ℕ, y = k • a + i • (b - a) + j • (c - a) := by
    intro k
    induction k with
    | zero => intro y hy; exact ⟨0, 0, by simpa [kfold_zero] using hy⟩
    | succ k ih =>
      intro y hy
      rw [kfold_succ] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hy
      obtain ⟨i, j, rfl⟩ := ih u hu
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨i, j, by rw [succ_nsmul]; abel⟩
      · exact ⟨i + 1, j, by rw [succ_nsmul, succ_nsmul]; abel⟩
      · exact ⟨i, j + 1, by rw [succ_nsmul, succ_nsmul]; abel⟩
  have red : ∀ (i : ℕ) (z : G), i • z = (i % 5) • z := by
    intro i z
    conv_lhs => rw [← Nat.div_add_mod i 5, add_nsmul, mul_comm, mul_nsmul', h5, nsmul_zero,
      zero_add]
  obtain ⟨i, j, hij⟩ := rep t _ (ht.2.1 (x - 8 • a + t • a))
  rw [red i, red j] at hij
  have hi := Nat.mod_lt i (by omega : 0 < 5)
  have hj := Nat.mod_lt j (by omega : 0 < 5)
  generalize i % 5 = i' at *
  generalize j % 5 = j' at *
  have e : x = (8 - i' - j') • a + i' • b + j' • c := by
    have h8 : 8 • a = (8 - i' - j') • a + i' • a + j' • a := by
      rw [← add_nsmul, ← add_nsmul]; congr 1; omega
    have : x = 8 • a + i' • (b - a) + j' • (c - a) := by
      calc x = (x - 8 • a + t • a) + 8 • a - t • a := by abel
        _ = _ := by rw [hij]; abel
    rw [this, h8, nsmul_sub, nsmul_sub]; abel
  rw [e, show 8 = (8 - i' - j') + i' + j' by omega, kfold_add, kfold_add]
  refine add_mem_add (add_mem_add ?_ (nsmul_mem_kfold (by simp) _)) (nsmul_mem_kfold (by simp) _)
  rw [show 8 - i' - j' + i' + j' - i' - j' = 8 - i' - j' by omega]
  exact nsmul_mem_kfold (by simp) _

end Exponent

/-! ## The classification for orders at least ten -/

section Main

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- For `|G| ≥ 10` a set with at least three elements has ratio below `(|G| - 1) / D |G|`. -/
theorem large_lt [Finite G] {A : Finset G} (hA : 3 ≤ A.card) {t h : ℕ} (hn : 10 ≤ Nat.card G)
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    t * D (Nat.card G) < (Nat.card G - 1) * h := by
  have := Fintype.ofFinite G
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  obtain ⟨b1, b2⟩ := large_set_bound hA ht hw
  have h1 := weakOrder_pos' hw (by omega)
  have ht1 := ht.1
  by_cases h17 : Nat.card G = 17
  · have hD : D 17 ≤ 6 :=
      D_le_of_coverTest (a := 2) (d := 6) (by omega) (by omega) (by decide +kernel)
    have htie : ¬ (h = 3 ∧ t = 8) := by
      rintro ⟨rfl, rfl⟩
      obtain ⟨m, c, hm, hc2, hlin, -, -, hmc⟩ := quotient_data ht hw (by omega)
      have hm17 : m = 17 := by
        rw [← hcard, h17] at hm
        rcases (Nat.dvd_prime (by norm_num)).1 hm with h | h <;> omega
      have := hmc (by omega)
      have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
      exact no_triple_cyclic h17 (isAddCyclic_of_prime_card h17) (by omega) (by omega) triples_17
        (by omega) ht hw
    rw [h17]
    refine (Nat.mul_le_mul_left t hD).trans_lt ?_
    rcases (show h = 1 ∨ h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | rfl | h4 <;> omega
  by_cases h25 : Nat.card G = 25
  · have hD : D 25 ≤ 8 :=
      D_le_of_coverTest (a := 3) (d := 8) (by omega) (by omega) (by decide +kernel)
    have htie : ¬ (h = 4 ∧ t = 12) := by
      rintro ⟨rfl, rfl⟩
      obtain ⟨m, c, hm, hc2, hlin, -, -, hmc⟩ := quotient_data ht hw (by omega)
      have hdiv : ∀ m : ℕ, m ∣ 25 → m = 1 ∨ m = 5 ∨ m = 25 := by
        intro m hm
        have := Nat.le_of_dvd (by omega) hm
        interval_cases m <;> omega
      have hm25 : m = 25 := by
        rw [← hcard, h25] at hm
        rcases hdiv m hm with h | h | h <;> omega
      have := hmc (by omega)
      have hA3 : A.card = 3 := by omega
      by_cases hcyc : IsAddCyclic G
      · exact no_triple_cyclic h25 hcyc (by omega) (by omega) triples_25 hA3 ht hw
      · have := triple_exponent_five (fun x => ?_) hA3 ht
        · omega
        · have hx := addOrderOf_dvd_natCard x
          rw [h25] at hx
          rcases hdiv _ hx with h | h | h
          · rw [AddMonoid.addOrderOf_eq_one_iff.1 h, nsmul_zero]
          · rw [← h]; exact addOrderOf_nsmul_eq_zero x
          · exact absurd (isAddCyclic_of_addOrderOf_eq_card x (h.trans h25.symm)) hcyc
    rw [h25]
    refine (Nat.mul_le_mul_left t hD).trans_lt ?_
    rcases (show h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ 5 ≤ h by omega) with
      rfl | rfl | rfl | rfl | h5 <;> omega
  · exact beats_D hn h17 h25 h t h1 (by omega) b2

/-- A set of finite strong order in a nontrivial group has at least two elements. -/
theorem two_le_card [Finite G] (hn : 2 ≤ Nat.card G) {A : Finset G} {t : ℕ}
    (ht : IsStrongOrder A t) : 2 ≤ A.card := by
  have h0 := card_pos.2 (nonempty_of_strong ht)
  by_contra hlt
  obtain ⟨a, rfl⟩ := card_eq_one.1 (show A.card = 1 by omega)
  have h1 := pair_generates (a := a) (b := a) (t := t) (by rwa [pair_eq_singleton])
  have h2 : Nat.card (⊤ : AddSubgroup G) = 1 := by
    rw [← h1, sub_self, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.card_bot]
  rw [AddSubgroup.card_top] at h2
  omega

theorem ratio_mul_le [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    t * D (Nat.card G) ≤ (Nat.card G - 1) * h ∧
      (t * D (Nat.card G) = (Nat.card G - 1) * h ↔
        (∃ a b : G, a ≠ b ∧ A = {a, b} ∧ AddSubgroup.zmultiples (b - a) = ⊤) ∧
          h = D (Nat.card G)) := by
  rcases Nat.eq_or_lt_of_le (two_le_card (by omega) ht) with hc | hc
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc.symm
    have hgen := pair_generates ht
    obtain ⟨hs, hD⟩ := pair_orders rfl (by omega) hgen
    obtain rfl := strongOrder_unique ht hs
    refine ⟨Nat.mul_le_mul_left _ (hD h hw), fun he => ⟨⟨a, b, hab, rfl, hgen⟩, ?_⟩, ?_⟩
    · exact (Nat.eq_of_mul_eq_mul_left (by omega) he).symm
    · rintro ⟨-, he⟩; rw [he]
  · have hlt := large_lt hc hn ht hw
    refine ⟨hlt.le, fun he => absurd he hlt.ne, ?_⟩
    rintro ⟨⟨a, b, hab, rfl, -⟩, -⟩
    rw [card_pair hab] at hc
    omega

theorem div_facts [Finite G] (hn : 2 ≤ Nat.card G) {A : Finset G} {h : ℕ}
    (hw : IsWeakOrder A h) : (0 : ℝ) < h ∧ (0 : ℝ) < D (Nat.card G) ∧
      ((Nat.card G - 1 : ℕ) : ℝ) = (Nat.card G : ℝ) - 1 := by
  have := Fintype.ofFinite G
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast weakOrder_pos' hw (by rwa [← Nat.card_eq_fintype_card])
  · exact_mod_cast D_pos hn
  · rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- **The ratio bound.** In every finite abelian group `G` of order `n ≥ 10`, every set with strong
order `t` and weak order `h` satisfies `t / h ≤ (n - 1) / D n`. -/
theorem ratio_le [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    (t : ℝ) / h ≤ ((Nat.card G : ℝ) - 1) / D (Nat.card G) := by
  obtain ⟨h1, h2, h3⟩ := div_facts (by omega) hw
  rw [div_le_div_iff₀ h1 h2, ← h3]
  exact_mod_cast (ratio_mul_le hn ht hw).1

/-- **The equality case.** For `n ≥ 10` equality holds in `ratio_le` exactly when `A` has two
elements whose difference generates `G` and its weak order is `D n`. -/
theorem ratio_eq_iff [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    (t : ℝ) / h = ((Nat.card G : ℝ) - 1) / D (Nat.card G) ↔
      (∃ a b : G, a ≠ b ∧ A = {a, b} ∧ AddSubgroup.zmultiples (b - a) = ⊤) ∧
        h = D (Nat.card G) := by
  obtain ⟨h1, h2, h3⟩ := div_facts (by omega) hw
  rw [← (ratio_mul_le hn ht hw).2, div_eq_div_iff h1.ne' h2.ne', ← h3]
  exact_mod_cast Iff.rfl

variable (G) in
/-- In a finite group the supremum `g G` is a maximum. -/
theorem g_mem_ratioSet [Finite G] : g G ∈ ratioSet G := by
  have := Fintype.ofFinite G
  have ht : IsStrongOrder (univ : Finset G) 1 :=
    ⟨by omega, fun x => by rw [kfold_one]; exact mem_univ x, fun s h1 h2 => by omega⟩
  obtain ⟨h, hw⟩ := exists_weakOrder_of_strong ht
  exact Set.Nonempty.csSup_mem ⟨_, univ, 1, h, ht, hw, rfl⟩ ratioSet_finite

theorem le_g_of_orders [Finite G] {A : Finset G} {t h : ℕ} (ht : IsStrongOrder A t)
    (hw : IsWeakOrder A h) : (t : ℝ) / h ≤ g G := by
  have := Fintype.ofFinite G
  exact le_csSup ratioSet_finite.bddAbove ⟨A, t, h, ht, hw, rfl⟩

/-- The best consecutive pair has ratio `(n - 1) / D n`. -/
theorem pair_ratio_le_g {n : ℕ} (hn : 2 ≤ n) : ((n : ℝ) - 1) / D n ≤ g (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := D_attained hn
  have := le_g_of_orders (consec_strong a hn) ha
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at this

/-- **The exact maximum.** `g (ℤ/nℤ) = (n - 1) / D n` for every `n ≥ 10`. -/
theorem g_eq {n : ℕ} (hn : 10 ≤ n) : g (ZMod n) = ((n : ℝ) - 1) / D n := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (pair_ratio_le_g (by omega))
  obtain ⟨A, t, h, ht, hw, he⟩ := g_mem_ratioSet (ZMod n)
  rw [he]
  simpa [Nat.card_zmod] using ratio_le (by rwa [Nat.card_zmod]) ht hw

end Main
end LeQiuExactRatio

namespace CyclicBridge

lemma mem_kfold_iff_represents {n : ℕ} (A : Finset (ZMod n)) (k : ℕ) (x : ZMod n) :
    x ∈ kfold A k ↔ represents A k x := by
  induction k generalizing x with
  | zero =>
      constructor
      · intro hx
        have hx0 : x = 0 := by simpa [kfold] using hx
        refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
        simp [hx0]
      · rintro ⟨f, -, hf⟩
        have h0 : (∑ i : Fin 0, f i) = 0 := by simp
        have hx : x = 0 := by rw [← hf, h0]
        simpa [kfold] using hx
  | succ k ih =>
      rw [kfold_succ, mem_add]
      constructor
      · rintro ⟨y, hy, a, ha, hxa⟩
        subst hxa
        obtain ⟨f, hfA, hfsum⟩ := (ih y).mp hy
        refine ⟨Fin.snoc f a, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using ha
          · intro j
            simpa using hfA j
        · rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hfsum]
      · rintro ⟨f, hfA, hfsum⟩
        let g : Fin k → ZMod n := fun i => f i.castSucc
        have hgA : ∀ i, g i ∈ A := fun i => hfA i.castSucc
        have hlast : f (Fin.last k) ∈ A := hfA (Fin.last k)
        have hsum : (∑ i : Fin k, g i) + f (Fin.last k) = x := by
          rw [← hfsum, Fin.sum_univ_castSucc]
        exact ⟨∑ i : Fin k, g i, (ih _).mpr ⟨g, hgA, rfl⟩, f (Fin.last k), hlast, hsum⟩

lemma strong_weak_of_orders {n : ℕ} (A : Finset (ZMod n)) {t h : ℕ}
    (ha : orders A t h) :
    IsStrongOrder A t ∧ IsWeakOrder A h := by
  rcases ha with ⟨hl1, hl2⟩
  rcases hl1 with ⟨htmem, htmin⟩
  rcases hl2 with ⟨hwmem, hwmin⟩
  rcases htmem with ⟨ht0, htall⟩
  refine ⟨⟨ht0, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    exact (mem_kfold_iff_represents A t x).mpr (htall x)
  · intro s hs0 hst
    by_contra h
    have hall : ∀ x, x ∈ kfold A s := by
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    have hs_mem : s ∈ {k : ℕ | 0 < k ∧ ∀ x, represents A k x} :=
      ⟨hs0, fun x => (mem_kfold_iff_represents A s x).mp (hall x)⟩
    have := htmin hs_mem
    omega
  · intro x
    obtain ⟨j, hj, hx⟩ := hwmem x
    rw [mem_upTo]
    exact ⟨j, hj, (mem_kfold_iff_represents A j x).mpr hx⟩
  · intro s hs
    by_contra h
    have hall : ∀ x, x ∈ upTo A s := by
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    have hs_mem : s ∈ {k : ℕ | ∀ x, ∃ j ≤ k, represents A j x} := by
      intro x
      have hx := hall x
      rw [mem_upTo] at hx
      obtain ⟨j, hj, hkj⟩ := hx
      exact ⟨j, hj, (mem_kfold_iff_represents A j x).mp hkj⟩
    have := hwmin hs_mem
    omega

lemma orders_of_strong_weak {n : ℕ} (A : Finset (ZMod n)) {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) : orders A t h := by
  rcases ht with ⟨ht0, htall, htmin⟩
  rcases hw with ⟨hwall, hwmin⟩
  constructor
  · refine ⟨⟨ht0, fun x => (mem_kfold_iff_represents A t x).mp (htall x)⟩, ?_⟩
    intro s hs
    by_contra hts
    have hst : s < t := by omega
    obtain ⟨x, hx⟩ := htmin s hs.1 hst
    exact hx ((mem_kfold_iff_represents A s x).mpr (hs.2 x))
  · refine ⟨?_, ?_⟩
    · intro x
      have hx := hwall x
      rw [mem_upTo] at hx
      obtain ⟨j, hj, hkj⟩ := hx
      exact ⟨j, hj, (mem_kfold_iff_represents A j x).mp hkj⟩
    · intro s hs
      by_contra hsh
      have hsl : s < h := by omega
      obtain ⟨x, hx⟩ := hwmin s hsl
      apply hx
      rw [mem_upTo]
      obtain ⟨j, hj, hjx⟩ := hs x
      exact ⟨j, hj, (mem_kfold_iff_represents A j x).mpr hjx⟩


end CyclicBridge

theorem solution (n : ℕ) (hn : 10 ≤ n) (A : Finset (ZMod n))
    (t h : ℕ) (ha : orders A t h)
    (hm : ∀ B : Finset (ZMod n), ∀ u v : ℕ, orders B u v → u*h ≤ t*v) :
    ∃ a b : ZMod n, a ≠ b ∧ A = {a,b} ∧ ∀ x : ZMod n, ∃ j : ℕ, j • (b-a) = x := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨ht, hw⟩ := CyclicBridge.strong_weak_of_orders A ha
  have : Finite (ZMod n) := inferInstance
  have hhpos : 0 < h := by
    have := LeQiuOrderRatio.weakOrder_pos hw (by omega)
    omega
  have hsup : g (ZMod n) = (t : ℝ) / (h : ℝ) := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨(t : ℝ) / (h : ℝ), A, t, h, ht, hw, rfl⟩
      · rintro r ⟨B, u, v, hu, hv, rfl⟩
        have hord : orders B u v := CyclicBridge.orders_of_strong_weak B hu hv
        have huv := hm B u v hord
        have hvpos : 0 < v := by
          have := LeQiuOrderRatio.weakOrder_pos hv (by omega)
          omega
        have hupper : (u : ℝ) * (h : ℝ) ≤ (t : ℝ) * (v : ℝ) := by exact_mod_cast huv
        rw [div_le_div_iff₀ (by exact_mod_cast hvpos) (by exact_mod_cast hhpos)]
        exact hupper
    · exact LeQiuExactRatio.le_g_of_orders ht hw
  have hratio : (t : ℝ) / (h : ℝ) = ((n : ℝ) - 1) / LeQiuExactRatio.D n := by
    rw [← hsup, LeQiuExactRatio.g_eq hn]
  have hcard : 10 ≤ Nat.card (ZMod n) := by rwa [Nat.card_zmod]
  have hratio' : (t : ℝ) / (h : ℝ) =
      ((Nat.card (ZMod n) : ℝ) - 1) / LeQiuExactRatio.D (Nat.card (ZMod n)) := by
    rw [Nat.card_zmod]
    exact hratio
  obtain ⟨⟨a, b, hab, hA, hgen⟩, -⟩ :=
    (LeQiuExactRatio.ratio_eq_iff (G := ZMod n) hcard ht hw).mp hratio'
  refine ⟨a, b, hab, hA, ?_⟩
  intro x
  have hx : x ∈ AddSubgroup.zmultiples (b - a) := by rw [hgen]; trivial
  rw [AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨k, hk⟩ := hx
  have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
  let j : ℕ := (k % (n : ℤ)).toNat
  have hcast : (j : ℤ) = k % (n : ℤ) := by
    dsimp [j]
    exact Int.toNat_of_nonneg hmod_nonneg
  have hnz : ((n : ℤ) • (b - a)) = 0 := by
    have hnat : (n : ℤ) • (b - a) = n • (b - a) := natCast_zsmul (b - a) n
    rw [hnat, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hdecomp : (n : ℤ) * (k / (n : ℤ)) + k % (n : ℤ) = k :=
    Int.mul_ediv_add_emod k (n : ℤ)
  have hkeq : ((k % (n : ℤ)) : ℤ) • (b - a) = k • (b - a) := by
    conv_rhs => rw [← hdecomp]
    rw [add_smul, mul_comm (n : ℤ) (k / (n : ℤ)), mul_smul, hnz, smul_zero, zero_add]
  refine ⟨j, ?_⟩
  have hjz : ((j : ℤ) • (b - a)) = k • (b - a) := by rw [hcast, hkeq]
  have hjn : j • (b - a) = ((j : ℤ) • (b - a)) := by
    exact (natCast_zsmul (b - a) j).symm
  rw [hjn, hjz]
  exact hk


