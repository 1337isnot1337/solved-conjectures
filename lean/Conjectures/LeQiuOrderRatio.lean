import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals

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

/-! ## Real-number estimates for the ratio -/

theorem sqrt_facts (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ Real.sqrt ((n : ℝ) / 3) ∧ 3 * Real.sqrt ((n : ℝ) / 3) ^ 2 = n := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) / 3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : 1 * 3 ≤ n)
  · rw [Real.sq_sqrt h0]; ring

theorem ratio_pair_le {n t h : ℕ} (hn : 3 ≤ n) (ht : t ≤ n - 1) (hh : 3 * n ≤ (h + 2) ^ 2)
    (h1 : 1 ≤ h) : (t : ℝ) / h ≤ Real.sqrt ((n : ℝ) / 3) + 1 := by
  obtain ⟨hq1, hq2⟩ := sqrt_facts n hn
  set q := Real.sqrt ((n : ℝ) / 3)
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have htR : (t : ℝ) ≤ n - 1 := by
    have : t + 1 ≤ n := by omega
    have : (t : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have hhh : 3 * (n : ℝ) ≤ ((h : ℝ) + 2) ^ 2 := by exact_mod_cast hh
  have h3q : 3 * q ≤ (h : ℝ) + 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem ratio_large_le {n t h : ℕ} (hn : 3 ≤ n) (h2t : 2 * t ≤ n) (h2t' : 2 * t ≤ h ^ 2 + 3 * h)
    (h1 : 1 ≤ h) : (t : ℝ) / h ≤ Real.sqrt ((n : ℝ) / 3) + 1 := by
  obtain ⟨hq1, hq2⟩ := sqrt_facts n hn
  set q := Real.sqrt ((n : ℝ) / 3)
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have a1 : 2 * (t : ℝ) ≤ n := by exact_mod_cast h2t
  have a2 : 2 * (t : ℝ) ≤ (h : ℝ) ^ 2 + 3 * h := by exact_mod_cast h2t'
  rw [div_le_iff₀ (by linarith)]
  rcases le_or_gt (h : ℝ) (2 * q - 1) with hle | hgt
  · nlinarith
  · nlinarith

theorem ratio_one_le {n h : ℕ} (hn : 3 ≤ n) (h1 : 1 ≤ h) :
    ((1 : ℕ) : ℝ) / h ≤ Real.sqrt ((n : ℝ) / 3) + 1 := by
  obtain ⟨hq1, -⟩ := sqrt_facts n hn
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast h1
  rw [div_le_iff₀ (by linarith)]
  push_cast
  nlinarith

/-! ## Kneser's theorem (an explicit hypothesis) and sets of size at least three -/

/-- The stabilizer `{g | S + g = S}` of a set of residues. -/
def stab {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : Finset (ZMod n) :=
  univ.filter (fun g => S + {g} = S)

/-- **Kneser's theorem** for cyclic groups, stated as an explicit hypothesis
(it is not in Mathlib): for nonempty `A, B ⊆ ℤ/nℤ` with `H` the stabilizer of
`A + B`, `|A + B| ≥ |A + H| + |B + H| - |H|`. -/
def KneserHypothesis : Prop :=
  ∀ (n : ℕ) [NeZero n] (A B : Finset (ZMod n)), A.Nonempty → B.Nonempty →
    (A + stab (A + B)).card + (B + stab (A + B)).card ≤ (A + B).card + (stab (A + B)).card

/-- Sum over `i < k` of `i + 2`. -/
def tri (k : ℕ) : ℕ := ∑ i ∈ range k, (i + 2)

theorem two_mul_tri (k : ℕ) : 2 * tri k = k ^ 2 + 3 * k := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    simp only [tri, sum_range_succ] at ih ⊢
    rw [mul_add, ih]; ring

/-- The arithmetic consequence of superadditivity used for sets of size at least three. -/
theorem chain_arith (f : ℕ → ℤ) (n u t h : ℕ) (hu : 1 ≤ u) (ht : 2 ≤ t) (hh : 1 ≤ h)
    (hsup : ∀ i j, i + j ≤ t - 1 → f i + f j ≤ f (i + j))
    (hnn : ∀ k, 0 ≤ f k) (h0 : f 0 = 0) (htop : f (t - 1) + 2 * u ≤ n)
    (hcov : (n : ℤ) ≤ ∑ i ∈ range (h + 1), (f i + u)) (h1 : (u : ℤ) ≤ f 1)
    (h1' : (3 : ℤ) ≤ f 1 + u) :
    2 * t ≤ n ∧ 2 * t ≤ h ^ 2 + 3 * h := by
  have lin : ∀ k, k ≤ t - 1 → (k : ℤ) * f 1 ≤ f k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      have e1 := hsup k 1 (by omega)
      have e2 := ih (by omega)
      push_cast
      linarith
  have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  constructor
  · have hl := lin (t - 1) le_rfl
    rw [hcast] at hl
    have htz : (2 : ℤ) ≤ t := by exact_mod_cast ht
    rcases Nat.eq_or_lt_of_le hu with hu1 | hu2
    · have hf1 : (2 : ℤ) ≤ f 1 := by rw [← hu1] at h1'; push_cast at h1'; linarith
      have : ((t : ℤ) - 1) * 2 ≤ ((t : ℤ) - 1) * f 1 :=
        mul_le_mul_of_nonneg_left hf1 (by linarith)
      rw [← hu1] at htop
      zify
      push_cast at htop
      linarith
    · have hu2' : (2 : ℤ) ≤ u := by exact_mod_cast hu2
      have : ((t : ℤ) - 1) * u ≤ ((t : ℤ) - 1) * f 1 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      zify
      nlinarith
  · by_contra hcon
    push Not at hcon
    have hT := two_mul_tri h
    obtain ⟨s, hs⟩ : ∃ s, s = h ^ 2 := ⟨_, rfl⟩
    rw [← hs] at hT hcon
    have hTh : tri h ≤ t - 1 := by omega
    have hhs : h ≤ s := by rw [hs]; nlinarith
    have hTge : h + 1 ≤ tri h := by omega
    have chain : ∀ k, tri k ≤ t - 1 → ∑ i ∈ range k, f (i + 2) ≤ f (tri k) := by
      intro k
      induction k with
      | zero => intro _; simp [tri, h0]
      | succ k ih =>
        intro hk
        have hk' : tri k + (k + 2) ≤ t - 1 := by simpa [tri, sum_range_succ] using hk
        have e1 := ih (by omega)
        have e2 := hsup (tri k) (k + 2) hk'
        rw [sum_range_succ]
        have : tri (k + 1) = tri k + (k + 2) := by simp [tri, sum_range_succ]
        rw [this]
        linarith
    have step : ∀ i ∈ range h, f (i + 1) + f 1 ≤ f (i + 2) := by
      intro i hi
      have := hsup (i + 1) 1 (by have := mem_range.1 hi; omega)
      simpa using this
    have sum1 := sum_le_sum step
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at sum1
    have sum2 : ∑ i ∈ range (h + 1), f i = ∑ i ∈ range h, f (i + 1) + f 0 := sum_range_succ' _ _
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hcov
    have hmono : f (tri h) ≤ f (t - 1) := by
      have := hsup (tri h) (t - 1 - tri h) (by omega)
      rw [show tri h + (t - 1 - tri h) = t - 1 by omega] at this
      linarith [hnn (t - 1 - tri h)]
    have hc := chain h hTh
    have hprod : (h : ℤ) * u ≤ (h : ℤ) * f 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hu' : (1 : ℤ) ≤ u := by exact_mod_cast hu
    push_cast at hcov htop
    linarith

section Kneser

variable {n : ℕ} [NeZero n]

theorem mem_stab {S : Finset (ZMod n)} {g : ZMod n} : g ∈ stab S ↔ S + {g} = S := by
  simp [stab]

theorem add_mem_of_stab {S : Finset (ZMod n)} {g x : ZMod n} (hg : g ∈ stab S) (hx : x ∈ S) :
    x + g ∈ S := by
  rw [mem_stab] at hg
  rw [← hg]
  exact add_mem_add hx (mem_singleton_self g)

omit [NeZero n] in
theorem singleton_zero_add' (S : Finset (ZMod n)) : ({0} : Finset (ZMod n)) + S = S := by
  ext x; simp [mem_add]

omit [NeZero n] in
theorem add_singleton_zero' (S : Finset (ZMod n)) : S + ({0} : Finset (ZMod n)) = S := by
  ext x; simp [mem_add]

theorem zero_mem_stab (S : Finset (ZMod n)) : (0 : ZMod n) ∈ stab S := by
  rw [mem_stab, add_singleton_zero']

theorem add_mem_stab {S : Finset (ZMod n)} {g1 g2 : ZMod n} (h1 : g1 ∈ stab S)
    (h2 : g2 ∈ stab S) : g1 + g2 ∈ stab S := by
  rw [mem_stab] at *
  rw [← singleton_add_singleton, ← add_assoc, h1, h2]

theorem neg_mem_stab {S : Finset (ZMod n)} {g : ZMod n} (h : g ∈ stab S) : -g ∈ stab S := by
  rw [mem_stab] at *
  conv_lhs => rw [← h]
  rw [add_assoc, singleton_add_singleton, add_neg_cancel, add_singleton_zero']

theorem stab_add_singleton {S : Finset (ZMod n)} {g : ZMod n} (hg : g ∈ stab S) :
    stab S + {g} = stab S := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
    rw [mem_singleton] at hz
    subst hz
    exact add_mem_stab hy hg
  · rw [card_add_singleton]

theorem stab_add_stab (S : Finset (ZMod n)) : stab S + stab S = stab S := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
    exact add_mem_stab hy hz
  · exact subset_add_left _ (zero_mem_stab S)

/-- **Larger sets.** Under Kneser's theorem, a set of size at least three with
strong order `t ≥ 2` and weak order `h ≥ 1` satisfies `2t ≤ n` and `2t ≤ h² + 3h`. -/
theorem large_set_bound (hK : KneserHypothesis) {A : Finset (ZMod n)} (hA : 3 ≤ A.card)
    {t h : ℕ} (ht : IsStrongOrder A t) (hh : IsWeakOrder A h) (ht2 : 2 ≤ t) (h1 : 1 ≤ h) :
    2 * t ≤ n ∧ 2 * t ≤ h ^ 2 + 3 * h := by
  classical
  have hAne : A.Nonempty := card_pos.1 (by omega)
  set H := stab (kfold A (t - 1)) with hH
  have hPne : ∃ x, x ∉ kfold A (t - 1) := ht.2.2 (t - 1) (by omega) (by omega)
  have hPH : kfold A (t - 1) + H = kfold A (t - 1) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
      exact add_mem_of_stab hz hy
    · exact subset_add_left _ (zero_mem_stab _)
  have hHH : H + H = H := stab_add_stab _
  have hHne : H.Nonempty := ⟨0, zero_mem_stab _⟩
  have hstab : ∀ k ≤ t - 1, stab (kfold A k + H) = H := by
    intro k hk
    ext g
    constructor
    · intro hg
      rw [mem_stab] at hg
      rw [hH, mem_stab]
      have hdecomp : kfold A (t - 1) = (kfold A k + H) + kfold A (t - 1 - k) := by
        rw [add_right_comm, ← kfold_add, show k + (t - 1 - k) = t - 1 by omega, hPH]
      calc kfold A (t - 1) + {g} = ((kfold A k + H) + kfold A (t - 1 - k)) + {g} := by
            rw [← hdecomp]
        _ = ((kfold A k + H) + {g}) + kfold A (t - 1 - k) := by rw [add_right_comm]
        _ = kfold A (t - 1) := by rw [hg, ← hdecomp]
    · intro hg
      rw [mem_stab, add_assoc, stab_add_singleton hg]
  have hNk : ∀ k, H.card ≤ (kfold A k + H).card := fun k => by
    obtain ⟨z, hz⟩ := kfold_nonempty hAne k
    calc H.card = ({z} + H).card := (card_singleton_add z H).symm
      _ ≤ _ := card_le_card (add_subset_add_right (singleton_subset_iff.2 hz))
  have hsup : ∀ i j, i + j ≤ t - 1 →
      (kfold A i + H).card + (kfold A j + H).card ≤ (kfold A (i + j) + H).card + H.card := by
    intro i j hij
    have hXY : (kfold A i + H) + (kfold A j + H) = kfold A (i + j) + H := by
      rw [add_add_add_comm, ← kfold_add, hHH]
    have hX : (kfold A i + H) + H = kfold A i + H := by rw [add_assoc, hHH]
    have hY : (kfold A j + H) + H = kfold A j + H := by rw [add_assoc, hHH]
    have := hK n (kfold A i + H) (kfold A j + H) ((kfold_nonempty hAne i).add hHne)
      ((kfold_nonempty hAne j).add hHne)
    rw [hXY, hstab (i + j) hij, hX, hY] at this
    exact this
  have htop : (kfold A (t - 1) + H).card + H.card ≤ n := by
    rw [hPH]
    obtain ⟨g, hg⟩ := hPne
    have hdisj : Disjoint (kfold A (t - 1)) ({g} + H) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx'
      rw [mem_singleton] at hy
      subst hy
      apply hg
      have := add_mem_of_stab (neg_mem_stab hz) hx
      simpa using this
    calc (kfold A (t - 1)).card + H.card
        = (kfold A (t - 1)).card + ({g} + H).card := by rw [card_singleton_add]
      _ = (kfold A (t - 1) ∪ ({g} + H)).card := (card_union_of_disjoint hdisj).symm
      _ ≤ (univ : Finset (ZMod n)).card := card_le_card (subset_univ _)
      _ = n := card_univ_zmod
  have hcov : n ≤ ∑ i ∈ range (h + 1), (kfold A i + H).card := by
    calc n = (univ : Finset (ZMod n)).card := card_univ_zmod.symm
      _ ≤ ((range (h + 1)).biUnion (fun i => kfold A i + H)).card := by
        apply card_le_card
        intro x _
        obtain ⟨k, hk, hx⟩ := mem_upTo.1 (hh.1 x)
        exact mem_biUnion.2 ⟨k, mem_range.2 (by omega), subset_add_left _ (zero_mem_stab _) hx⟩
      _ ≤ _ := card_biUnion_le
  have hN0 : (kfold A 0 + H).card = H.card := by rw [kfold_zero, singleton_zero_add']
  have hA1 : kfold A 1 = A := by rw [kfold_succ, kfold_zero, singleton_zero_add']
  have hN1 : 2 * H.card ≤ (A + H).card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a1, ha1⟩ := id hAne
    have hsame : ∀ a ∈ A, a - a1 ∈ H := by
      intro a ha
      by_contra hnot
      have hdisj : Disjoint ({a} + H) ({a1} + H) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
        obtain ⟨y', hy', z', hz', he⟩ := mem_add.1 hx'
        rw [mem_singleton] at hy hy'
        subst hy hy'
        apply hnot
        have e : y - y' = z' + -z := by
          calc y - y' = (y + z) - y' - z := by abel
            _ = (y' + z') - y' - z := by rw [he]
            _ = z' + -z := by abel
        rw [e]
        exact add_mem_stab hz' (neg_mem_stab hz)
      have h2 : ({a} + H).card + ({a1} + H).card ≤ (A + H).card := by
        rw [← card_union_of_disjoint hdisj]
        apply card_le_card
        apply union_subset <;> apply add_subset_add_right <;> simpa
      rw [card_singleton_add, card_singleton_add] at h2
      omega
    have hsub : ∀ k, kfold A k ⊆ {k • a1} + H := by
      intro k
      induction k with
      | zero =>
        intro x hx
        rw [kfold_zero, mem_singleton] at hx
        subst hx
        exact mem_add.2 ⟨0, by simp, 0, zero_mem_stab _, by simp⟩
      | succ k ih =>
        intro x hx
        rw [kfold_succ] at hx
        obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.1 hx
        obtain ⟨w, hw, z, hz, rfl⟩ := mem_add.1 (ih hy)
        rw [mem_singleton] at hw
        subst hw
        exact mem_add.2 ⟨(k + 1) • a1, mem_singleton_self _, z + (a - a1),
          add_mem_stab hz (hsame a ha), by rw [succ_nsmul]; abel⟩
    have hHuniv : ∀ g, g ∈ H := by
      have hcard : n ≤ H.card := by
        calc n = (univ : Finset (ZMod n)).card := card_univ_zmod.symm
          _ ≤ ({t • a1} + H).card := card_le_card (fun x _ => hsub t (ht.2.1 x))
          _ = H.card := card_singleton_add _ _
      have hle : H.card ≤ (univ : Finset (ZMod n)).card := card_le_card (subset_univ _)
      have hu := card_univ_zmod (n := n)
      have : H = univ := eq_of_subset_of_card_le (subset_univ _) (by omega)
      intro g; rw [this]; exact mem_univ g
    obtain ⟨g, hg⟩ := hPne
    obtain ⟨p, hp⟩ := kfold_nonempty hAne (t - 1)
    apply hg
    have := add_mem_of_stab (hHuniv (g - p)) hp
    simpa using this
  have hA3 : 3 ≤ (A + H).card := hA.trans (card_le_card (subset_add_left _ (zero_mem_stab _)))
  have hu : 1 ≤ H.card := card_pos.2 hHne
  refine chain_arith (fun k => ((kfold A k + H).card : ℤ) - H.card) n H.card t h hu ht2 h1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    have := hsup i j hij
    omega
  · intro k
    have := hNk k
    omega
  · simp only [hN0]; ring
  · omega
  · simp only [sub_add_cancel]
    exact_mod_cast hcov
  · rw [hA1]; omega
  · rw [hA1]; omega

end Kneser

/-! ## The upper bound -/

theorem ratio_le_of_orders (hK : KneserHypothesis) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {A : Finset (ZMod n)} {t h : ℕ} (ht : IsStrongOrder A t) (hh : IsWeakOrder A h) :
    (t : ℝ) / h ≤ Real.sqrt ((n : ℝ) / 3) + 1 := by
  have h1 := weakOrder_pos hh (by omega)
  have h2 := two_le_card_of_strong ht (by omega)
  rcases Nat.eq_or_lt_of_le h2 with hc | hc
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 hc.symm
    exact ratio_pair_le hn (pair_strong_le ht (by omega)) (pair_weak_bound hh) h1
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt ht.1) with ht1 | ht2
    · rw [← ht1]; exact ratio_one_le hn h1
    · obtain ⟨b1, b2⟩ := large_set_bound hK hc ht hh ht2 h1
      exact ratio_large_le hn b1 b2 h1

/-- **Upper bound** (assuming Kneser's theorem): `g(ℤ/nℤ) ≤ √(n/3) + 1` for `n ≥ 3`. -/
theorem g_le (hK : KneserHypothesis) (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    g (ZMod n) ≤ Real.sqrt ((n : ℝ) / 3) + 1 := by
  apply csSup_le
  · obtain ⟨h, hh⟩ := exists_weakOrder_of_strong (consec_strong (0 : ZMod n) (by omega))
    exact ⟨_, _, _, _, consec_strong (0 : ZMod n) (by omega), hh, rfl⟩
  · rintro r ⟨A, t, h, ht, hh, rfl⟩
    exact ratio_le_of_orders hK hn ht hh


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

/-! ## Choosing the L-shape parameters -/

/-- Integer arithmetic behind the choice of parameters. -/
theorem params_arith (K J D N : ℤ) (hK182 : 182 ≤ K) (hJ0 : 0 ≤ J) (hJ7 : J ≤ 7) (hD0 : 0 ≤ D)
    (F1 : 3 * (2 * K + 1) ^ 2 ≤ 4 * N + 1)
    (F3 : 2 * N ≤ J * (2 * K + 1) + 6 * K ^ 2 + 6 * K + 1)
    (F4 : 1 ≤ J → (J - 1) * (2 * K + 1) + 6 * K ^ 2 + 6 * K + 1 < 2 * N)
    (F5 : J * (2 * K + 1) + 6 * K ^ 2 + 6 * K + 1 ≤ 2 * N + 6 * D ^ 2 + 2 * J * D)
    (F6 : 1 ≤ D → 2 * N + 6 * (D - 1) ^ 2 + 2 * J * (D - 1) <
      J * (2 * K + 1) + 6 * K ^ 2 + 6 * K + 1) :
    ∃ p x y : ℤ, 1 ≤ p ∧ 0 ≤ x ∧ 0 ≤ y ∧ x < p + y ∧ y < p + 1 + x ∧
      N = p * (p + 1) + p * x + (p + 1) * y ∧ x ≤ y ∧
      2 * (2 * p - 1 + y) ≤ 6 * K + 12 * D + 20 ∧ (1 ≤ D → 6 * (D - 1) ^ 2 < 2 * K + 1) := by
  have eK : (2 * K + 1) ^ 2 = 4 * K ^ 2 + 4 * K + 1 := by ring
  obtain ⟨A, hA⟩ : ∃ A, A = J * (2 * K + 1) + 6 * K ^ 2 + 6 * K + 1 - 2 * N := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 6 * D ^ 2 + 2 * J * D - A := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by omega
  have hA1 : A < 2 * K + 1 := by
    rcases (show J = 0 ∨ 0 < J by omega) with h | h
    · subst h; omega
    · have h4 := F4 (by omega)
      have e : (J - 1) * (2 * K + 1) = J * (2 * K + 1) - (2 * K + 1) := by ring
      omega
  have hF0 : 0 ≤ F := by omega
  have hF1 : F ≤ 12 * D + 2 * J := by
    rcases (show D = 0 ∨ 0 < D by omega) with h | h
    · subst h; omega
    · have h6 := F6 (by omega)
      have e1 : (D - 1) ^ 2 = D ^ 2 - 2 * D + 1 := by ring
      have e2 : 2 * J * (D - 1) = 2 * J * D - 2 * J := by ring
      omega
  have hDb : 1 ≤ D → 6 * (D - 1) ^ 2 < 2 * K + 1 := by
    intro h
    have h6 := F6 h
    have : 0 ≤ 2 * J * (D - 1) := by
      have : 0 ≤ D - 1 := by omega
      positivity
    omega
  have hKD : 13 * D + 14 ≤ K := by
    rcases (show D = 0 ∨ 0 < D by omega) with h | h
    · omega
    · have hb := hDb (by omega)
      by_contra hcon
      push Not at hcon
      have hD13 : 13 ≤ D := by omega
      have : 12 * (D - 1) ≤ (D - 1) ^ 2 := by nlinarith
      omega
  refine ⟨K - D, (K + 2 * D + 3 * D ^ 2 + J * D - J * K + N - 3 * K ^ 2 - 3 * K) - F,
    K + 2 * D + 3 * D ^ 2 + J * D - J * K + N - 3 * K ^ 2 - 3 * K, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hDb⟩
  all_goals
    have hy2 : 2 * (K + 2 * D + 3 * D ^ 2 + J * D - J * K + N - 3 * K ^ 2 - 3 * K) =
        (2 * (K - D) + 1) + (6 * D + J) + F := by rw [hF, hA]; ring
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hF, hA]; ring
  · omega
  · have e : 2 * (2 * (K - D) - 1 + (K + 2 * D + 3 * D ^ 2 + J * D - J * K + N - 3 * K ^ 2 -
        3 * K)) = 6 * K - 1 + J + F := by rw [hF, hA]; ring
    omega

/-- For `n ≥ 100000` there are parameters with small diameter. -/
theorem exists_params (n : ℕ) (hn : 100000 ≤ n) :
    ∃ p x y : ℤ, 1 ≤ p ∧ 0 ≤ x ∧ 0 ≤ y ∧ x < p + y ∧ y < p + 1 + x ∧
      (n : ℤ) = p * (p + 1) + p * x + (p + 1) * y ∧ x ≤ y ∧
      ∃ K D : ℤ, 0 ≤ D ∧ 0 ≤ K ∧ 2 * (2 * p - 1 + y) ≤ 6 * K + 12 * D + 20 ∧
        3 * (2 * K + 1) ^ 2 ≤ 4 * n + 1 ∧ (1 ≤ D → 6 * (D - 1) ^ 2 < 2 * K + 1) := by
  classical
  have hk : ∃ k : ℕ, 4 * n + 1 < 3 * (2 * k + 3) ^ 2 := ⟨n, by nlinarith⟩
  obtain ⟨k, hk1, hkmin⟩ : ∃ k : ℕ, 4 * n + 1 < 3 * (2 * k + 3) ^ 2 ∧
      ∀ k' < k, ¬ 4 * n + 1 < 3 * (2 * k' + 3) ^ 2 :=
    ⟨Nat.find hk, Nat.find_spec hk, fun k' hk' => Nat.find_min hk hk'⟩
  have hk2 : 3 * (2 * k + 1) ^ 2 ≤ 4 * n + 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; omega
    · have := hkmin (k - 1) (by omega)
      push Not at this
      have e : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
      rwa [e] at this
  have hkbig : 182 ≤ k := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 * k + 3 ≤ 365 := by omega
    have h2 : (2 * k + 3) ^ 2 ≤ 365 ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hj : ∃ j : ℕ, 2 * n ≤ j * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1 :=
    ⟨2 * n, by nlinarith⟩
  obtain ⟨j, hj1, hjmin⟩ : ∃ j : ℕ, 2 * n ≤ j * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1 ∧
      ∀ j' < j, ¬ 2 * n ≤ j' * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1 :=
    ⟨Nat.find hj, Nat.find_spec hj, fun j' hj' => Nat.find_min hj hj'⟩
  have hj7 : j ≤ 7 := by
    by_contra hlt
    push Not at hlt
    apply hjmin 7 hlt
    nlinarith
  have hd : ∃ d : ℕ, j * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1 ≤ 2 * n + 6 * d ^ 2 + 2 * j * d :=
    ⟨j * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1, by nlinarith⟩
  obtain ⟨d, hd1, hdmin⟩ : ∃ d : ℕ,
      j * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1 ≤ 2 * n + 6 * d ^ 2 + 2 * j * d ∧
      ∀ d' < d, ¬ j * (2 * k + 1) + 6 * k ^ 2 + 6 * k + 1 ≤ 2 * n + 6 * d' ^ 2 + 2 * j * d' :=
    ⟨Nat.find hd, Nat.find_spec hd, fun d' hd' => Nat.find_min hd hd'⟩
  have F4 : 1 ≤ (j : ℤ) → ((j : ℤ) - 1) * (2 * k + 1) + 6 * (k : ℤ) ^ 2 + 6 * k + 1 < 2 * n := by
    intro h
    have h' := hjmin (j - 1) (by omega)
    push Not at h'
    have e : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    have h'' : (((j - 1 : ℕ) : ℤ)) * (2 * k + 1) + 6 * (k : ℤ) ^ 2 + 6 * k + 1 < 2 * n := by
      exact_mod_cast h'
    rwa [e] at h''
  have F6 : 1 ≤ (d : ℤ) → 2 * (n : ℤ) + 6 * ((d : ℤ) - 1) ^ 2 + 2 * j * ((d : ℤ) - 1) <
      (j : ℤ) * (2 * k + 1) + 6 * (k : ℤ) ^ 2 + 6 * k + 1 := by
    intro h
    have h' := hdmin (d - 1) (by omega)
    push Not at h'
    have e : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have h'' : 2 * (n : ℤ) + 6 * (((d - 1 : ℕ) : ℤ)) ^ 2 + 2 * j * (((d - 1 : ℕ) : ℤ)) <
        (j : ℤ) * (2 * k + 1) + 6 * (k : ℤ) ^ 2 + 6 * k + 1 := by
      exact_mod_cast h'
    rwa [e] at h''
  have F1 : 3 * (2 * (k : ℤ) + 1) ^ 2 ≤ 4 * (n : ℤ) + 1 := by exact_mod_cast hk2
  obtain ⟨p, x, y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := params_arith k j d n
    (by exact_mod_cast hkbig) (by positivity) (by exact_mod_cast hj7) (by positivity)
    F1 (by exact_mod_cast hj1) F4 (by exact_mod_cast hd1) F6
  exact ⟨p, x, y, h1, h2, h3, h4, h5, h6, h7, k, d, by positivity, by positivity, h8, F1, h9⟩

/-! ## The lower bound -/

theorem rpow_quarter_facts (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) ∧ 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = n := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  refine ⟨Real.rpow_nonneg hn0 _, Real.one_le_rpow (by exact_mod_cast hn) (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
  norm_num

/-- **Upper bound for the best consecutive pair.** For `n ≥ 100000` some
`{a, a+1}` has weak order at most `√(3n) + 6 n^{1/4} + 15`. -/
theorem exists_consec_small_weak (n : ℕ) [NeZero n] (hn : 100000 ≤ n) :
    ∃ (a : ZMod n) (h : ℕ), IsWeakOrder ({a, a + 1} : Finset (ZMod n)) h ∧
      (h : ℝ) ≤ Real.sqrt (3 * n) + 6 * (n : ℝ) ^ ((1 : ℝ) / 4) + 15 := by
  obtain ⟨p, x, y, hp, hx0, hy0, hxl, hyh, hnid, hxy, K, D, hD0, hK0, hdiam, hK, hDb⟩ :=
    exists_params n hn
  set a : ZMod n := ((-(p + 1 + x + y) : ℤ) : ZMod n)
  set M : ℕ := (2 * p - 1 + y).toNat
  have hM : (M : ℤ) = 2 * p - 1 + y := Int.toNat_of_nonneg (by omega)
  have hcov : ∀ r, r ∈ upTo ({a, a + 1} : Finset (ZMod n)) M := by
    intro r
    obtain ⟨u, v, hb, hr⟩ := cover_consec n p x y hx0 hy0 hxl hyh hnid r
    rw [max_eq_right hxy] at hb
    rw [mem_upTo]
    refine ⟨u + v, by omega, (mem_kfold_consec a (u + v) r).2 ⟨v, by omega, hr⟩⟩
  obtain ⟨h, hh⟩ := exists_weakOrder ⟨M, hcov⟩
  refine ⟨a, h, hh, ?_⟩
  have hhM : h ≤ M := weakOrder_le hh hcov
  obtain ⟨hw0, hw1, hw4⟩ := rpow_quarter_facts n (by omega)
  set w := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hS : Real.sqrt (3 * n) ^ 2 = 3 * n := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ Real.sqrt (3 * n) := Real.sqrt_nonneg _
  set S := Real.sqrt (3 * n)
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hKR : 3 * (2 * (K : ℝ) + 1) ^ 2 ≤ 4 * n + 1 := by exact_mod_cast hK
  have hK0R : (0 : ℝ) ≤ K := by exact_mod_cast hK0
  have h6K : 6 * (K : ℝ) + 3 ≤ 2 * S + 1 := by nlinarith
  have hDw : (D : ℝ) - 1 ≤ w := by
    rcases (show D = 0 ∨ 0 < D by omega) with h0 | h0
    · rw [h0]; push_cast; linarith
    · have hb := hDb (by omega)
      have hbR : 6 * ((D : ℝ) - 1) ^ 2 < 2 * K + 1 := by exact_mod_cast hb
      have hD1 : (0 : ℝ) ≤ (D : ℝ) - 1 := by
        have : (1 : ℝ) ≤ D := by exact_mod_cast h0
        linarith
      have h4 : ((D : ℝ) - 1) ^ 4 ≤ w ^ 4 := by
        rw [hw4]
        have : 36 * (((D : ℝ) - 1) ^ 2) ^ 2 ≤ (2 * K + 1) ^ 2 := by nlinarith
        nlinarith
      exact (pow_le_pow_iff_left₀ hD1 hw0 (by norm_num)).1 h4
  have hdiamR : 2 * (2 * (p : ℝ) - 1 + y) ≤ 6 * K + 12 * D + 20 := by exact_mod_cast hdiam
  have hMR : (M : ℝ) = 2 * (p : ℝ) - 1 + y := by exact_mod_cast hM
  have hhR : (h : ℝ) ≤ M := by exact_mod_cast hhM
  linarith

/-- **Lower bound** (unconditional): `√(n/3) - 7 n^{1/4} ≤ g(ℤ/nℤ)` for `n ≥ 100000`. -/
theorem le_g (n : ℕ) (hn : 100000 ≤ n) :
    Real.sqrt ((n : ℝ) / 3) - 7 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ g (ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, h, hh, hhb⟩ := exists_consec_small_weak n hn
  have hst := consec_strong a (by omega)
  have h1 := weakOrder_pos hh (by omega)
  have hmem : ((n - 1 : ℕ) : ℝ) / h ∈ ratioSet (ZMod n) := ⟨_, _, _, hst, hh, rfl⟩
  have hle : ((n - 1 : ℕ) : ℝ) / h ≤ g (ZMod n) := le_csSup ratioSet_finite.bddAbove hmem
  obtain ⟨hq1, hq2⟩ := sqrt_facts n (by omega)
  obtain ⟨hw0, hw1, hw4⟩ := rpow_quarter_facts n (by omega)
  set q := Real.sqrt ((n : ℝ) / 3)
  set w := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hS : Real.sqrt (3 * n) = 3 * q := by
    rw [show (3 : ℝ) * n = (3 * q) ^ 2 by nlinarith]
    exact Real.sqrt_sq (by positivity)
  rw [hS] at hhb
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast] at hle
  refine le_trans ?_ hle
  rcases le_or_gt (q - 7 * w) 0 with hneg | hpos
  · have : 0 ≤ ((n : ℝ) - 1) / h := by
      apply div_nonneg _ (by linarith)
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    linarith
  · rw [le_div_iff₀ (by linarith)]
    have : (q - 7 * w) * h ≤ (q - 7 * w) * (3 * q + 6 * w + 15) :=
      mul_le_mul_of_nonneg_left hhb hpos.le
    nlinarith

/-- **Main theorem.** Assuming Kneser's theorem, for every `n ≥ 100000`,
`|g(ℤ/nℤ) - √(n/3)| ≤ 7 n^{1/4}`. -/
theorem g_asymptotic (hK : KneserHypothesis) (n : ℕ) (hn : 100000 ≤ n) :
    |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ 7 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have : NeZero n := ⟨by omega⟩
  have hup := g_le hK n (by omega)
  have hlow := le_g n hn
  obtain ⟨hw0, hw1, -⟩ := rpow_quarter_facts n (by omega)
  rw [abs_le]
  constructor <;> linarith

/-- **Main theorem, `O`-form.** Assuming Kneser's theorem,
`g(ℤ/nℤ) = √(n/3) + O(n^{1/4})`. -/
theorem g_isBigO (hK : KneserHypothesis) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4) :=
  ⟨7, 100000, g_asymptotic hK⟩

/-- **Lower bound for every two-point set**: a pair of weak order `h` in `ℤ/nℤ`
satisfies `√(3n) - 2 ≤ h` (Wong–Coppersmith). -/
theorem pair_weak_lower (n : ℕ) [NeZero n] (a b : ZMod n) (h : ℕ)
    (hh : IsWeakOrder ({a, b} : Finset (ZMod n)) h) : Real.sqrt (3 * n) - 2 ≤ h := by
  have hb := pair_weak_bound hh
  have hbR : 3 * (n : ℝ) ≤ ((h : ℝ) + 2) ^ 2 := by exact_mod_cast hb
  have : Real.sqrt (3 * n) ≤ (h : ℝ) + 2 := by
    rw [show (h : ℝ) + 2 = Real.sqrt (((h : ℝ) + 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hbR
  linarith


/-- **Two-point sets** (unconditional): a pair with finite orders has
`t / h ≤ √(n/3) + 1`. -/
theorem pair_ratio_le (n : ℕ) [NeZero n] (hn : 3 ≤ n) (a b : ZMod n) {t h : ℕ}
    (ht : IsStrongOrder ({a, b} : Finset (ZMod n)) t)
    (hh : IsWeakOrder ({a, b} : Finset (ZMod n)) h) :
    (t : ℝ) / h ≤ Real.sqrt ((n : ℝ) / 3) + 1 :=
  ratio_pair_le hn (pair_strong_le ht (by omega)) (pair_weak_bound hh) (weakOrder_pos hh (by omega))


end LeQiuOrderRatio

