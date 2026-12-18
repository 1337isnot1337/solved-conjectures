module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraRatios.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraControl
public import Conjectures.Erdos66AlgebraFamilies
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.FieldSimp

/-!
Section 2. Clear denominators for a family of positive rational squared
multipliers. All size thresholds in this file depend only on that family.
-/

@[expose] public section

namespace Erdos66.Radicals

open Filter

variable {I : Type} {a b : I → ℕ} {M : Model} {p l k H : ℕ} {ι : Type}

def RatioBound (a b : I → ℕ) (k : ℕ) (C : ZMod p → ι) : Prop :=
  ∀ {J : Type} (T : Finset J) (f : J → I) (t z : ZMod p) (r : J → ZMod p),
    z ≠ 0 → C (t + z) = C (t - z) →
    (∀ i ∈ T, C (t + r i) = C (t - r i)) →
    (∀ i ∈ T, (b (f i) : ZMod p) * (r i) ^ 2 = (a (f i) : ZMod p) * z ^ 2) →
    (∀ i ∈ T, ∀ j ∈ T, a (f i) * b (f j) = a (f j) * b (f i) → i = j) →
    T.card < k

structure Coefficients (M : Model) (a b : I → ℕ) where
  A : I → M.R
  c : I → ℤ
  nc : ∀ i, c i ≠ 0
  sq : ∀ i, (A i) ^ 2 = ((a i * b i : ℕ) : M.R) * (c i : M.R) ^ 2

namespace Coefficients

def B (u : Coefficients M a b) (i : I) : M.R := (b i : M.R) * (u.c i : M.R)

def Regular (u : Coefficients M a b) (l : ℕ) : Prop :=
  (∀ i, (a i : ZMod l) ≠ 0) ∧ (∀ i, (b i : ZMod l) ≠ 0) ∧
    (∀ i, (u.c i : ZMod l) ≠ 0) ∧ ∀ i j, a i * b j < l

theorem regular [Fintype I] (u : Coefficients M a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : ∀ᶠ l : ℕ in atTop, u.Regular l := by
  have hn (n : ℕ) (h : 0 < n) : ∀ᶠ l : ℕ in atTop, (n : ZMod l) ≠ 0 := by
    filter_upwards [eventually_gt_atTop n] with l hl
    exact mt (ZMod.natCast_eq_zero_iff n l).mp (Nat.not_dvd_of_pos_of_lt h hl)
  have hc (i : I) : ∀ᶠ l : ℕ in atTop, (u.c i : ZMod l) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (u.c i).natAbs] with l hl
    exact mt (Model.small_int (by rw [abs_lt]; omega : |u.c i| < (l : ℤ))) (u.nc i)
  exact (eventually_all.mpr (fun i ↦ hn _ (ha i))).and
    ((eventually_all.mpr (fun i ↦ hn _ (hb i))).and
      ((eventually_all.mpr hc).and
        (eventually_all.mpr (fun i ↦ eventually_all.mpr (fun j ↦
          eventually_gt_atTop (a i * b j))))))

theorem bounded [Fintype I] (u : Coefficients M a b) :
    ∃ H : ℕ, ∀ i, Box M.e (u.A i) H ∧ Box M.e (u.B i) H := by
  have h (x : M.R) : ∀ᶠ H : ℕ in atTop, Box M.e x H := by
    unfold Box
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (M.e x j).natAbs] with H hH
    rw [abs_le]
    omega
  exact (eventually_all.mpr (fun i ↦ (h (u.A i)).and (h (u.B i)))).exists

variable (u : Coefficients M a b)

theorem map_A_sq (φ : M.R →+* ZMod p) (i : I) :
    (φ (u.A i)) ^ 2 = (a i : ZMod p) * b i * (u.c i : ZMod p) ^ 2 := by
  rw [← map_pow, u.sq, map_mul, map_natCast, Nat.cast_mul, map_pow, map_intCast]

theorem map_B (φ : M.R →+* ZMod p) (i : I) :
    φ (u.B i) = (b i : ZMod p) * (u.c i : ZMod p) := by
  rw [B, map_mul, map_natCast, map_intCast]

theorem scale_eq (φ : M.R →+* ZMod p) (i : I) {r z : ZMod p}
    (he : (b i : ZMod p) * r ^ 2 = a i * z ^ 2) :
    (φ (u.B i) * r) ^ 2 = (φ (u.A i) * z) ^ 2 := by
  rw [mul_pow, mul_pow (φ (u.A i)), u.map_A_sq, u.map_B]
  calc
    _ = (b i : ZMod p) * (u.c i : ZMod p) ^ 2 * (b i * r ^ 2) := by ring
    _ = _ := by rw [he]; ring

theorem units [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i : I) :
    ψ (u.A i) ≠ 0 ∧ ψ (u.B i) ≠ 0 := by
  obtain ⟨ha, hb, hc, _⟩ := hr
  constructor
  · intro h
    have h0 := u.map_A_sq ψ i
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h0
    exact mul_ne_zero (mul_ne_zero (ha i) (hb i)) (pow_ne_zero 2 (hc i)) h0.symm
  · rw [u.map_B]
    exact mul_ne_zero (hb i) (hc i)

theorem map_ratio [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i : I) :
    (ψ (u.A i) / ψ (u.B i)) ^ 2 = (a i : ZMod l) / b i := by
  rw [div_pow, u.map_A_sq, u.map_B]
  have hb := hr.2.1 i
  have hc := hr.2.2.1 i
  field_simp

theorem cross [Fact l.Prime] (hr : u.Regular l) (ψ : M.R →+* ZMod l) (i j : I)
    (he : (ψ (u.A i) / ψ (u.B i)) ^ 2 = (ψ (u.A j) / ψ (u.B j)) ^ 2) :
    a i * b j = a j * b i := by
  rw [u.map_ratio hr, u.map_ratio hr,
    div_eq_div_iff (hr.2.1 i) (hr.2.1 j), ← Nat.cast_mul, ← Nat.cast_mul] at he
  have hh := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (hr.2.2.2 i j), ZMod.val_natCast_of_lt (hr.2.2.2 j i)] at hh

theorem ratio_bound [Fact l.Prime] (hH : ∀ i, Box M.e (u.A i) H ∧ Box M.e (u.B i) H)
    (hr : u.Regular l) {φ : M.R →+* ZMod p} {C : ZMod p → ι}
    (hc : Model.Controls φ l H k C) : RatioBound a b k C := by
  intro J T f t z r hz hZ hR he hi
  apply hc T t z r (u.A ∘ f) (u.B ∘ f) hz hZ hR
  · exact fun i _ ↦ hH _
  · exact fun i h ↦ u.scale_eq φ _ (he i h)
  · intro ψ
    refine ⟨fun i _ ↦ u.units hr ψ _, ?_⟩
    intro i h j hj heq
    exact hi i h j hj (u.cross hr ψ _ _ heq)

end Coefficients

end Erdos66.Radicals
