import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Many matchings on the leaves of a binary tree without short cycles

The leaves of the binary tree of depth `h` are the numbers below `2 ^ h`, and the ancestor of `ℓ` at
height `j` is `ℓ / 2 ^ j`.  This file constructs many perfect matchings `F` on the leaves with an
algebraic certificate `RowSystem s h F` against short cycles.  The leaves are written as pairs of a
label and an element `g` of a finite `2`-group of `2 × 2` matrices over `ℤ/2^s`.  Changing the last
`s - 1` binary digits of a leaf multiplies `g` by a power of `[1, 2; 0, 1]`, and `F` multiplies `g`
by `[0, 1; 1, 0]`.  The label may be permuted arbitrarily by `F`, which gives the large number of
matchings.
-/

namespace SmallClassUniversal

open Matrix

/-- A perfect matching on the numbers below `2 ^ h`. -/
structure PerfMatching (h : ℕ) where
  /-- The partner of a leaf. -/
  f : ℕ → ℕ
  lt : ∀ l < 2 ^ h, f l < 2 ^ h
  invol : ∀ l < 2 ^ h, f (f l) = l
  ne : ∀ l < 2 ^ h, f l ≠ l

/-- For every leaf `l₀` there are rows `ρ l` over `ℤ/2^s` with `ρ l₀ = (0, 1)` that change in a
controlled way along the tree and along the matching. -/
def RowSystem (s h : ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ l₀ < 2 ^ h, ∃ ρ : ℕ → ZMod (2 ^ s) × ZMod (2 ^ s), ρ l₀ = (0, 1) ∧
    (∀ l < 2 ^ h, ∀ l' < 2 ^ h, l / 2 ^ (s - 1) = l' / 2 ^ (s - 1) →
      ρ l' = ((ρ l).1, (ρ l).2 + (2 * l' - 2 * l) * (ρ l).1)) ∧
    ∀ l < 2 ^ h, ρ (F l) = ((ρ l).2, (ρ l).1)

section Group

variable (s : ℕ)

/-- `2 × 2` matrices over `ℤ/2^s`. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod (2 ^ s))

/-- The matrix `[1, 2; 0, 1]`. -/
def uMat : (Mat s)ˣ where
  val := !![1, 2; 0, 1]
  inv := !![1, -2; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The matrix `[0, 1; 1, 0]`. -/
def jMat : (Mat s)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem jMat_mul_self : jMat s * jMat s = 1 := Units.ext (jMat s).mul_inv

theorem uMat_pow (n : ℕ) : ((uMat s ^ n : (Mat s)ˣ) : Mat s) = !![1, 2 * (n : ZMod (2 ^ s)); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [uMat]
    ring

theorem orderOf_uMat (n : ℕ) : orderOf (uMat (n + 1)) = 2 ^ n := by
  refine (orderOf_eq_iff (by positivity)).2 ⟨?_, fun m hm hm0 h => ?_⟩
  · apply Units.ext
    rw [uMat_pow]
    have : (2 * ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) = 0 := by
      have := ZMod.natCast_self (2 ^ (n + 1))
      rw [pow_succ] at this
      push_cast at this ⊢
      rw [mul_comm]; exact this
    rw [this]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have h1 := congrArg (fun g : (Mat (n + 1))ˣ => (g : Mat (n + 1)) 0 1) h
    rw [uMat_pow] at h1
    have h2 : ((2 * m : ℕ) : ZMod (2 ^ (n + 1))) = 0 := by push_cast; simpa using h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    rw [pow_succ] at this
    omega

/-- Reduction modulo `2`, for `s ≥ 1`. -/
def red (n : ℕ) : (Mat (n + 1))ˣ →* (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ :=
  Units.map (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)).mapMatrix.toMonoidHom

/-- The matrix `[0, 1; 1, 0]` modulo `2`. -/
def jBar : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by decide
  inv_val := by decide

theorem jBar_ne : jBar ≠ 1 := by
  intro h
  exact absurd (congrArg (fun g : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ => g.val 0 0) h) (by decide)

theorem jBar_sq : jBar * jBar = 1 := Units.ext jBar.mul_inv

theorem red_jMat (n : ℕ) : red n (jMat (n + 1)) = jBar := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [red, jMat, jBar]

theorem red_uMat (n : ℕ) : red n (uMat (n + 1)) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [red, uMat]
  exact (map_ofNat (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)) 2).trans
    (by decide : (2 : ZMod 2) = 0)

/-- The invertible matrices that reduce to `1` or `[0, 1; 1, 0]` modulo `2`. -/
def grp (n : ℕ) : Subgroup (Mat (n + 1))ˣ where
  carrier := {g | red n g = 1 ∨ red n g = jBar}
  one_mem' := Or.inl (map_one _)
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;> simp [ha, hb, jBar_sq]
  inv_mem' := by
    rintro a (ha | ha)
    · simp [ha]
    · right; simp only [map_inv, ha]; exact inv_eq_of_mul_eq_one_left jBar_sq

theorem exists_two_mul (n : ℕ) (g : (Mat (n + 1))ˣ) (h : red n g = 1) :
    ∃ X : Mat (n + 1), (g : Mat (n + 1)) = 1 + 2 * X := by
  have h1 : ∀ i j, ∃ x, (g : Mat (n + 1)) i j - (1 : Mat (n + 1)) i j = 2 * x := by
    intro i j
    have h2 := congrArg (fun g : (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ => g.val i j) h
    have h3 : ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)
        ((g : Mat (n + 1)) i j - (1 : Mat (n + 1)) i j) = 0 := by
      rw [map_sub]
      have h4 : ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)
          ((g : Mat (n + 1)) i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j := h2
      rw [h4]
      fin_cases i <;> fin_cases j <;> simp
    have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
    set y := (g : Mat (n + 1)) i j - (1 : Mat (n + 1)) i j
    have h5 : ((y.val : ℕ) : ZMod 2) = 0 := by
      rw [← h3, ZMod.castHom_apply, ZMod.cast_eq_val]
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h5
    refine ⟨c, ?_⟩
    rw [← ZMod.natCast_zmod_val y, hc]; push_cast; ring
  choose X hX using h1
  refine ⟨Matrix.of X, ?_⟩
  ext i j
  have := hX i j
  have h2 : (2 * Matrix.of X : Mat (n + 1)) i j = 2 * X i j := by
    rw [two_mul, two_mul]; rfl
  rw [Matrix.add_apply, h2, ← this]; ring

theorem one_add_two_mul_pow {A : Type*} [Ring A] (X : A) (k : ℕ) :
    ∃ Y : A, (1 + 2 * X) ^ 2 ^ k = 1 + 2 ^ (k + 1) * Y := by
  have h : ∃ Y : A, (1 + 2 * X) ^ 2 ^ k = 1 + (2 ^ (k + 1) : ℕ) • Y := by
    induction k with
    | zero => exact ⟨X, by simp [two_mul]⟩
    | succ k ih =>
      obtain ⟨Y, hY⟩ := ih
      refine ⟨Y + (2 ^ k : ℕ) • (Y * Y), ?_⟩
      rw [pow_succ 2 k, pow_mul, hY, sq, mul_add, add_mul, add_mul, mul_one, mul_one, one_mul,
        smul_mul_smul_comm,
        smul_add, smul_smul, ← pow_add, ← pow_add, show k + 1 + 1 + k = k + 1 + (k + 1) by omega,
        pow_succ 2 (k + 1), mul_two, add_smul]
      abel
  obtain ⟨Y, hY⟩ := h
  exact ⟨Y, by rw [hY, nsmul_eq_mul]; push_cast; rfl⟩

theorem isPGroup_grp (n : ℕ) : IsPGroup 2 (grp n) := by
  have hz : (2 : Mat (n + 1)) ^ (n + 1) = 0 := by
    have h1 : ((2 : ZMod (2 ^ (n + 1))) ^ (n + 1)) = 0 := by
      have := ZMod.natCast_self (2 ^ (n + 1)); push_cast at this; exact this
    have h2 := congrArg (algebraMap (ZMod (2 ^ (n + 1))) (Mat (n + 1))) h1
    rwa [map_pow, map_ofNat, map_zero] at h2
  rintro ⟨g, hg⟩
  refine ⟨n + 1, ?_⟩
  have hsq : red n (g * g) = 1 := by
    rcases hg with h | h <;> simp [h, jBar_sq]
  obtain ⟨X, hX⟩ := exists_two_mul n _ hsq
  obtain ⟨Y, hY⟩ := one_add_two_mul_pow X n
  apply Subtype.ext
  apply Units.ext
  have h3 : g ^ 2 ^ (n + 1) = (g * g) ^ 2 ^ n := by
    rw [← sq, ← pow_mul, ← pow_succ']
  change ((g ^ 2 ^ (n + 1) : (Mat (n + 1))ˣ) : Mat (n + 1)) = 1
  rw [h3, Units.val_pow_eq_pow_val, hX, hY, hz, zero_mul, add_zero]

theorem card_grp (n : ℕ) : ∃ κ, κ ≤ 4 * (n + 1) ∧ Nat.card (grp n) = 2 ^ κ := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  obtain ⟨κ, hκ⟩ := (IsPGroup.iff_card (p := 2)).1 (isPGroup_grp n)
  refine ⟨κ, ?_, hκ⟩
  have h1 : Nat.card (grp n) ≤ Nat.card (Mat (n + 1)) :=
    Nat.card_le_card_of_injective (fun g => ((g : (Mat (n + 1))ˣ) : Mat (n + 1)))
      (Units.val_injective.comp Subtype.val_injective)
  have h2 : Nat.card (Mat (n + 1)) = 2 ^ (4 * (n + 1)) := by
    have : Nat.card (Mat (n + 1)) = ((2 ^ (n + 1)) ^ 2) ^ 2 := by
      change Nat.card (Fin 2 → Fin 2 → ZMod (2 ^ (n + 1))) = _
      simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [this, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [hκ, h2] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

/-- Every element of the group is uniquely a chosen coset representative times a power of
`[1, 2; 0, 1]`. -/
theorem exists_reps (n : ℕ) (u : grp n) (hu : (u : (Mat (n + 1))ˣ) = uMat (n + 1)) :
    ∃ (T : Type) (_ : Finite T) (c : T → grp n),
      Function.Bijective fun x : T × Fin (2 ^ n) => c x.1 * u ^ (x.2 : ℕ) := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  have ho : orderOf u = 2 ^ n := by rw [← orderOf_uMat n, ← hu, Subgroup.orderOf_coe]
  refine ⟨grp n ⧸ Subgroup.zpowers u, inferInstance, Quotient.out, ?_, ?_⟩
  · rintro ⟨t, i⟩ ⟨t', i'⟩ h
    simp only at h
    have h1 : t = t' := by
      rw [← QuotientGroup.out_eq' t, ← QuotientGroup.out_eq' t', QuotientGroup.eq]
      refine ⟨(i : ℤ) - i', ?_⟩
      have h2 : t'.out = t.out * u ^ (i : ℕ) * (u ^ (i' : ℕ))⁻¹ := by rw [h]; group
      simp only [h2, zpow_sub, zpow_natCast]
      group
    subst h1
    have h3 := pow_injOn_Iio_orderOf (x := u) (by rw [ho]; exact i.2) (by rw [ho]; exact i'.2)
      (mul_left_cancel h)
    rw [Fin.ext h3]
  · intro g
    have h1 : (g : grp n ⧸ Subgroup.zpowers u).out⁻¹ * g ∈ Subgroup.zpowers u :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := (isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.2 h1
    obtain ⟨k, hk⟩ := h2
    refine ⟨⟨(g : grp n ⧸ Subgroup.zpowers u), ⟨k % 2 ^ n, Nat.mod_lt _ (by positivity)⟩⟩, ?_⟩
    simp only
    rw [← ho, pow_mod_orderOf, show u ^ k = _ from hk]
    group

/-- The second row of a matrix. -/
def row {n : ℕ} (g : grp n) : ZMod (2 ^ (n + 1)) × ZMod (2 ^ (n + 1)) :=
  (((g : (Mat (n + 1))ˣ) : Mat (n + 1)) 1 0, ((g : (Mat (n + 1))ˣ) : Mat (n + 1)) 1 1)

theorem row_mul_u {n : ℕ} (u : grp n) (hu : (u : (Mat (n + 1))ˣ) = uMat (n + 1)) (g : grp n)
    (i : ℕ) : row (g * u ^ i) = ((row g).1, (row g).2 + 2 * i * (row g).1) := by
  have h : (((g * u ^ i : grp n) : (Mat (n + 1))ˣ) : Mat (n + 1)) =
      ((g : (Mat (n + 1))ˣ) : Mat (n + 1)) * !![1, 2 * (i : ZMod (2 ^ (n + 1))); 0, 1] := by
    rw [← uMat_pow, ← hu]; simp
  unfold row
  rw [h]
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem row_mul_j {n : ℕ} (j : grp n) (hj : (j : (Mat (n + 1))ˣ) = jMat (n + 1)) (g : grp n) :
    row (g * j) = ((row g).2, (row g).1) := by
  have h : (((g * j : grp n) : (Mat (n + 1))ˣ) : Mat (n + 1)) =
      ((g : (Mat (n + 1))ˣ) : Mat (n + 1)) * !![0, 1; 1, 0] := by
    rw [Subgroup.coe_mul, hj]; rfl
  unfold row
  rw [h]
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem row_one (n : ℕ) : row (1 : grp n) = (0, 1) := by
  ext <;> simp [row]

end Group

open Nat in
/-- For `h = 10 (n + 1)` there are at least `((2 ^ a)!) ^ (2 ^ (κ - 1))` perfect matchings with a
row system modulo `2 ^ (n + 1)`, where `a + κ = h` and `a ≥ 6 (n + 1)`. -/
theorem exists_matchings (n : ℕ) :
    ∃ (P : Type) (_ : Finite P) (F : P → PerfMatching (10 * (n + 1))),
      (∀ p q, (∀ l < 2 ^ (10 * (n + 1)), (F p).f l = (F q).f l) → p = q) ∧
      (∀ p, RowSystem (n + 1) (10 * (n + 1)) (F p).f) ∧
      ∃ a κ, a + κ = 10 * (n + 1) ∧ 6 * (n + 1) ≤ a ∧ 1 ≤ κ ∧
        Nat.card P = (2 ^ a)! ^ 2 ^ (κ - 1) := by
  classical
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  obtain ⟨κ, hκ, hcard⟩ := card_grp n
  set h := 10 * (n + 1) with hh
  let u : grp n := ⟨uMat (n + 1), Or.inl (red_uMat n)⟩
  let j : grp n := ⟨jMat (n + 1), Or.inr (red_jMat n)⟩
  have hjj : j * j = 1 := Subtype.ext (jMat_mul_self _)
  obtain ⟨T, hT, c, hc⟩ := exists_reps n u rfl
  have := Fintype.ofFinite T
  have := Fintype.ofFinite (grp n)
  obtain ⟨a, ha⟩ : ∃ a, a + κ = h := ⟨h - κ, by omega⟩
  let r : grp n → Prop := fun g => red n g = 1
  have hrj : ∀ g, r (g * j) ↔ ¬ r g := by
    rintro ⟨g, hg⟩
    have h1 : red n (g * jMat (n + 1)) = red n g * jBar := by rw [map_mul, red_jMat]
    change red n (g * jMat (n + 1)) = 1 ↔ ¬ red n g = 1
    rw [h1]
    rcases hg with hg | hg <;> simp [hg, jBar_sq, jBar_ne]
  have hnj : ∀ g, ¬ r g → r (g * j) := fun g => (hrj g).2
  have hcT : 2 ^ κ = Fintype.card T * 2 ^ n := by
    rw [← hcard, ← Nat.card_congr (Equiv.ofBijective _ hc)]; simp
  -- the leaves are pairs of a label and a group element
  have hβ : Fintype.card (Fin (2 ^ a) × T) * 2 ^ n = 2 ^ h := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← hcT, ← pow_add, ha]
  let β : Fin (2 ^ a) × T ≃ Fin (Fintype.card (Fin (2 ^ a) × T)) := Fintype.equivFin _
  let E : Fin (2 ^ h) ≃ Fin (2 ^ a) × grp n :=
    (finCongr hβ.symm).trans (finProdFinEquiv.symm.trans ((β.symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.ofBijective _ hc)))))
  have hE : ∀ l : Fin (2 ^ h), ∀ l' : Fin (2 ^ h), (l : ℕ) / 2 ^ n = l' / 2 ^ n → ∃ C,
      (E l).2 = C * u ^ ((l : ℕ) % 2 ^ n) ∧ (E l').2 = C * u ^ ((l' : ℕ) % 2 ^ n) := by
    intro l l' hl
    refine ⟨c (β.symm (finProdFinEquiv.symm (finCongr hβ.symm l)).1).2, rfl, ?_⟩
    have : (finProdFinEquiv.symm (finCongr hβ.symm l)).1 =
        (finProdFinEquiv.symm (finCongr hβ.symm l')).1 := Fin.ext hl
    rw [this]; rfl
  let P : Type := {g : grp n // r g} → Equiv.Perm (Fin (2 ^ a))
  let ext : P → grp n → Equiv.Perm (Fin (2 ^ a)) := fun π g =>
    if hg : r g then π ⟨g, hg⟩ else (π ⟨g * j, hnj g hg⟩)⁻¹
  have hext : ∀ π g, ext π (g * j) = (ext π g)⁻¹ := by
    intro π g
    have hgg : g * j * j = g := by rw [mul_assoc, hjj, mul_one]
    by_cases hg : r g
    · have h1 : ¬ r (g * j) := fun h => (hrj g).1 h hg
      simp only [ext, hg, h1, dite_true, dite_false, hgg]
    · have h1 : r (g * j) := hnj g hg
      simp only [ext, hg, h1, dite_true, dite_false, inv_inv]
  let σ : P → Fin (2 ^ a) × grp n → Fin (2 ^ a) × grp n := fun π x => (ext π x.2 x.1, x.2 * j)
  have hσ : ∀ π x, σ π (σ π x) = x := by
    rintro π ⟨l, g⟩
    simp only [σ, hext, mul_assoc, hjj, mul_one]
    exact Prod.ext (Equiv.symm_apply_apply (ext π g) l) rfl
  have hσ' : ∀ π x, σ π x ≠ x := by
    rintro π ⟨l, g⟩ hx
    have h1 : g * j = g := congrArg Prod.snd hx
    have h2 := hrj g
    rw [h1] at h2
    tauto
  let F : P → PerfMatching h := fun π =>
    { f := fun l => if hl : l < 2 ^ h then (E.symm (σ π (E ⟨l, hl⟩)) : ℕ) else l
      lt := fun l hl => by simp only [hl, dite_true, Fin.is_lt]
      invol := fun l hl => by simp [hl, hσ]
      ne := fun l hl heq => by
        simp only [hl, dite_true] at heq
        have h1 : E.symm (σ π (E ⟨l, hl⟩)) = ⟨l, hl⟩ := Fin.ext heq
        rw [Equiv.symm_apply_eq] at h1
        exact hσ' _ _ h1 }
  have hκ1 : 1 ≤ κ := by
    by_contra h0
    obtain rfl : κ = 0 := by omega
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hcard
    have := hcard.1
    exact (hrj 1).1 (by rw [Subsingleton.elim (1 * j) 1]; exact map_one _) (map_one _)
  have hκ2 : 2 ^ κ = 2 * 2 ^ (κ - 1) := by rw [← pow_succ']; congr 1; omega
  refine ⟨P, inferInstance, F, ?_, ?_, a, κ, ha, by omega, hκ1, ?_⟩
  · intro π π' hπ
    have h1 : ∀ x, σ π x = σ π' x := by
      intro x
      have h2 := hπ (E.symm x) (E.symm x).2
      simp only [F, Fin.is_lt, dite_true, Fin.eta, Equiv.apply_symm_apply] at h2
      exact E.symm.injective (Fin.ext h2)
    funext g
    ext l
    have h2 := congrArg Prod.fst (h1 (l, g.1))
    simp only [σ, ext, g.2, dite_true] at h2
    exact congrArg Fin.val h2
  · intro π l₀ hl₀
    let g : ℕ → grp n := fun l => if hl : l < 2 ^ h then (E ⟨l, hl⟩).2 else 1
    refine ⟨fun l => row ((g l₀)⁻¹ * g l), ?_, ?_, ?_⟩
    · simp only [inv_mul_cancel, row_one]
    · intro l hl l' hl' hll
      rw [Nat.add_sub_cancel] at hll
      obtain ⟨C, h1, h2⟩ := hE ⟨l, hl⟩ ⟨l', hl'⟩ hll
      simp only [g, hl, hl', dite_true]
      rw [h1, h2, ← mul_assoc, ← mul_assoc, row_mul_u u rfl, row_mul_u u rfl]
      have h3 : (l : ZMod (2 ^ (n + 1))) = 2 ^ n * ((l / 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) +
          ((l % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
        exact_mod_cast congrArg (Nat.cast (R := ZMod (2 ^ (n + 1)))) (Nat.div_add_mod l (2 ^ n)).symm
      have h4 : (l' : ZMod (2 ^ (n + 1))) = 2 ^ n * ((l' / 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) +
          ((l' % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) := by
        exact_mod_cast congrArg (Nat.cast (R := ZMod (2 ^ (n + 1)))) (Nat.div_add_mod l' (2 ^ n)).symm
      rw [h3, h4, hll]
      ext
      · rfl
      · simp only; ring
    · intro l hl
      have h1 : g ((F π).f l) = g l * j := by
        have h2 := (F π).lt l hl
        simp only [g, h2, hl, dite_true]
        have h3 : (⟨(F π).f l, h2⟩ : Fin (2 ^ h)) = E.symm (σ π (E ⟨l, hl⟩)) := by
          apply Fin.ext; simp only [F, hl, dite_true]
        rw [h3, Equiv.apply_symm_apply]
      simp only [h1]
      rw [← mul_assoc, row_mul_j j rfl]
  · have h1 : Fintype.card {g // r g} + Fintype.card {g // ¬ r g} = 2 ^ κ := by
      rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have := Fintype.card_subtype_le r
      omega
    have h2 : Fintype.card {g // r g} = Fintype.card {g // ¬ r g} := by
      refine Fintype.card_congr ⟨fun g => ⟨g.1 * j, fun h => (hrj _).1 h g.2⟩,
        fun g => ⟨g.1 * j, hnj _ g.2⟩, fun g => Subtype.ext ?_, fun g => Subtype.ext ?_⟩ <;>
      simp only [mul_assoc, hjj, mul_one]
    have h3 : Fintype.card {g // r g} = 2 ^ (κ - 1) := by omega
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin, h3]

end SmallClassUniversal
