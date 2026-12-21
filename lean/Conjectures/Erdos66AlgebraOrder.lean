module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraOrder.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraRadicals
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

/-!
Section 2. Coordinate bounds for integral orders. The kernel lower bound follows
by iterating the quadratic norm. No choice of a geometry-of-numbers constant is needed.
-/

@[expose] public section

namespace Erdos66.Radicals

def Box {R J : Type*} [AddCommGroup R] (e : R ≃+ (J → ℤ)) (x : R) (B : ℕ) : Prop :=
  ∀ j, |e x j| ≤ (B : ℤ)

namespace Box

variable {R J : Type*} [CommRing R] {e : R ≃+ (J → ℤ)} {x y : R} {B D : ℕ}

theorem mono (h : Box e x B) (hle : B ≤ D) : Box e x D :=
  fun j ↦ (h j).trans (Int.ofNat_le.mpr hle)

theorem add (h : Box e x B) (g : Box e y D) : Box e (x + y) (B + D) := by
  intro j
  rw [map_add, Pi.add_apply, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h j) (g j))

theorem neg (h : Box e x B) : Box e (-x) B := by
  intro j
  rw [map_neg, Pi.neg_apply, abs_neg]
  exact h j

theorem sub (h : Box e x B) (g : Box e y D) : Box e (x - y) (B + D) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem scale (h : Box e x B) (n : ℕ) : Box e (n * x) (n * B) := by
  intro j
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
    abs_of_nonneg (Int.natCast_nonneg n), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h j) (Int.natCast_nonneg _)

end Box

structure Model where
  R : Type
  J : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [cz : CharZero R]
  [ft : Fintype J]
  [ne : Nonempty J]
  e : R ≃+ (J → ℤ)
  C : ℕ
  hC : 1 ≤ C
  mul : ∀ {x y : R} {B D : ℕ}, Box e x B → Box e y D → Box e (x * y) (C * B * D)
  small : ∀ {p : ℕ} (φ : R →+* ZMod p) {x : R} {B : ℕ},
    Box e x B → φ x = 0 → (C * B) ^ Fintype.card J < p → x = 0

attribute [instance] Model.ring Model.dom Model.cz Model.ft Model.ne

namespace Model

def Splits (M : Model) (p : ℕ) : Prop :=
  ∃ ev : M.J → M.R →+* ZMod p,
    ∀ x : M.R, (∀ j, ev j x = 0) → ∀ b, (M.e x b : ZMod p) = 0

def integerCoords : ℤ ≃+ (Unit → ℤ) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem small_int {p : ℕ} {x : ℤ} (hx : |x| < (p : ℤ)) (hz : (x : ZMod p) = 0) :
    x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hz)
  rw [abs_lt] at hx
  omega

def integers : Model where
  R := ℤ
  J := Unit
  e := integerCoords
  C := 1
  hC := le_rfl
  mul := by
    intro x y B D hx hy j
    change |x * y| ≤ ((1 * B * D : ℕ) : ℤ)
    rw [abs_mul, one_mul, Nat.cast_mul]
    exact mul_le_mul (hx j) (hy j) (abs_nonneg _) (Int.natCast_nonneg _)
  small := by
    intro p φ x B hx hz hp
    simp only [one_mul, Fintype.card_unit, pow_one] at hp
    apply small_int (p := p) ((hx ()).trans_lt (Int.ofNat_lt.mpr hp))
    exact (eq_intCast φ x).symm.trans hz

theorem integers_split (p : ℕ) : integers.Splits p := by
  exact ⟨fun _ ↦ Int.castRingHom (ZMod p), fun _ h _ ↦ h ()⟩

variable (M : Model) (n : ℕ)

def quadCoords : Adjoin M.R n ≃+ (Bool × M.J → ℤ) where
  toFun x j := if j.1 then M.e x.im j.2 else M.e x.re j.2
  invFun f := ⟨M.e.symm (fun j ↦ f (false, j)), M.e.symm (fun j ↦ f (true, j))⟩
  left_inv x := by ext <;> simp
  right_inv f := by
    funext ⟨a, j⟩
    cases a <;> simp
  map_add' x y := by
    funext ⟨a, j⟩
    cases a <;> simp

theorem quad_box {x : Adjoin M.R n} {B : ℕ} :
    Box (M.quadCoords n) x B ↔ Box M.e x.re B ∧ Box M.e x.im B := by
  constructor
  · intro h
    exact ⟨fun j ↦ h (false, j), fun j ↦ h (true, j)⟩
  · rintro ⟨h, g⟩ ⟨a, j⟩
    cases a
    · exact h j
    · exact g j

def quadC : ℕ := (n + 2) * M.C

theorem quadC_le : M.C ≤ M.quadC n :=
  Nat.le_mul_of_pos_left _ (by omega : 0 < n + 2)

theorem quad_mul {x y : Adjoin M.R n} {B D : ℕ}
    (hx : Box (M.quadCoords n) x B) (hy : Box (M.quadCoords n) y D) :
    Box (M.quadCoords n) (x * y) (M.quadC n * B * D) := by
  obtain ⟨xr, xi⟩ := (M.quad_box n).mp hx
  obtain ⟨yr, yi⟩ := (M.quad_box n).mp hy
  rw [quad_box, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, zero_mul,
    add_zero, mul_assoc (n : M.R)]
  constructor
  · apply ((M.mul xr yr).add ((M.mul xi yi).scale n)).mono
    unfold quadC
    ring_nf
    omega
  · apply ((M.mul xr yi).add (M.mul xi yr)).mono
    unfold quadC
    ring_nf
    omega

theorem quad_small (hn : NoSquare M.R n) {p : ℕ} (φ : Adjoin M.R n →+* ZMod p)
    {x : Adjoin M.R n} {B : ℕ} (hx : Box (M.quadCoords n) x B)
    (hz : φ x = 0) (hp : (M.quadC n * B) ^ Fintype.card (Bool × M.J) < p) : x = 0 := by
  obtain ⟨xr, xi⟩ := (M.quad_box n).mp hx
  have hnorm : Box M.e x.norm (M.quadC n * B * B) := by
    rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero, mul_assoc (n : M.R)]
    apply ((M.mul xr xr).sub ((M.mul xi xi).scale n)).mono
    unfold quadC
    ring_nf
    omega
  apply (norm_eq_zero hn x).mp
  apply M.small (φ.comp (algebraMap M.R _)) hnorm
  · rw [RingHom.comp_apply, QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, hz, zero_mul]
  · rw [Fintype.card_prod, Fintype.card_bool, pow_mul] at hp
    refine lt_of_le_of_lt (Nat.pow_le_pow_left ?_ _) hp
    calc
      _ ≤ M.quadC n * (M.quadC n * B * B) := Nat.mul_le_mul_right _ (M.quadC_le n)
      _ = _ := by ring

def extend (hn : NoSquare M.R n) : Model where
  R := Adjoin M.R n
  J := Bool × M.J
  dom := domain hn
  e := M.quadCoords n
  C := M.quadC n
  hC := M.hC.trans (M.quadC_le n)
  mul := M.quad_mul n
  small := M.quad_small n hn

end Model

end Erdos66.Radicals
