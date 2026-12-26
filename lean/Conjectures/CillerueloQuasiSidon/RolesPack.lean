import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

/-!
# Packing a finite group into one cyclic group with guard digits (roles.md)

roles.md lists the cyclic factors of all coordinates, represents them by mixed-radix digits and
puts a guard digit of radix `G` immediately below every listed digit. The first role has
arbitrary guard digits and the second role zero guards; roles.md discards the pairs where a
guard of the first role equals `G - 1`. Here the first role simply never uses the guard value
`G - 1`, which gives the same count. Then no carry can leave a guard, and the integer sum of the
two packed numbers modulo the product `M` of all radices gives every listed sum in its own
cyclic group.

`Pack C G D` records such a packing of a finite additive group `C` with `D` listed digits:
the first role writes `eX x γ` (with `γ` the guard digits), the second role `eY y`, and
`dec ((eX x γ + eY y + c) % M) = x + y` for an incoming carry `c ≤ 1`. The count identity
`M (G-1)^D = G^D |C| |Γ|` records that only the guard value `G - 1` is lost.

Packings are built for `ZMod r` (`Pack.cyclic`), products (`Pack.prod`), additive
equivalences (`Pack.congr`) and finite powers (`Pack.pi`, `Pack.fintypePi`).
`Pack.M_le` gives `M ≤ 2 |C| |Γ|` when `G ≥ 2 D`.
-/

namespace CillerueloQuasiSidon

/-- A packing of the finite additive group `C` into `ℤ/M` with `D` listed digits and guard
radix `G`. -/
structure Pack (C : Type*) [AddCommGroup C] [Fintype C] (G D : ℕ) where
  /-- The modulus, the product of all radices. -/
  M : ℕ
  /-- The guard digits of the first role. -/
  Γ : Type
  [instFintype : Fintype Γ]
  hΓ : 0 < Fintype.card Γ
  /-- Packed value of the first role. -/
  eX : C → Γ → ℕ
  /-- Packed value of the second role. -/
  eY : C → ℕ
  hX : ∀ x γ, eX x γ < M
  hY : ∀ y, eY y < M
  /-- Reading the listed sums. -/
  dec : ℕ → C
  hdec : ∀ x γ y c, c ≤ 1 → dec ((eX x γ + eY y + c) % M) = x + y
  injX : ∀ x γ x' γ', eX x γ = eX x' γ' → x = x' ∧ γ = γ'
  injY : ∀ y y', eY y = eY y' → y = y'
  hcard : M * (G - 1) ^ D = G ^ D * Fintype.card C * Fintype.card Γ

attribute [instance] Pack.instFintype

namespace Pack

variable {G : ℕ}

/-- One cyclic factor with its guard digit below it. -/
def cyclic (r : ℕ) [NeZero r] (hG : 2 ≤ G) : Pack (ZMod r) G 1 where
  M := G * r
  Γ := Fin (G - 1)
  hΓ := by simp; omega
  eX x γ := γ.val + G * x.val
  eY y := G * y.val
  hX x γ := by
    have h1 := γ.isLt; have h2 := ZMod.val_lt x
    calc γ.val + G * x.val < G + G * x.val := by omega
      _ = G * (x.val + 1) := by ring
      _ ≤ G * r := Nat.mul_le_mul_left _ h2
  hY y := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) (by omega)
  dec n := ((n / G : ℕ) : ZMod r)
  hdec x γ y c hc := by
    have hγ := γ.isLt
    have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    set s := x.val + y.val
    have hs : γ.val + G * x.val + G * y.val + c =
        (γ.val + c + G * (s % r)) + G * r * (s / r) := by
      have := Nat.mod_add_div s r
      simp only [s] at this ⊢
      nlinarith [this]
    have hlt : γ.val + c + G * (s % r) < G * r := by
      have := Nat.mod_lt s hr
      calc γ.val + c + G * (s % r) < G + G * (s % r) := by omega
        _ = G * (s % r + 1) := by ring
        _ ≤ G * r := Nat.mul_le_mul_left _ this
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (γ.val + c + G * (s % r)) / G = s % r := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv]
    simp only [s]
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  injX x γ x' γ' h := by
    have hγ := γ.isLt; have hγ' := γ'.isLt
    have h1 : γ.val = γ'.val := by
      have := congrArg (· % G) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show γ.val < G by omega),
        Nat.mod_eq_of_lt (show γ'.val < G by omega)] at this
      exact this
    have h2 : x.val = x'.val := by
      have := congrArg (· / G) h
      simp only [Nat.add_mul_div_left _ _ (show 0 < G by omega),
        Nat.div_eq_of_lt (show γ.val < G by omega),
        Nat.div_eq_of_lt (show γ'.val < G by omega), zero_add] at this
      exact this
    exact ⟨ZMod.val_injective _ h2, Fin.ext h1⟩
  injY y y' h := ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by omega) h)
  hcard := by simp [ZMod.card]

/-- Two packings side by side. -/
def prod {C₁ C₂ : Type*} [AddCommGroup C₁] [Fintype C₁] [AddCommGroup C₂] [Fintype C₂]
    {D₁ D₂ : ℕ} (P₁ : Pack C₁ G D₁) (P₂ : Pack C₂ G D₂) : Pack (C₁ × C₂) G (D₁ + D₂) where
  M := P₁.M * P₂.M
  Γ := P₁.Γ × P₂.Γ
  hΓ := by rw [Fintype.card_prod]; exact Nat.mul_pos P₁.hΓ P₂.hΓ
  eX x γ := P₁.eX x.1 γ.1 + P₁.M * P₂.eX x.2 γ.2
  eY y := P₁.eY y.1 + P₁.M * P₂.eY y.2
  hX x γ := by
    have h1 := P₁.hX x.1 γ.1; have h2 := P₂.hX x.2 γ.2
    calc P₁.eX x.1 γ.1 + P₁.M * P₂.eX x.2 γ.2 < P₁.M + P₁.M * P₂.eX x.2 γ.2 := by omega
      _ = P₁.M * (P₂.eX x.2 γ.2 + 1) := by ring
      _ ≤ P₁.M * P₂.M := Nat.mul_le_mul_left _ h2
  hY y := by
    have h1 := P₁.hY y.1; have h2 := P₂.hY y.2
    calc P₁.eY y.1 + P₁.M * P₂.eY y.2 < P₁.M + P₁.M * P₂.eY y.2 := by omega
      _ = P₁.M * (P₂.eY y.2 + 1) := by ring
      _ ≤ P₁.M * P₂.M := Nat.mul_le_mul_left _ h2
  dec n := (P₁.dec (n % P₁.M), P₂.dec (n / P₁.M))
  hdec x γ y c hc := by
    have h1 := P₁.hX x.1 γ.1; have h1' := P₁.hY y.1
    have hM : 0 < P₁.M := by omega
    set S := P₁.eX x.1 γ.1 + P₁.eY y.1 + c
    have hS : S / P₁.M ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hM]; omega
    have hn : P₁.eX x.1 γ.1 + P₁.M * P₂.eX x.2 γ.2 + (P₁.eY y.1 + P₁.M * P₂.eY y.2) + c =
        S + P₁.M * (P₂.eX x.2 γ.2 + P₂.eY y.2) := by simp only [S]; ring
    rw [hn]
    ext
    · simp only
      rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]
      exact P₁.hdec _ _ _ _ hc
    · simp only
      rw [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hM,
        show S / P₁.M + (P₂.eX x.2 γ.2 + P₂.eY y.2) =
          P₂.eX x.2 γ.2 + P₂.eY y.2 + S / P₁.M by ring]
      exact P₂.hdec _ _ _ _ hS
  injX x γ x' γ' h := by
    have h1 := P₁.hX x.1 γ.1; have h1' := P₁.hX x'.1 γ'.1
    have hM : 0 < P₁.M := by omega
    have e1 : P₁.eX x.1 γ.1 = P₁.eX x'.1 γ'.1 := by
      have := congrArg (· % P₁.M) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] using this
    have e2 : P₂.eX x.2 γ.2 = P₂.eX x'.2 γ'.2 := by
      have := congrArg (· / P₁.M) h
      simpa [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1'] using this
    obtain ⟨a1, b1⟩ := P₁.injX _ _ _ _ e1
    obtain ⟨a2, b2⟩ := P₂.injX _ _ _ _ e2
    exact ⟨Prod.ext a1 a2, Prod.ext b1 b2⟩
  injY y y' h := by
    have h1 := P₁.hY y.1; have h1' := P₁.hY y'.1
    have hM : 0 < P₁.M := by omega
    have e1 : P₁.eY y.1 = P₁.eY y'.1 := by
      have := congrArg (· % P₁.M) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] using this
    have e2 : P₂.eY y.2 = P₂.eY y'.2 := by
      have := congrArg (· / P₁.M) h
      simpa [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1'] using this
    exact Prod.ext (P₁.injY _ _ e1) (P₂.injY _ _ e2)
  hcard := by
    rw [Fintype.card_prod, Fintype.card_prod, pow_add, pow_add]
    have h1 := P₁.hcard; have h2 := P₂.hcard
    calc P₁.M * P₂.M * ((G - 1) ^ D₁ * (G - 1) ^ D₂)
        = (P₁.M * (G - 1) ^ D₁) * (P₂.M * (G - 1) ^ D₂) := by ring
      _ = _ := by rw [h1, h2]; ring

/-- Transport of a packing along an additive equivalence. -/
def congr {C C' : Type*} [AddCommGroup C] [Fintype C] [AddCommGroup C'] [Fintype C'] {D : ℕ}
    (e : C ≃+ C') (P : Pack C G D) : Pack C' G D where
  M := P.M
  Γ := P.Γ
  hΓ := P.hΓ
  eX x γ := P.eX (e.symm x) γ
  eY y := P.eY (e.symm y)
  hX x γ := P.hX _ _
  hY y := P.hY _
  dec n := e (P.dec n)
  hdec x γ y c hc := by rw [P.hdec _ _ _ _ hc, map_add, e.apply_symm_apply, e.apply_symm_apply]
  injX x γ x' γ' h := by
    obtain ⟨h1, h2⟩ := P.injX _ _ _ _ h
    exact ⟨e.symm.injective h1, h2⟩
  injY y y' h := e.symm.injective (P.injY _ _ h)
  hcard := by rw [P.hcard, Fintype.card_congr e.toEquiv]

/-- The trivial packing of a one-point group. -/
def unique (C : Type*) [AddCommGroup C] [Fintype C] [Subsingleton C] (hC : Fintype.card C = 1) :
    Pack C G 0 where
  M := 1
  Γ := Unit
  hΓ := by simp
  eX _ _ := 0
  eY _ := 0
  hX _ _ := Nat.one_pos
  hY _ := Nat.one_pos
  dec _ := 0
  hdec _ _ _ _ _ := Subsingleton.elim _ _
  injX _ _ _ _ _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  injY _ _ _ := Subsingleton.elim _ _
  hcard := by simp [hC]

/-- Splitting off the first coordinate of a tuple, as an additive equivalence. -/
def consAddEquiv (C : Type*) [AddCommGroup C] (n : ℕ) : (Fin (n + 1) → C) ≃+ C × (Fin n → C) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp
  map_add' f g := rfl

/-- A packing of all tuples of length `n`. -/
def pi {C : Type*} [AddCommGroup C] [Fintype C] {D : ℕ} (P : Pack C G D) :
    (n : ℕ) → Pack (Fin n → C) G (n * D)
  | 0 => (unique (Fin 0 → C) (by simp)).congr (AddEquiv.refl _) |> fun Q =>
      by rw [zero_mul]; exact Q
  | n + 1 => (show D + n * D = (n + 1) * D by ring) ▸
      ((P.prod (pi P n)).congr (consAddEquiv C n).symm)

/-- A packing of all functions on a finite type. -/
noncomputable def fintypePi {ι C : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup C]
    [Fintype C] {D : ℕ} (P : Pack C G D) : Pack (ι → C) G (Fintype.card ι * D) :=
  (P.pi (Fintype.card ι)).congr
    (LinearEquiv.funCongrLeft ℕ C (Fintype.equivFin ι)).toAddEquiv

/-- The modulus is at most twice the number of available pairs when `G ≥ 2 D`. -/
theorem M_le {C : Type*} [AddCommGroup C] [Fintype C] {D : ℕ} (P : Pack C G D)
    (hG : 2 * D ≤ G) (hG2 : 2 ≤ G) : P.M ≤ 2 * (Fintype.card C * Fintype.card P.Γ) := by
  have key : G ^ D ≤ 2 * (G - 1) ^ D := by
    have hG0 : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -1 / G by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hG0]; norm_cast; omega) D
    have h1 : (1 : ℝ) + -1 / G = ((G - 1 : ℕ) : ℝ) / G := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [h1, div_pow] at hb
    have h2 : (1 : ℝ) / 2 ≤ 1 + D * (-1 / G) := by
      have hDG : (D : ℝ) / G ≤ 1 / 2 := by
        rw [div_le_iff₀ hG0]
        have : (2 * D : ℝ) ≤ G := by exact_mod_cast hG
        linarith
      have : (D : ℝ) * (-1 / G) = -(D / G) := by ring
      linarith
    have h3 := h2.trans hb
    rw [le_div_iff₀ (pow_pos hG0 D)] at h3
    have : ((G ^ D : ℕ) : ℝ) ≤ ((2 * (G - 1) ^ D : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hc := P.hcard
  have hpos : 0 < (G - 1) ^ D := pow_pos (by omega) D
  have : P.M * (G - 1) ^ D ≤ 2 * (Fintype.card C * Fintype.card P.Γ) * (G - 1) ^ D := by
    rw [hc]
    calc G ^ D * Fintype.card C * Fintype.card P.Γ
        = G ^ D * (Fintype.card C * Fintype.card P.Γ) := by ring
      _ ≤ 2 * (G - 1) ^ D * (Fintype.card C * Fintype.card P.Γ) :=
        Nat.mul_le_mul_right _ key
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- The packed values of the first role are at least `|C| |Γ| ≤ M`. -/
theorem card_le_M {C : Type*} [AddCommGroup C] [Fintype C] {D : ℕ} (P : Pack C G D)
    (hG : 1 ≤ G) : Fintype.card C * Fintype.card P.Γ ≤ P.M := by
  have hc := P.hcard
  have hle : (G - 1) ^ D ≤ G ^ D := Nat.pow_le_pow_left (by omega) D
  have hpos : 0 < G ^ D := pow_pos (by omega) D
  have : G ^ D * (Fintype.card C * Fintype.card P.Γ) ≤ G ^ D * P.M := by
    calc G ^ D * (Fintype.card C * Fintype.card P.Γ) = P.M * (G - 1) ^ D := by rw [hc]; ring
      _ ≤ P.M * G ^ D := Nat.mul_le_mul_left _ hle
      _ = G ^ D * P.M := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

end Pack

end CillerueloQuasiSidon
