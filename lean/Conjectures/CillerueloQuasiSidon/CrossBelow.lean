import Conjectures.CillerueloQuasiSidon.WordDecoding
import Mathlib.Tactic

/-!
# The word-scale bound of an ordinary boundary

`below_arith`: at a change of stage the old upper part `Aq w + a x + c_w` plus the new upper part
`b y + c'_{w'}` is below the new word scale `Bq`. This is the hypothesis `hbelow` of `cross_inj`
with `F₂ = 1` and no inserted digit. The numbers are those of `exists_stage`: `U Aq ≤ 2 · 4^h`,
`4^{h+W} ≤ U Bq`, `X1 D ≤ 2^{h+W}` and `64 U ≤ D²`.
-/

namespace CillerueloQuasiSidon

theorem below_arith_gen (U Aq Bq D h W X0 Xs X1 a w st x sh st' y sh' : ℕ) (hDD : 64 * U ≤ D * D)
    (hAq : U * Aq ≤ 2 * 4 ^ h) (hBq : 4 ^ (h + W) ≤ U * Bq) (hX1 : X1 * D ≤ 2 ^ (h + W))
    (hX0s : X0 ≤ Xs) (hX01 : Xs ≤ X1) (ha : a < W) (hw : 2 * w < 3 * 4 ^ a) (hst : st ≤ 4 * Xs) (hx : x < X0)
    (hsh : sh ≤ X0 * X0) (hst' : st' ≤ 4 * X1) (hy : y < X1) (hsh' : sh' ≤ X1 * X1) :
    Aq * w + st * x + sh + 0 + 1 * (st' * y + sh') < 1 * Bq := by
  have h4a : 4 * 4 ^ a ≤ 4 ^ W := by
    calc 4 * 4 ^ a = 4 ^ (a + 1) := by ring
      _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) ha
  have h8w : 8 * w < 3 * 4 ^ W := by omega
  set Z4 := 4 ^ (h + W) with hZ4
  have hZ4' : Z4 = 4 ^ h * 4 ^ W := by rw [hZ4, pow_add]
  have h1 : U * Aq * w * 8 < 6 * Z4 := by
    have h2 : U * Aq * w ≤ 2 * 4 ^ h * w := Nat.mul_le_mul_right _ hAq
    have h3 : 4 ^ h * (8 * w) < 4 ^ h * (3 * 4 ^ W) :=
      Nat.mul_lt_mul_of_pos_left h8w (by positivity)
    nlinarith
  have hX1sq : X1 * X1 * (64 * U) ≤ Z4 := by
    have : (X1 * D) * (X1 * D) ≤ 2 ^ (h + W) * 2 ^ (h + W) := Nat.mul_le_mul hX1 hX1
    have e : X1 * X1 * (64 * U) ≤ (X1 * D) * (X1 * D) := by
      calc X1 * X1 * (64 * U) ≤ X1 * X1 * (D * D) := Nat.mul_le_mul_left _ hDD
        _ = (X1 * D) * (X1 * D) := by ring
    have e2 : 2 ^ (h + W) * 2 ^ (h + W) = Z4 := by rw [hZ4, ← mul_pow]; norm_num
    rw [← e2]; exact le_trans e this
  have hE : st * x + sh + (st' * y + sh') ≤ 10 * (X1 * X1) := by
    have a1 : st * x ≤ 4 * (Xs * Xs) := by
      calc st * x ≤ (4 * Xs) * Xs := Nat.mul_le_mul hst (le_trans hx.le hX0s)
        _ = 4 * (Xs * Xs) := by ring
    have a2 : st' * y ≤ 4 * (X1 * X1) := by
      calc st' * y ≤ (4 * X1) * X1 := Nat.mul_le_mul hst' hy.le
        _ = 4 * (X1 * X1) := by ring
    have a3 : Xs * Xs ≤ X1 * X1 := Nat.mul_le_mul hX01 hX01
    have a4 : sh ≤ Xs * Xs := le_trans hsh (Nat.mul_le_mul hX0s hX0s)
    omega
  have hUE : 64 * (U * (st * x + sh + (st' * y + sh'))) ≤ 10 * Z4 := by
    calc 64 * (U * (st * x + sh + (st' * y + sh'))) ≤ 64 * (U * (10 * (X1 * X1))) := by
          gcongr
      _ = 10 * (X1 * X1 * (64 * U)) := by ring
      _ ≤ 10 * Z4 := Nat.mul_le_mul_left _ hX1sq
  have key : U * (Aq * w + st * x + sh + 0 + 1 * (st' * y + sh')) < U * (1 * Bq) := by
    have e : U * (Aq * w + st * x + sh + 0 + 1 * (st' * y + sh')) =
        U * Aq * w + U * (st * x + sh + (st' * y + sh')) := by ring
    rw [e]
    have : U * (1 * Bq) ≥ Z4 := by rw [one_mul]; exact hBq
    omega
  exact Nat.lt_of_mul_lt_mul_left key


theorem below_arith (U Aq Bq D h W X0 X1 a w st x sh st' y sh' : ℕ) (hDD : 64 * U ≤ D * D)
    (hAq : U * Aq ≤ 2 * 4 ^ h) (hBq : 4 ^ (h + W) ≤ U * Bq) (hX1 : X1 * D ≤ 2 ^ (h + W))
    (hX01 : X0 ≤ X1) (ha : a < W) (hw : 2 * w < 3 * 4 ^ a) (hst : st ≤ 4 * X0) (hx : x < X0)
    (hsh : sh ≤ X0 * X0) (hst' : st' ≤ 4 * X1) (hy : y < X1) (hsh' : sh' ≤ X1 * X1) :
    Aq * w + st * x + sh + 0 + 1 * (st' * y + sh') < 1 * Bq :=
  below_arith_gen U Aq Bq D h W X0 X0 X1 a w st x sh st' y sh' hDD hAq hBq hX1 le_rfl hX01 ha hw
    hst hx hsh hst' hy hsh'

end CillerueloQuasiSidon
