import Conjectures.CillerueloQuasiSidon.StageChangeOptAux
import Conjectures.CillerueloQuasiSidon.StagePlaneChange
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# The arithmetic of the change of plane with options

`gen_numerics_opt` collects the natural-number facts used by `exists_plane_generation_opt`: the
step bases `X = 2^h / D` and `Y` of the boundaries, the bound `64 U ≤ D D` and the square bound on
the progressions.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 8000000 in
lemma gen_numerics_opt {p a n P P' R Rd W h₀ N₀ : ℕ} (h : ℕ) (hh₀ : h = h₀ + W) (hW3 : 3 ≤ W)
    (hn : 2 ≤ n) (hp3 : 3 ≤ p) (hWn : 448 * n * n ≤ 2 ^ W) (hap : 46 * p ≤ a * n)
    (hRd16 : Rd ≤ 512 * R ^ 2)
    (hRdpos : 0 < Rd) (hPpos : 0 < P) (hPpos' : 0 < P') (hRpos : 0 < R)
    (hN₀ : ∀ N ≥ N₀, n ≤ #(filter Nat.Prime (Ioc N (4 * N))))
    (GN : (32 * a * (4 * n * P' * P * R)) * (N₀ + 1) ≤ h₀)
    (b1 : n ≤ #(filter Nat.Prime (Ioc (2 ^ h / (32 * a * (4 * n * P' * P * R))) (4 * (2 ^ h / (32 * a * (4 * n * P' * P * R))))))) :
    (32 * a * (4 * n * P' * P * R)) * (N₀ + 1) ≤ 2 ^ h₀ ∧ 2 ^ h / (32 * a * (4 * n * P' * P * R)) ≤ (2 ^ h₀ / (32 * a * n * P * R) * 2 ^ W / (2 * P')) ∧ (2 ^ h₀ / (32 * a * n * P * R) * 2 ^ W / (2 * P')) ≤ 4 * (2 ^ h / (32 * a * (4 * n * P' * P * R))) ∧
    n ≤ #(filter Nat.Prime (Ioc (2 ^ h₀ / (32 * a * n * P * R) * 2 ^ W / (2 * P')) (4 * (2 ^ h₀ / (32 * a * n * P * R) * 2 ^ W / (2 * P'))))) ∧ 4 * (2 ^ h₀ / (32 * a * n * P * R) * 2 ^ W / (2 * P')) < 2 ^ (h + W) / (32 * a * (4 * n * P' * P * R)) ∧
    16 * p ^ 2 * P' ^ 2 * (4 * P ^ 2) * Rd = (16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd) ∧ 0 < (16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd) ∧
    (32 * a * (4 * n * P' * P * R)) = 128 * a * n * P * P' * R ∧ (32 * a * (4 * n * P' * P * R)) = 128 * a * n * P' * P * R ∧ 64 * (16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd) ≤ (32 * a * (4 * n * P' * P * R)) * (32 * a * (4 * n * P' * P * R)) ∧
    64 * (16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd) * ((2 ^ h / (32 * a * (4 * n * P' * P * R))) * (2 ^ h / (32 * a * (4 * n * P' * P * R)))) ≤ 4 ^ h := by
  classical
  have hppos : 0 < a := opt_a_pos (by omega) hap
  have hnpos : 0 < n := by omega
  set E := 4 * n * P' * P * R with hEdef
  set D := 32 * a * E with hDdef
  have hE : 0 < E := by positivity
  have hD : 0 < D := by positivity
  -- the step base of the insertion
  set X := 2 ^ h / D with hXdef
  set E0 := 32 * a * n * P * R with hE0def
  set Y := 2 ^ h₀ / E0 * 2 ^ W / (2 * P') with hYdef
  have hE0 : 0 < E0 := by positivity
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with e | e
    · rw [e] at b1
      simp at b1
      omega
    · exact e
  have hDN : D * (N₀ + 1) ≤ 2 ^ h₀ := le_trans GN (Nat.lt_two_pow_self).le
  have hXN : N₀ ≤ X := (Nat.le_div_iff_mul_le hD).2 (by
    rw [mul_comm]
    have : 2 ^ h₀ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : D * N₀ ≤ D * (N₀ + 1) := Nat.mul_le_mul_left _ (by omega)
    omega)
  have hDsplit : D = E0 * (4 * P') := by rw [hDdef, hEdef, hE0def]; ring
  set X₀ := 2 ^ h₀ / E0 with hX₀
  set X' := 2 ^ h / E0 with hX'
  have hXX' : X = X' / (4 * P') := by
    rw [hXdef, hX', Nat.div_div_eq_div_mul, hDsplit]
  have hmul : X₀ * 2 ^ W ≤ X' := by
    rw [hX', hh₀]; exact X0_mul_le _ h₀ W hE0
  have hup' : X' < 2 ^ W * (X₀ + 1) := by
    obtain ⟨-, q⟩ := div_bounds (2 ^ h₀) E0 hE0
    rw [← hX₀] at q
    rw [hX', Nat.div_lt_iff_lt_mul hE0, hh₀, pow_add]
    calc 2 ^ h₀ * 2 ^ W < (X₀ + 1) * E0 * 2 ^ W :=
          Nat.mul_lt_mul_of_pos_right q (by positivity)
      _ = 2 ^ W * (X₀ + 1) * E0 := by ring
  have hXmul : X * (4 * P') ≤ X' := by rw [hXX']; exact Nat.div_mul_le_self _ _
  have hX₀pos : 0 < X₀ := by
    refine (Nat.le_div_iff_mul_le hE0).2 ?_
    have q1 : E0 ≤ D := by rw [hDsplit]; exact Nat.le_mul_of_pos_right _ (by omega)
    have q2 : D ≤ D * (N₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hYmul : Y * (2 * P') ≤ X₀ * 2 ^ W := Nat.div_mul_le_self _ _
  have hXY : X ≤ Y := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have q1 : 2 ^ W * (X₀ + 1) ≤ 2 * (X₀ * 2 ^ W) := by
      have : 2 ^ W * 1 ≤ 2 ^ W * X₀ := Nat.mul_le_mul_left _ hX₀pos
      have e : 2 * (X₀ * 2 ^ W) = 2 ^ W * X₀ + 2 ^ W * X₀ := by ring
      rw [e, mul_add]
      omega
    have e : X * (4 * P') = 2 * (X * (2 * P')) := by ring
    have q2 : X * (4 * P') < 2 * (X₀ * 2 ^ W) := lt_of_le_of_lt hXmul (lt_of_lt_of_le hup' q1)
    rw [e] at q2
    exact (Nat.lt_of_mul_lt_mul_left q2).le
  have hYX : Y ≤ 4 * X := by
    have q1 : X' < (X + 1) * (4 * P') := by
      rw [hXX']; exact (div_bounds X' (4 * P') (by positivity)).2
    have q2 : Y * (2 * P') < (2 * X + 2) * (2 * P') := by
      have e : (X + 1) * (4 * P') = (2 * X + 2) * (2 * P') := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right q2
    omega
  have hYprimes : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card := hN₀ Y (le_trans hXN hXY)
  have hgapY : 4 * Y < 2 ^ (h + W) / D := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    have hY1 : 1 ≤ Y := le_trans hXpos hXY
    have q1 : (4 * Y + 1) * D ≤ 5 * Y * D := Nat.mul_le_mul_right _ (by omega)
    have q2 : 5 * Y * D = 10 * (Y * (2 * P') * E0) := by rw [hDsplit]; ring
    have q3 : Y * (2 * P') * E0 ≤ 2 ^ h :=
      le_trans (Nat.mul_le_mul_right _ (le_trans hYmul hmul)) (Nat.div_mul_le_self _ _)
    have q4 : 10 ≤ 2 ^ W := by
      have : 10 ≤ 448 * n * n := by nlinarith
      omega
    have q5 : 10 * 2 ^ h ≤ 2 ^ (h + W) := by
      rw [pow_add, mul_comm (2 ^ h)]; exact Nat.mul_le_mul_right _ q4
    show (4 * Y + 1) * D ≤ 2 ^ (h + W)
    omega
  -- the boundary data of the two boundaries
  set U := 16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd with hUdef
  have hU' : 16 * p ^ 2 * P' ^ 2 * (4 * P ^ 2) * Rd = U := by rw [hUdef]; ring
  have hUpos : 0 < U := by rw [hUdef]; positivity
  have hDs' : D = 128 * a * n * P * P' * R := by rw [hDdef, hEdef]; ring
  have hDt' : D = 128 * a * n * P' * P * R := by rw [hDdef, hEdef]; ring
  have hDD : 64 * U ≤ D * D := by
    have e1 : 64 * U = 4096 * (P ^ 2 * P' ^ 2) * (p ^ 2 * Rd) := by rw [hUdef]; ring
    have e2 : D * D = 16384 * (P ^ 2 * P' ^ 2) * (a * n * R) ^ 2 := by
      rw [hDs']; ring
    have := opt_pq_le p a n Rd R hap hRd16
    rw [e1, e2]
    nlinarith [Nat.zero_le (P ^ 2 * P' ^ 2)]
  have hsq : ∀ h' : ℕ, (2 ^ h' / D) * D * ((2 ^ h' / D) * D) ≤ 4 ^ h' := by
    intro h'
    have h1 := Nat.div_mul_le_self (2 ^ h') D
    have h4 : (4 : ℕ) ^ h' = 2 ^ h' * 2 ^ h' := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul h1 h1
  have hsqU : ∀ h' : ℕ, 64 * U * ((2 ^ h' / D) * (2 ^ h' / D)) ≤ 4 ^ h' := by
    intro h'
    refine le_trans ?_ (hsq h')
    calc 64 * U * ((2 ^ h' / D) * (2 ^ h' / D)) ≤ D * D * ((2 ^ h' / D) * (2 ^ h' / D)) :=
          Nat.mul_le_mul_right _ hDD
      _ = _ := by ring
  have hsq0 : 64 * U * (X * X) ≤ 4 ^ h := hsqU h
  exact ⟨hDN, hXY, hYX, hYprimes, hgapY, hU', hUpos, hDs', hDt', hDD, hsq0⟩

end CillerueloQuasiSidon
