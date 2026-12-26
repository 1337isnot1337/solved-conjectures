import Conjectures.CillerueloQuasiSidon.StageLeaveOpt
import Conjectures.CillerueloQuasiSidon.StageLeaveExists
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# The stage after the stage with two labels, with options, from a plane

`SecPlane.leaveOpt`: `SecPlane.leave` followed by `LeaveLayout.optify` with the constant
`c = 512 K₃`, where `L ≤ K₃ n`; the volume constant is `2 c = 1024 K₃`.
-/

open Finset

namespace CillerueloQuasiSidon

lemma leaveOpt_arith (p P Q L n K₃ Rd R : ℕ) (hLK : 6 * L ≤ K₃ * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    10 * ((16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) * Rd) ≤
      (512 * K₃ * n * P * (p * Q * R)) ^ 2 := by
  have h1 : (6 * L) ^ 2 ≤ (K₃ * n) ^ 2 := Nat.pow_le_pow_left hLK 2
  have h2 : (K₃ * n) ^ 2 * Rd ≤ (K₃ * n) ^ 2 * (512 * R ^ 2) := Nat.mul_le_mul_left _ hRd16
  have h3 : (6 * L) ^ 2 * Rd ≤ (K₃ * n) ^ 2 * Rd := Nat.mul_le_mul_right _ h1
  have h4 : 36 * (L ^ 2 * Rd) ≤ 512 * ((K₃ * n) ^ 2 * R ^ 2) := by
    have e1 : (6 * L) ^ 2 * Rd = 36 * (L ^ 2 * Rd) := by ring
    have e2 : (K₃ * n) ^ 2 * (512 * R ^ 2) = 512 * ((K₃ * n) ^ 2 * R ^ 2) := by ring
    omega
  have e1 : 10 * ((16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) * Rd) =
      (p ^ 2 * P ^ 2 * Q ^ 2) * (2560 * (L ^ 2 * Rd)) := by ring
  have e2 : (512 * K₃ * n * P * (p * Q * R)) ^ 2 =
      (p ^ 2 * P ^ 2 * Q ^ 2) * (262144 * ((K₃ * n) ^ 2 * R ^ 2)) := by ring
  rw [e1, e2]
  refine Nat.mul_le_mul_left _ ?_
  omega

theorem SecPlane.leaveOpt {P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {Hs Nd : ℕ} (hSec : SecPlane P M Z d W ε Hs Nd) (hHs : 1 ≤ Hs) (p : ℕ) [Fact p.Prime]
    (Q L K₃ n cu m0 c₂ n₂ : ℕ) [Fact Q.Prime] [Fact L.Prime] (dQ : ℕ → ℤ × ℤ)
    (hL3 : 3 ≤ L) (hn : 2 ≤ n) (hnL : n ≤ L) (hcuNd : cu + n ≤ Nd) (hcuL : cu + n ≤ L)
    (hLN : L ≤ Nd) (hK : 6 * L ≤ K₃ * n) (hmp : m0 + n ≤ p) (h2 : c₂ + n₂ ≤ Nd)
    (d2 : Disjoint (Set.Ico cu (cu + n)) (Set.Ico c₂ (c₂ + n₂))) (c₁ n₁ : ℕ) (h1 : c₁ + n₁ ≤ Nd)
    (d1 : Disjoint (Set.Ico cu (cu + n)) (Set.Ico c₁ (c₁ + n₁)))
    (d12 : Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)))
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (hRd16 : Rd ≤ 512 * R ^ 2) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (512 * K₃ * n * P * (p * Q * R))) ^ 2) →
      ∃ u : Stage, LeaveLayoutOpt p P M d m0 cu Q L dQ q Rd lam k R A u ∧
        u.h = h ∧ u.W = W ∧ u.n = n ∧ u.Z = Z ∧ u.ε = ε ∧
        u.X0 = 2 ^ h / (512 * K₃ * n * P * (p * Q * R)) ∧
        u.step = stepFun n (2 ^ h / (512 * K₃ * n * P * (p * Q * R))) ∧ u.shift = shift ∧
        u.Cv = 2 * ((512 * K₃ : ℕ) : ℝ) ∧
        u.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        u.frac = 1 / n + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        OffFrom d c₂ n₂ n 1 u ∧ OffTo d cu c₁ n₁ n 1 τ ordOf u := by
  classical
  have hPp : P.Prime := Fact.out
  have hQ : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := by omega
  have hP0 : 0 < P := hPp.pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hK₃0 : 0 < K₃ := by
    rcases Nat.eq_zero_or_pos K₃ with e | e
    · rw [e, zero_mul] at hK; omega
    · exact e
  obtain ⟨g₀, hg₀⟩ := SecPlane.leave hSec hHs p Q L K₃ n cu m0 c₂ n₂ dQ hL3 hn hnL hcuNd hcuL hLN
    (by omega) hmp h2 d2 c₁ n₁ h1 d1 d12 hdetQ
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set V := 512 * K₃ * n * P * (p * Q * R) with hV
  have hVpos : 0 < V := by positivity
  refine ⟨g₀ + V * (N₀ + 1), fun h hh shift τ ordOf hsh => ?_⟩
  have hh0 : g₀ ≤ h := by omega
  have hh1 : V * (N₀ + 1) ≤ h := by omega
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hVA : 128 * p * P * Q * L ≤ V := by
    have e : V = 128 * p * P * Q * (4 * K₃ * n * R) := by rw [hV]; ring
    rw [e]
    refine Nat.mul_le_mul_left _ ?_
    calc L ≤ K₃ * n := by omega
      _ ≤ 4 * K₃ * n * R := by
        calc K₃ * n ≤ 4 * K₃ * n := Nat.mul_le_mul_right n (by omega)
          _ ≤ 4 * K₃ * n * R := Nat.le_mul_of_pos_right _ hRpos
  have hshift' : ∀ i w, shift i w ≤ (2 ^ h / (128 * p * P * Q * L)) ^ 2 := fun i w =>
    le_trans (hsh i w) (Nat.pow_le_pow_left (Nat.div_le_div_left hVA (by positivity)) 2)
  obtain ⟨u, ul, u_h, u_W, u_n, u_Z, u_ε, u_X, u_step, u_shift, u_Cv, u_Aq, u_frac, uo2, uo1⟩ :=
    hg₀ h hh0 shift τ ordOf hshift'
  have hDle : V ≤ 2 ^ h := by
    have : V ≤ V * (N₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (by omega) h2h.le
  have hXN : N₀ ≤ 2 ^ h / V := (Nat.le_div_iff_mul_le hVpos).2 (by
    rw [mul_comm]
    have : V * N₀ ≤ V * (N₀ + 1) := Nat.mul_le_mul_left _ (by omega)
    exact le_trans (by omega) h2h.le)
  have hp3 : 2 ≤ n := hn
  have hpr : u.n ≤ ((Ioc (2 ^ u.h / (512 * K₃ * u.n * P * (p * Q * R)))
      (4 * (2 ^ u.h / (512 * K₃ * u.n * P * (p * Q * R))))).filter Nat.Prime).card := by
    rw [u_n, u_h]; exact hN₀ _ hXN
  obtain ⟨w, wl, w_h, w_W, w_n, w_Z, w_ε, w_X, w_step, w_shift, w_Cv, w_frac, w_Aq, wo1, wo2⟩ :=
    ul.optify q Rd lam hlam R k hk hRpos hRq hRd A hco hAR hAq (512 * K₃) (by omega)
      (by rw [u_n, u_h]; exact hDle)
      (by rw [u_n, ul.hU]; exact leaveOpt_arith p P Q L n K₃ Rd R hK hRd16)
      (by
        rw [u_n, u_h, u_X]
        exact Nat.div_le_div_left hVA (by positivity))
      hpr shift (by rw [u_n, u_h]; exact hsh)
  simp only [u_n, u_h] at w_X w_step w_Aq
  rw [u_h] at w_h
  refine ⟨w, wl, w_h, by rw [w_W, u_W], by rw [w_n, u_n], by rw [w_Z, u_Z], by rw [w_ε, u_ε],
    w_X, w_step, w_shift, ?_, ?_, ?_, ?_, wo1 cu c₁ n₁ n 1 τ ordOf uo1⟩
  · rw [w_Cv]
  · rw [w_Aq, ul.hU]
  · rw [w_frac, u_frac, u_n]
  · exact wo2 c₂ n₂ n 1 uo2


end CillerueloQuasiSidon
