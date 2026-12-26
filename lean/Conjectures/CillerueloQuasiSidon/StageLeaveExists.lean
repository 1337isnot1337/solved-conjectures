import Conjectures.CillerueloQuasiSidon.StageLeaveStage
import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Mathlib.Tactic

/-!
# The stage after the stage with two labels from a plane

`SecPlane.leave`: for a plane `P, M, Z, d` with room for secondary labels (`SecPlane`), every large
level `h` and shifts at most `Y²` for `Y = ⌊2^h / (128 p P Q L)⌋` there is a stage `u` with the
layout `LeaveLayout` (`exists_leave_of_sec` applied to the stage of `exists_sec_stage` of the label
prime `L` with one secondary label), with steps the primes `stepFun n Y` and the accuracy of its
offsets towards the earlier class `[c₂, c₂ + n₂)`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem SecPlane.leave {P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {Hs Nd : ℕ} (hSec : SecPlane P M Z d W ε Hs Nd) (hHs : 1 ≤ Hs) (p : ℕ) [Fact p.Prime]
    (Q L K₃ n cu m0 c₂ n₂ : ℕ) [Fact Q.Prime] [Fact L.Prime] (dQ : ℕ → ℤ × ℤ)
    (hL3 : 3 ≤ L) (hn : 2 ≤ n) (hnL : n ≤ L) (hcuNd : cu + n ≤ Nd) (hcuL : cu + n ≤ L)
    (hLN : L ≤ Nd) (hK : L ≤ K₃ * n) (hmp : m0 + n ≤ p) (h2 : c₂ + n₂ ≤ Nd)
    (d2 : Disjoint (Set.Ico cu (cu + n)) (Set.Ico c₂ (c₂ + n₂))) (c₁ n₁ : ℕ) (h1 : c₁ + n₁ ≤ Nd)
    (d1 : Disjoint (Set.Ico cu (cu + n)) (Set.Ico c₁ (c₁ + n₁)))
    (d12 : Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)))
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * p * P * Q * L)) ^ 2) →
      ∃ u : Stage, LeaveLayout p P M d m0 cu Q L dQ u ∧
        u.h = h ∧ u.W = W ∧ u.n = n ∧ u.Z = Z ∧ u.ε = ε ∧
        u.X0 = 2 ^ h / (128 * p * P * Q * L) ∧
        u.step = stepFun n (2 ^ h / (128 * p * P * Q * L)) ∧ u.shift = shift ∧
        u.Cv = 256 * (K₃ : ℝ) ∧
        u.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
        u.frac = 1 / n + 1 / n + 1 / n + 2 * ε ∧
        OffFrom d c₂ n₂ n 1 u ∧ OffTo d cu c₁ n₁ n 1 τ ordOf u := by
  classical
  have hPp : P.Prime := Fact.out
  have hQ : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := by omega
  have hP0 : 0 < P := hPp.pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hLp : L.Prime := Fact.out
  obtain ⟨h₀, H'⟩ := hSec L hLp hL3 n cu K₃ hn hnL hcuNd hK c₁ n₁ c₂ n₂ h1 h2
    d1 d2
    d12 1 1 1 2 1 (fun _ => 0)
    le_rfl hHs le_rfl le_rfl le_rfl one_pos (by norm_num) (fun _ _ => by norm_num)
    (fun i hi j hj k hk l hl _ => by omega)
  obtain ⟨N₀, hN₀⟩ := many_primes n
  have hD : 0 < 128 * p * P * Q * L := by positivity
  refine ⟨max (max h₀ ((128 * p * P * Q * L) * N₀ + 1)) (128 * p * P * Q * L),
    fun h hh shift τ ordOf hsh => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨hh0, hh1⟩, hh2⟩ := hh
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hX1 : N₀ ≤ 2 ^ h / (128 * p * P * Q * L) := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    rw [mul_comm]; omega
  have hbig : 128 * p * P * Q * L ≤ 2 ^ h := le_trans hh2 h2h.le
  have hshE : ∀ i w, shift i w ≤ (2 ^ h / (32 * L * P * 1)) ^ 2 := by
    intro i w
    refine le_trans (hsh i w) (Nat.pow_le_pow_left (Nat.div_le_div_left ?_ (by positivity)) 2)
    calc 32 * L * P * 1 ≤ 32 * L * P * (4 * p * Q) := Nat.mul_le_mul_left _ (by
          have : 0 < p * Q := Nat.mul_pos hp0 hQ
          nlinarith)
      _ = 128 * p * P * Q * L := by ring
  obtain ⟨s, e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, -, -, -, e_U, e_X, e_rad, e_dir, e_lab,
    -, -, -, oo1, oo2, f_jL, f_jA, f_jS, -, -, f_ρ, -⟩ :=
    H' h hh0 shift τ ordOf hshE
  obtain ⟨u, ul, u_h, u_W, u_n, u_Z, u_ε, u_X, u_step, u_shift, u_Cv, -, -, -, u_Aq, u_frac,
    uo⟩ := exists_leave_of_sec s p P M Q L n cu m0 Nd K₃ d dQ e_T f_jL f_jA f_jS e_P e_M e_S e_n
    (by rw [e_U]) e_rad e_dir e_lab (by rw [f_ρ, e_W]) hcuL hmp hLN hn hK hdetQ
    (by rw [e_X, e_h, mul_one]) (by rw [e_h]; exact hbig)
    (by rw [e_h]; exact hN₀ _ hX1) shift (by rw [e_h]; exact hsh) c₂ n₂ oo2 c₁ n₁ τ ordOf oo1
  rw [e_h] at u_h u_X u_step u_Aq
  refine ⟨u, ul, u_h, by rw [u_W, e_W], u_n, by rw [u_Z, e_Z], by rw [u_ε, e_ε], u_X, u_step,
    u_shift, u_Cv, u_Aq, ?_, uo⟩
  rw [u_frac, e_ε]

end CillerueloQuasiSidon
