import Conjectures.CillerueloQuasiSidon.StageTwoLabelStage
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Mathlib.Tactic

/-!
# Stages with two labels from a plane with room for secondary labels

`SecPlane.twoLabel`: for a plane `P, M, Z, d` with room for secondary labels (`SecPlane`), every large
level `h`, shifts at most `Y²` for `Y = ⌊2^h / (128 p P Q L)⌋`, numbers `τ` and enumeration `ordOf`,
there is a stage `t` with the layout `TwoLabelLayout` (`exists_twoLabel_of_sec` applied to a stage of
`exists_sec_stage` with `RS = 4 L²`), with steps the primes `stepFun n Y`, the offsets of `τ`
towards a later class `[c₁, c₁ + n₁)` and the accuracy towards an earlier class `[c₂, c₂ + n₂)`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem SecPlane.twoLabel {P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {Hs Nd : ℕ} (hSec : SecPlane P M Z d W ε Hs Nd) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (Q L E K K' n S c' c₁ n₁ c₂ n₂ : ℕ) [Fact Q.Prime] [Fact L.Prime] (dQ : ℕ → ℤ × ℤ)
    (sd : ℕ → ℕ) (hn : 2 ≤ n) (hnp : n ≤ p) (hcNd : c' + n ≤ Nd) (hcp : c' + n ≤ p)
    (hK : p ≤ K * n) (h1 : c₁ + n₁ ≤ Nd) (h2 : c₂ + n₂ ≤ Nd)
    (d1 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₁ (c₁ + n₁)))
    (d2 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₂ (c₂ + n₂)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)))
    (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E) (hEK : E ≤ K' * S) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * Q)
    (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hsdlt : ∀ i < S, 2 * sd i < 4 * L ^ 2)
    (hsddec : ∀ i < S, ∀ j < S, ∀ k < S, ∀ l < S, sd i + sd j = sd k + sd l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * p * P * Q * L)) ^ 2) →
      ∃ t : Stage, TwoLabelLayout p P M d c' Q L (Stage.planeDigit Q dQ) sd t ∧
        t.h = h ∧ t.W = W ∧ t.n = n ∧ t.S = S ∧ t.Z = Z ∧ t.ε = ε ∧
        t.X0 = 2 ^ h / (128 * p * P * Q * E) ∧
        t.step = stepFun n (2 ^ h / (128 * p * P * Q * L)) ∧ t.shift = shift ∧
        t.Cv = 256 * (K : ℝ) * K' ∧
        t.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
        t.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε ∧
        OffTo d c' c₁ n₁ n S τ ordOf t ∧ OffFrom d c₂ n₂ n S t := by
  classical
  have hPp : P.Prime := Fact.out
  have hQ : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := (Fact.out : L.Prime).pos
  have hP0 : 0 < P := hPp.pos
  have hp0 : 0 < p := by omega
  have hE0 : 0 < E := by omega
  obtain ⟨h₀, H'⟩ := hSec p hp hp3 n c' K hn hnp hcNd hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 S E K' 2
    (4 * L ^ 2) sd hS1 hSH hSE hEK le_rfl (by positivity) hRS hsdlt hsddec
  obtain ⟨N₀, hN₀⟩ := many_primes n
  have hD : 0 < 128 * p * P * Q * L := by positivity
  have hDE : 0 < 128 * p * P * Q * E := by positivity
  refine ⟨max (max h₀ ((128 * p * P * Q * L) * N₀ + 1)) (128 * p * P * Q * E),
    fun h hh shift τ ordOf hsh => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨hh0, hh1⟩, hh2⟩ := hh
  have h2h : h < 2 ^ h := Nat.lt_two_pow_self
  have hX1 : N₀ ≤ 2 ^ h / (128 * p * P * Q * L) := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    rw [mul_comm]; omega
  have hbig : 128 * p * P * Q * E ≤ 2 ^ h := le_trans hh2 h2h.le
  have hshE : ∀ i w, shift i w ≤ (2 ^ h / (32 * p * P * E)) ^ 2 := by
    intro i w
    refine le_trans (hsh i w) (Nat.pow_le_pow_left (Nat.div_le_div_left ?_ (by positivity)) 2)
    calc 32 * p * P * E ≤ 32 * p * P * (4 * L * Q) := Nat.mul_le_mul_left _ hEQ
      _ = 128 * p * P * Q * L := by ring
  obtain ⟨s, e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, -, -, -, e_U, e_X, e_rad, e_dir, e_lab,
    -, -, -, oo1, oo2, f_jL, f_jA, f_jS, f_sec, -, f_ρ, -⟩ := H' h hh0 shift τ ordOf hshE
  obtain ⟨t, tl, t_h, t_W, t_n, t_S, t_Z, t_ε, t_X, t_step, t_shift, t_Cv, -, -, -, -, -, t_Aq,
    t_frac, to1, to2⟩ :=
    exists_twoLabel_of_sec s p P M Q L E K K' n S c' d dQ sd e_T f_jL f_jA f_jS e_P e_M e_S e_n
      e_U e_rad e_dir e_lab (fun σ => by rw [f_sec]) (by rw [f_ρ, e_W]) hp3 hnp hcp hK hdetQ hSE
      hEK hLE (by rw [e_X, e_h]) (by rw [e_h]; exact hbig)
      (by rw [e_h]; exact hN₀ _ hX1) shift (by rw [e_h]; exact hsh) c₁ n₁ c₂ n₂ τ ordOf oo1 oo2
  rw [e_h] at t_h t_X t_step t_Aq
  refine ⟨t, tl, t_h, by rw [t_W, e_W], t_n, t_S, by rw [t_Z, e_Z], by rw [t_ε, e_ε], t_X,
    t_step, t_shift, t_Cv, t_Aq, ?_, to1, to2⟩
  rw [t_frac, e_ε]

end CillerueloQuasiSidon
