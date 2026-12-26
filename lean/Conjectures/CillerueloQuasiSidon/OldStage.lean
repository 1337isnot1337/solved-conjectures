import Conjectures.CillerueloQuasiSidon.OldStageArith
import Conjectures.CillerueloQuasiSidon.PackedLayout
import Mathlib.Tactic

/-!
# The old stage of a consolidation

`exists_old_stage`: to a stage `s0` of the layout of `exists_sec_stage` with `S = 1` and radices
`4 p²`, `4 P²`, `1` it appends three positions `3, 4, 5` with `Stage.appendOptionsAssignedAuto` and
twice `Stage.appendSlopesAuto`: an options position of radix `2 q` with `R` choices, the digit of
label `i` being `optDigit q λ (A (i % k)) x`, and two line positions of radices `4 L₂²`, `4 L₃²`
with the slopes `t₂ (i % k)`, `t₃ (i % k)`. The label `i` so carries the triple of number
`i % k`. The progression data are those of one constant `cA = 200000 K`; the last append takes
the shifts, so that they can be chosen for the next boundary. The offsets, directions, labels and
the other data of `s0` are unchanged.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 4000000 in
/-- **The old stage of a consolidation.** See the module docstring. -/
theorem exists_old_stage (s0 : Stage) (p P h n K cA N₀ : ℕ) (hp : p.Prime) (hn : 2 ≤ n)
    (hK : p ≤ K * n) (hKpos : 0 < K) (hcA : cA = 200000 * K)
    (hN₀ : ∀ N, N₀ ≤ N → n ≤ ((Ioc N (4 * N)).filter Nat.Prime).card)
    (s_h : s0.h = h) (s_n : s0.n = n) (s_S : s0.S = 1) (s_T : s0.T = 3) (s_P : s0.P = P)
    (s_b : ∀ k, s0.b k = 1) (s_U : s0.U₂ = 16 * p ^ 2 * P ^ 2)
    (s_X : s0.X0 = 2 ^ h / (32 * p * P * 1)) (s_rad : s0.rad = secRad p P 2 1)
    (q : ℕ) [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hqR : q ≤ 2000000 * R ^ 2) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (L₂ L₃ : ℕ) [Fact L₂.Prime] [Fact L₃.Prime] (t₂ t₃ : ℕ → ℕ) (ht₂ : ∀ r < k, t₂ r < L₂)
    (ht₃ : ∀ r < k, t₃ r < L₃) (hi₂ : ∀ r < k, ∀ r' < k, t₂ r = t₂ r' → r = r')
    (hi₃ : ∀ r < k, ∀ r' < k, t₃ r = t₃ r' → r = r')
    (hbig : cA * n * P * R * L₂ * L₃ * (N₀ + 1) ≤ 2 ^ h)
    (shift : ℕ → ℕ → ℕ)
    (hshift : ∀ i w, shift i w ≤ (2 ^ h / (cA * n * P * R * L₂ * L₃)) ^ 2)
    (c₁ n₁ : ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ) (d : ℕ → ℤ × ℤ)
    (hoff : ∀ i < s0.n, ∀ σ < s0.S, ∀ j, c₁ ≤ j → j < c₁ + n₁ → ∀ w x (z : Fin s0.Z),
      Near (((crd (s0.dir i) (dirZ s0.P d j) (s0.off i σ w x z)).1.val : ℝ) / s0.P -
        (((z.val : ℕ) : ℝ) + τ i j (ordOf w x)) / s0.M) s0.ρ ∧
      Near (((crd (s0.dir i) (dirZ s0.P d j) (s0.off i σ w x z)).2.val : ℝ) / s0.P) s0.ρ) :
    ∃ s : Stage,
      s.h = s0.h ∧ s.W = s0.W ∧ s.n = n ∧ s.S = 1 ∧ s.T = 6 ∧ s.P = s0.P ∧ s.M = s0.M ∧
      s.Z = s0.Z ∧ s.ρ = s0.ρ ∧ s.ε = s0.ε ∧ s.jL = s0.jL ∧ s.jA = s0.jA ∧ s.jS = s0.jS ∧
      s.labDig = s0.labDig ∧ s.secDig = s0.secDig ∧ (∀ i, s0.dir i = dirZ s0.P d i →
        s.dir i = dirZ s.P d i) ∧
      s.X0 = 2 ^ h / (cA * n * P * R * L₂ * L₃) ∧ s.step = stepFun n s.X0 ∧ s.shift = shift ∧
      s.Cv = 2 * cA ∧ s.Aq = 4 ^ s0.h / s.U₂ + 1 ∧
      s.η = s0.η + 3 * (((n / k + 1 : ℕ) : ℝ) / n) ∧ s.U₂ = 16 * p ^ 2 * P ^ 2 * (2 * q * (4 * L₂ ^ 2) * (4 * L₃ ^ 2)) ∧
      s.rad 0 = 4 * p ^ 2 ∧ s.rad 1 = 4 * P ^ 2 ∧ s.rad 2 = 1 ∧
      s.rad 3 = 2 * q ∧ s.rad 4 = 4 * L₂ ^ 2 ∧ s.rad 5 = 4 * L₃ ^ 2 ∧
      (∀ j < 3, s.b j = 1) ∧ s.b 3 = R ∧ s.b 4 = L₂ ∧ s.b 5 = L₃ ∧
      (∀ i c, s.dg 3 i c = optDigit q lam (A (i % k)) c) ∧
      (∀ i c, s.dg 4 i c = Stage.lineDigit L₂ (t₂ (i % k)) c) ∧
      (∀ i c, s.dg 5 i c = Stage.lineDigit L₃ (t₃ (i % k)) c) ∧
      (∀ i < s.n, ∀ σ < s.S, ∀ j, c₁ ≤ j → j < c₁ + n₁ → ∀ w x (z : Fin s.Z),
        Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).1.val : ℝ) / s.P -
          (((z.val : ℕ) : ℝ) + τ i j (ordOf w x)) / s.M) s.ρ ∧
        Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).2.val : ℝ) / s.P) s.ρ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hL₂ := (Fact.out : L₂.Prime).pos
  have hL₃ := (Fact.out : L₃.Prime).pos
  have hPpos : 0 < P := s_P ▸ s0.hP.pos
  have hcApos : 0 < cA := by omega
  have hb0 : ∏ k ∈ range s0.T, s0.b k = 1 := by simp [s_b]
  have hnpos : 0 < n := by omega
  have hD1pos : (0 : ℕ) < cA * n * P * R :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hcApos hnpos) hPpos) hRpos
  -- first append: the options position
  have c1 := auto_conds s0 cA R N₀ (32 * p * P * 1)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) hPpos) one_pos)
    (by
      rw [hb0, s_n, s_S, s_P]
      have : 32 * p * P * 1 ≤ cA * n * 1 * P * (1 * R) := by
        have h1 : 32 * p ≤ cA * n * R := by
          rw [hcA]
          calc 32 * p ≤ 32 * (K * n) := by omega
            _ ≤ 200000 * K * n * R := by
              have := Nat.mul_le_mul_right (K * n) (show 32 ≤ 200000 * R by omega)
              nlinarith
        nlinarith
      exact this)
    (by rw [s_h, s_X])
    (by
      rw [hb0, s_n, s_S, s_P, s_h]
      refine le_trans ?_ hbig
      have : cA * n * 1 * P * (1 * R) * (N₀ + 1) = cA * n * P * R * (N₀ + 1) := by ring
      rw [this]
      have h1 : cA * n * P * R * (N₀ + 1) ≤ cA * n * P * R * L₂ * L₃ * (N₀ + 1) := by
        have : cA * n * P * R * L₂ * L₃ = cA * n * P * R * (L₂ * L₃) := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos hL₂ hL₃))
      exact h1)
    (fun N hN => by rw [s_n]; exact hN₀ N hN)
  have hDD1 : 10 * (s0.U₂ * (2 * q)) ≤
      (cA * s0.n * s0.S * s0.P * ((∏ k ∈ range s0.T, s0.b k) * R)) ^ 2 := by
    rw [s_U, s_n, s_S, s_P, hb0]
    have := dd_arith p n K R q cA 1 0 P (by norm_num) hK hqR hcA
    refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_)) <;> ring
  set s1 : Stage := s0.appendOptionsAssignedAuto q lam hlam R k (2 * q) hk hRpos hRq le_rfl A hco
    hAR hAq cA hcApos c1.1 hDD1 c1.2.1 c1.2.2 (fun _ _ => 0) (fun _ _ => Nat.zero_le _) with hs1
  have s1_n : s1.n = n := s_n
  have s1_S : s1.S = 1 := s_S
  have s1_P : s1.P = P := s_P
  have s1_h : s1.h = h := s_h
  have s1_T : s1.T = s0.T + 1 := rfl
  have s1_b : ∀ k, s1.b k = if k = s0.T then R else s0.b k := fun k => rfl
  have s1_U : s1.U₂ = s0.U₂ * (2 * q) := rfl
  have s1_X : s1.X0 = 2 ^ s0.h / (cA * s0.n * s0.S * s0.P * ((∏ k ∈ range s0.T, s0.b k) * R)) :=
    rfl
  have hb1 : ∏ k ∈ range s1.T, s1.b k = R := by
    rw [prodb_append s0 s1 R s1_b s1_T, hb0, one_mul]
  have hD2 : 0 < cA * n * P * R := hD1pos
  -- second append: the first line
  have c2 := auto_conds s1 cA L₂ N₀ (cA * n * P * R) hD2
    (by
      rw [hb1, s1_n, s1_S, s1_P]
      calc cA * n * P * R = cA * n * 1 * P * R := by ring
        _ ≤ cA * n * 1 * P * (R * L₂) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hL₂))
    (by
      rw [s1_h, s1_X, s_h, s_n, s_S, s_P, hb0]
      have e : cA * n * 1 * P * (1 * R) = cA * n * P * R := by ring
      rw [e])
    (by
      rw [hb1, s1_n, s1_S, s1_P, s1_h]
      refine le_trans ?_ hbig
      have : cA * n * 1 * P * (R * L₂) * (N₀ + 1) = cA * n * P * R * L₂ * (N₀ + 1) := by ring
      rw [this]
      refine Nat.mul_le_mul_right _ ?_
      exact Nat.le_mul_of_pos_right _ hL₃)
    (fun N hN => by rw [s1_n]; exact hN₀ N hN)
  have hDD2 : 10 * (s1.U₂ * (4 * L₂ ^ 2)) ≤
      (cA * s1.n * s1.S * s1.P * ((∏ k ∈ range s1.T, s1.b k) * L₂)) ^ 2 := by
    rw [s1_U, s_U, s1_n, s1_S, s1_P, hb1]
    have := dd_arith p n K R q cA L₂ 1 P (by norm_num) hK hqR hcA
    refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_)) <;> ring
  set s2 : Stage := s1.appendSlopesAuto t₂ k L₂ hk ht₂ hi₂ cA hcApos c2.1 hDD2 c2.2.1 c2.2.2
    (fun _ _ => 0) (fun _ _ => Nat.zero_le _) with hs2
  have s2_n : s2.n = n := s_n
  have s2_S : s2.S = 1 := s_S
  have s2_P : s2.P = P := s_P
  have s2_h : s2.h = h := s_h
  have s2_T : s2.T = s1.T + 1 := rfl
  have s2_b : ∀ k, s2.b k = if k = s1.T then L₂ else s1.b k := fun k => rfl
  have s2_U : s2.U₂ = s1.U₂ * (4 * L₂ ^ 2) := rfl
  have s2_X : s2.X0 = 2 ^ s1.h / (cA * s1.n * s1.S * s1.P * ((∏ k ∈ range s1.T, s1.b k) * L₂)) :=
    rfl
  have hb2 : ∏ k ∈ range s2.T, s2.b k = R * L₂ := by
    rw [prodb_append s1 s2 L₂ s2_b s2_T, hb1]
  have hD3 : 0 < cA * n * P * (R * L₂) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hcApos hnpos) hPpos) (Nat.mul_pos hRpos hL₂)
  have c3 := auto_conds s2 cA L₃ N₀ (cA * n * P * (R * L₂)) hD3
    (by
      rw [hb2, s2_n, s2_S, s2_P]
      calc cA * n * P * (R * L₂) = cA * n * 1 * P * (R * L₂) := by ring
        _ ≤ cA * n * 1 * P * (R * L₂ * L₃) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hL₃))
    (by
      rw [s2_h, s2_X, s1_h, s1_n, s1_S, s1_P, hb1]
      have e : cA * n * 1 * P * (R * L₂) = cA * n * P * (R * L₂) := by ring
      rw [e])
    (by
      rw [hb2, s2_n, s2_S, s2_P, s2_h]
      refine le_trans ?_ hbig
      have : cA * n * 1 * P * (R * L₂ * L₃) * (N₀ + 1) =
          cA * n * P * R * L₂ * L₃ * (N₀ + 1) := by ring
      rw [this])
    (fun N hN => by rw [s2_n]; exact hN₀ N hN)
  have hDD3 : 10 * (s2.U₂ * (4 * L₃ ^ 2)) ≤
      (cA * s2.n * s2.S * s2.P * ((∏ k ∈ range s2.T, s2.b k) * L₃)) ^ 2 := by
    rw [s2_U, s1_U, s_U, s2_n, s2_S, s2_P, hb2]
    have := dd_arith p n K R q cA (L₂ * L₃) 2 P (by norm_num) hK hqR hcA
    refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_)) <;> ring
  have hX3 : Stage.autoX s2 cA L₃ = 2 ^ h / (cA * n * P * R * L₂ * L₃) := by
    unfold Stage.autoX
    rw [s2_h, s2_n, s2_S, s2_P, hb2]
    congr 1
    ring
  set s3 : Stage := s2.appendSlopesAuto t₃ k L₃ hk ht₃ hi₃ cA hcApos c3.1 hDD3 c3.2.1 c3.2.2
    shift (by rw [hX3]; exact hshift) with hs3
  have hT0 : s0.T = 3 := s_T
  have hT1 : s1.T = 4 := by rw [s1_T, hT0]
  have hT2 : s2.T = 5 := by rw [s2_T, hT1]
  have s3_T : s3.T = 6 := by show s2.T + 1 = 6; rw [hT2]
  have s1_rad : ∀ k, s1.rad k = if k = s0.T then 2 * q else s0.rad k := fun k => rfl
  have s2_rad : ∀ k, s2.rad k = if k = s1.T then 4 * L₂ ^ 2 else s1.rad k := fun k => rfl
  have s3_rad : ∀ k, s3.rad k = if k = s2.T then 4 * L₃ ^ 2 else s2.rad k := fun k => rfl
  have s1_dg : ∀ r, s1.dg r = if r = s0.T then (fun i c => optDigit q lam (A (i % k)) c) else
      s0.dg r := fun r => rfl
  have s2_dg : ∀ r, s2.dg r = if r = s1.T then (fun i c => Stage.lineDigit L₂ (t₂ (i % k)) c) else
      s1.dg r := fun r => rfl
  have s3_dg : ∀ r, s3.dg r = if r = s2.T then (fun i c => Stage.lineDigit L₃ (t₃ (i % k)) c) else
      s2.dg r := fun r => rfl
  have s3_b : ∀ r, s3.b r = if r = s2.T then L₃ else s2.b r := fun r => rfl
  have s3_X : s3.X0 = 2 ^ h / (cA * n * P * R * L₂ * L₃) := hX3
  have s3_U : s3.U₂ = s2.U₂ * (4 * L₃ ^ 2) := rfl
  have s3_step : s3.step = stepFun s2.n (Stage.autoX s2 cA L₃) := rfl
  refine ⟨s3, rfl, rfl, s_n, s_S, s3_T, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i h => h, s3_X, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [s3_step, s2_n, hX3, s3_X]
  · have e : s3.η = s0.η + ((s0.n / k + 1 : ℕ) : ℝ) / s0.n + ((s1.n / k + 1 : ℕ) : ℝ) / s1.n +
        ((s2.n / k + 1 : ℕ) : ℝ) / s2.n := rfl
    rw [e, s1_n, s2_n, s_n]
    ring
  · rw [s3_U, s2_U, s1_U, s_U]; ring
  · rw [s3_rad, s2_rad, s1_rad, s_rad, hT2, hT1, hT0]; simp [secRad]
  · rw [s3_rad, s2_rad, s1_rad, s_rad, hT2, hT1, hT0]; simp [secRad]
  · rw [s3_rad, s2_rad, s1_rad, s_rad, hT2, hT1, hT0]; simp [secRad]
  · rw [s3_rad, s2_rad, s1_rad, hT2, hT1, hT0]; simp
  · rw [s3_rad, s2_rad, s1_rad, hT2, hT1, hT0]; simp
  · rw [s3_rad, s2_rad, s1_rad, hT2, hT1, hT0]; simp
  · intro j hj
    rw [s3_b, s2_b, s1_b, s_b, hT2, hT1, hT0]
    split_ifs <;> first | rfl | omega
  · rw [s3_b, s2_b, s1_b, hT2, hT1, hT0]; simp
  · rw [s3_b, s2_b, s1_b, hT2, hT1, hT0]; simp
  · rw [s3_b, s2_b, s1_b, hT2, hT1, hT0]; simp
  · intro i c
    rw [s3_dg, s2_dg, s1_dg, hT2, hT1, hT0]; simp
  · intro i c
    rw [s3_dg, s2_dg, s1_dg, hT2, hT1, hT0]; simp
  · intro i c
    rw [s3_dg, s2_dg, s1_dg, hT2, hT1, hT0]; simp
  · exact hoff

end CillerueloQuasiSidon
