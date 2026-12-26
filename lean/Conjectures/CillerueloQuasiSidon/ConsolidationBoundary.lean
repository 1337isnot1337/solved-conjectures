import Conjectures.CillerueloQuasiSidon.OldStage
import Conjectures.CillerueloQuasiSidon.ConsolidationParams
import Conjectures.CillerueloQuasiSidon.ConsolidationDecode
import Conjectures.CillerueloQuasiSidon.StageKeyBoundary
import Mathlib.Tactic

/-!
# The boundary of a consolidation

`exists_consolidation_boundary`: the older stage `s` of `exists_old_stage` has `n` labels of a prime
`p` in position `0`, the active plane in position `1` and, in positions `3, 4, 5`, an option and two
lines, label `i` carrying the triple of number `f (i % k)` among `nt ≥ 8 k` triples. The younger
stage `u` has `m` further labels of the same prime, and one position `3` of the radix of the three
old ones, label `j` carrying the option of step `step (g (j % k))` of the consolidation
(`exists_consolidation_triples`). Both have the same lower modulus, and the sum of the values is
injective on the retained pairs `Stage.Crs s u`. The labels are read from position `0`; the old
triple and the new option are then decoded together from position `3` by the property of the
consolidation, and the triple splits into its three digits.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 2000000 in
/-- **The boundary of a consolidation.** See the module docstring. -/
theorem exists_consolidation_boundary (k : ℕ) (hk : 0 < k) :
    ∃ N₀ : ℕ, ∀ (W : ℕ), 3 ≤ W → ∀ (ε : ℝ), 0 < ε → ∀ (p : ℕ), p.Prime → 3 ≤ p →
    ∀ (n m Ka K' : ℕ), 2 ≤ n → 2 ≤ m → n + m ≤ p → p ≤ K' * m → 4 * K' * m ≤ Ka * n →
      m ≤ 4 ^ W →
    ∀ (q : ℕ) [Fact q.Prime] (lam : ZMod q), lam ≠ 0 →
    ∀ (R : ℕ), 0 < R → 500000 * R ^ 2 ≤ q → q ≤ 2000000 * R ^ 2 →
    ∀ (nt : ℕ) (a t₂ t₃ : ℕ → ℕ), 8 * k ≤ nt →
      (∀ r < nt, ∀ r' < nt, r ≠ r' → Nat.Coprime (a r) (a r')) → (∀ r < nt, R ≤ a r) →
      (∀ r < nt, ∀ r' < nt, (a r + a r') * R < q) →
    ∀ (L₂ L₃ : ℕ) [Fact L₂.Prime] [Fact L₃.Prime], (∀ r < nt, t₂ r < L₂) →
      (∀ r < nt, t₃ r < L₃) → (∀ r < nt, ∀ r' < nt, t₂ r = t₂ r' → r = r') →
      (∀ r < nt, ∀ r' < nt, t₃ r = t₃ r' → r = r') → N₀ ≤ 4000 * R * L₂ * L₃ →
    ∃ H : ℕ, ∀ h, H ≤ h → ∃ s u : Stage,
      (s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = 1 ∧ s.T = 6 ∧ s.ε = ε ∧
        s.η = 3 * (((n / k + 1 : ℕ) : ℝ) / n) ∧ s.Cv = 2 * ((200000 * Ka : ℕ) : ℝ) ∧
        s.U₂ = 16 * p ^ 2 * s.P ^ 2 * (2 * q * (4 * L₂ ^ 2) * (4 * L₃ ^ 2))) ∧
      (u.h = h + W ∧ u.W = W ∧ u.n = m ∧ u.S = 1 ∧ u.T = 4 ∧ u.ε = ε ∧
        u.η = ((m / k + 1 : ℕ) : ℝ) / m ∧ u.Cv = 2 * ((200000 * K' : ℕ) : ℝ) ∧
        u.U₂ = s.U₂ ∧ u.P = s.P) ∧
      (∀ (μ μ' : s.Mk) (ν ν' : u.Mk), Stage.Crs s u μ ν → Stage.Crs s u μ' ν' →
        s.val μ + u.val ν = s.val μ' + u.val ν' → μ = μ' ∧ ν = ν') ∧
      (∃ μ ν, Stage.Crs s u μ ν) := by
  obtain ⟨N₀, hN₀⟩ := exists_consolidation_triples k
  refine ⟨N₀, fun W hW3 ε hε p hp hp3 n m Ka K' hn hm hnm hpK hKK hm4 q _ lam hlam R hRpos hqlo
    hqhi nt a t₂ t₃ hnt hco hAR hAq L₂ L₃ _ _ ht₂ ht₃ hi₂ hi₃ hN => ?_⟩
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hqp : q.Prime := Fact.out
  have : NeZero q := ⟨hqp.ne_zero⟩
  have hL₂ := (Fact.out : L₂.Prime).pos
  have hL₃ := (Fact.out : L₃.Prime).pos
  have : NeZero L₂ := ⟨hL₂.ne'⟩
  have : NeZero L₃ := ⟨hL₃.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- the consolidation
  have htriple : 1000 * R * (2 * L₂) * (2 * L₃) = 4000 * R * L₂ * L₃ := by ring
  obtain ⟨q', R', step, hq', hq'1, hq'2, hR', hR'pos, hR'q, hstep, lam', hlam', f, g, hf, hfinj,
      hg, -, -, hcop, hdec⟩ :=
    hN₀ (1000 * R) (2 * L₂) (2 * L₃) L₂ L₃ q rfl rfl (by rw [htriple]; exact hN) lam a
      (fun r => (t₂ r : ZMod L₂)) (fun r => (t₃ r : ZMod L₃)) ((2 * q : ℕ) : ℤ)
      ((4 * L₂ ^ 2 : ℕ) : ℤ) nt hnt
  have : Fact q'.Prime := ⟨hq'⟩
  have hR1000 : 1000 * R / 1000 = R := Nat.mul_div_cancel_left R (by norm_num)
  rw [htriple] at hq'1 hq'2 hR' hstep
  have hR'eq : R' = 4 * R * L₂ * L₃ := by
    rw [hR', show 4000 * R * L₂ * L₃ = 1000 * (4 * R * L₂ * L₃) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  set A' : ℕ → ℕ := fun r => step (g r) with hA'
  set B : ℕ := 2 * q * (4 * L₂ ^ 2) * (4 * L₃ ^ 2) with hB
  have hAco' : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A' r) (A' r') := hcop
  have hNpos : 0 < 4000 * R * L₂ * L₃ := by positivity
  have hRN : R' * 1000 = 4000 * R * L₂ * L₃ := by rw [hR'eq]; ring
  have hAR' : ∀ r < k, R' ≤ A' r := fun r hr => by
    have h1 := (hstep _ (hg r hr)).2.1
    show R' ≤ step (g r)
    omega
  have hq'exact : 4000000 * (R * L₂ * L₃) ^ 2 ≤ q' := by
    have e : (4000 * R * L₂ * L₃) ^ 2 / 4 = 4000000 * (R * L₂ * L₃) ^ 2 := by
      rw [show (4000 * R * L₂ * L₃) ^ 2 = 4 * (4000000 * (R * L₂ * L₃) ^ 2) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    omega
  have hAq' : ∀ r < k, ∀ r' < k, (A' r + A' r') * R' < q' := by
    intro r hr r' hr'
    have h1 := (hstep _ (hg r hr)).2.2
    have h2 := (hstep _ (hg r' hr')).2.2
    have e : (4 * (4000 * R * L₂ * L₃) + 4 * (4000 * R * L₂ * L₃)) * R' =
        128000 * (R * L₂ * L₃) ^ 2 := by rw [hR'eq]; ring
    have h3 : (A' r + A' r') * R' ≤ 128000 * (R * L₂ * L₃) ^ 2 := by
      rw [← e]
      exact Nat.mul_le_mul_right _ (by show step (g r) + step (g r') ≤ _; omega)
    have h4 : 0 < (R * L₂ * L₃) ^ 2 := by positivity
    omega
  have hBq' : 2 * q' ≤ B := by
    have h1 : q' ≤ 8000000 * (R * L₂ * L₃) ^ 2 := by
      have e : (4000 * R * L₂ * L₃) ^ 2 / 2 = 8000000 * (R * L₂ * L₃) ^ 2 := by
        rw [show (4000 * R * L₂ * L₃) ^ 2 = 2 * (8000000 * (R * L₂ * L₃) ^ 2) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      omega
    have h2 : 16000000 * (R * L₂ * L₃) ^ 2 ≤ 32 * q * (L₂ * L₃) ^ 2 := by
      have e1 : 16000000 * (R * L₂ * L₃) ^ 2 = 32 * (500000 * R ^ 2) * (L₂ * L₃) ^ 2 := by ring
      rw [e1]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqlo)
    have e3 : B = 32 * q * (L₂ * L₃) ^ 2 := by rw [hB]; ring
    omega
  have hRq : R ≤ q := by
    have : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_self R
    omega
  -- the common data of the two stages
  obtain ⟨P, M, Z, d, hPp, -, -, -, hdet, H⟩ := exists_sec_stage W (by omega) ε hε 0 1 (n + m)
  have : Fact P.Prime := ⟨hPp⟩
  have hPpos := hPp.pos
  have dj : ∀ x y lx ly : ℕ, x + lx ≤ y ∨ y + ly ≤ x →
      Disjoint (Set.Ico x (x + lx)) (Set.Ico y (y + ly)) := by
    intro x y lx ly hab
    rw [Set.disjoint_left]
    intro z h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  have hmpos : 0 < m := by omega
  have hnpos : 0 < n := by omega
  have hK'pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with e | e
    · rw [e, zero_mul] at hpK
      omega
    · exact e
  have hKam : K' * m ≤ Ka * n := by
    have : K' * m ≤ 4 * K' * m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpKa : p ≤ Ka * n := le_trans hpK hKam
  have hKapos : 0 < Ka := by
    rcases Nat.eq_zero_or_pos Ka with e | e
    · rw [e, zero_mul] at hpKa
      omega
    · exact e
  obtain ⟨g0, hg0⟩ := H p hp hp3 n 0 Ka hn (by omega) (by omega) hpKa n m (n + m) 0 (by omega)
    (by omega) (dj _ _ _ _ (Or.inl (by omega))) (dj _ _ _ _ (Or.inl (by omega)))
    (dj _ _ _ _ (Or.inl (by omega)))
    1 1 1 2 1 (fun _ => 0) le_rfl (by omega) le_rfl le_rfl le_rfl one_pos (by norm_num)
    (fun _ _ => by norm_num) (fun i hi j hj k hk l hl _ => by omega)
  obtain ⟨g1, hg1⟩ := H p hp hp3 m n K' hm (by omega) (by omega) hpK (n + m) 0 0 n (by omega)
    (by omega) (dj _ _ _ _ (Or.inl (by omega))) (dj _ _ _ _ (Or.inr (by omega)))
    (dj _ _ _ _ (Or.inr (by omega)))
    1 1 1 2 1 (fun _ => 0) le_rfl (by omega) le_rfl le_rfl le_rfl one_pos (by norm_num)
    (fun _ _ => by norm_num) (fun i hi j hj k hk l hl _ => by omega)
  obtain ⟨Na, hNa⟩ := many_primes n
  obtain ⟨Nb, hNb⟩ := many_primes m
  set cA := 200000 * Ka with hcA
  set cB := 200000 * K' with hcB
  have hcApos : 0 < cA := by positivity
  have hcBpos : 0 < cB := by positivity
  set Da := cA * n * P * R * L₂ * L₃ with hDa
  set Db := cB * m * 1 * P * (1 * R') with hDb
  have hDapos : 0 < Da := by rw [hDa]; positivity
  have hDbpos : 0 < Db := by rw [hDb]; positivity
  have hDbe : Db = 4 * cB * m * (P * R * L₂ * L₃) := by rw [hDb, hR'eq]; ring
  have hDba : Db ≤ Da := by
    have h1 : 4 * cB * m ≤ cA * n := by
      have e1 : 4 * cB * m = 200000 * (4 * K' * m) := by rw [hcB]; ring
      have e2 : cA * n = 200000 * (Ka * n) := by rw [hcA]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hKK
    have e : Da = cA * n * (P * R * L₂ * L₃) := by rw [hDa]; ring
    rw [hDbe, e]
    exact Nat.mul_le_mul_right _ h1
  set C := max (max Na Nb + 1) (16 * 2 ^ W * Da) with hC
  refine ⟨max (max g0 g1) (Da * C), fun h hh => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨G0, G1⟩, GC⟩ := hh
  have h2h : Da * C ≤ 2 ^ h := le_trans GC (Nat.lt_two_pow_self).le
  set X := 2 ^ h / Da with hX
  set X1 := 2 ^ (h + W) / Db with hX1
  have hCX : C ≤ X := (Nat.le_div_iff_mul_le hDapos).2 (by rw [mul_comm]; exact h2h)
  simp only [hC, max_le_iff] at hCX
  obtain ⟨hXab, hXbig⟩ := hCX
  have hXa : Na ≤ X := by omega
  have hXb : Nb ≤ X := by omega
  have hXpos : 0 < X := by omega
  have hXD : X * Da ≤ 2 ^ h := Nat.div_mul_le_self _ _
  have hX1D : X1 * Db ≤ 2 ^ (h + W) := Nat.div_mul_le_self _ _
  have hmul : X * 2 ^ W ≤ X1 := by
    rw [hX1, Nat.le_div_iff_mul_le hDbpos, pow_add]
    calc X * 2 ^ W * Db ≤ X * 2 ^ W * Da := Nat.mul_le_mul_left _ hDba
      _ = X * Da * 2 ^ W := by ring
      _ ≤ 2 ^ h * 2 ^ W := Nat.mul_le_mul_right _ hXD
  have h2W : 8 ≤ 2 ^ W := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW3
  have hXX1 : X ≤ X1 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hgap : 4 * X < X1 := by
    have : X * 8 ≤ X * 2 ^ W := Nat.mul_le_mul_left _ h2W
    omega
  have hT : 4 * X1 + 1 ≤ X * X := by
    have h1 : X1 < 2 ^ W * (X + 1) * Da := by
      have h2 : 2 ^ h < (X + 1) * Da := (div_bounds (2 ^ h) Da hDapos).2
      have h3 : X1 ≤ 2 ^ (h + W) := le_trans (Nat.le_mul_of_pos_right _ hDbpos) hX1D
      refine lt_of_le_of_lt h3 ?_
      rw [pow_add]
      calc 2 ^ h * 2 ^ W < (X + 1) * Da * 2 ^ W := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ W * (X + 1) * Da := by ring
    have h4 : 2 ^ W * (X + 1) * Da ≤ 2 * (2 ^ W * Da) * X := by
      calc 2 ^ W * (X + 1) * Da ≤ 2 ^ W * (2 * X) * Da :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * (2 ^ W * Da) * X := by ring
    have h5 : 4 * (2 * (2 ^ W * Da) * X) ≤ X * X := by
      calc 4 * (2 * (2 ^ W * Da) * X) = 8 * (2 ^ W * Da) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right _ (by
          have : 16 * 2 ^ W * Da = 2 * (8 * (2 ^ W * Da)) := by ring
          omega)
    omega
  have hcn : n ≤ ((Ioc X (4 * X)).filter Nat.Prime).card := hNa X hXa
  have hcm : m ≤ ((Ioc X1 (4 * X1)).filter Nat.Prime).card := hNb X1 (le_trans hXb hXX1)
  set U := 16 * p ^ 2 * P ^ 2 * B with hU
  set Aq1 := 4 ^ h / U + 1 with hAq1
  obtain ⟨shift, mm, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data_two W n m X X X1 Aq1 hm4 hcn hcm hmul hgap hT
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < mm ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ i < mm, ordOf (wordE i) (idxE i) = i := by
    intro i hi
    have hex : ∃ k', k' < mm ∧ wordE k' = wordE i ∧ idxE k' = idxE i := ⟨i, hi, rfl, rfl⟩
    have e : ordOf (wordE i) (idxE i) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hi q2 q3
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
  have hsh' : ∀ i w, shift' i w ≤ X ^ 2 := by
    intro i w
    by_cases hi : i < n
    · simp only [hshift', hi, ite_true]
      exact hsh i hi w
    · simp only [hshift', hi, ite_false]
      exact Nat.zero_le _
  obtain ⟨s0, s_h, s_W, s_n, s_S, s_T, s_P, s_M, -, s_ε, s_η, -, -, s_U, s_X, s_rad, s_dir,
      s_lab, -, -, -, off1, -, s_jL, s_jA, s_jS, s_sec, s_b, s_ρ, -⟩ :=
    hg0 h G0 (fun _ _ => 0) (fun g j k => τ g (j - n) k) ordOf (fun _ _ => Nat.zero_le _)
  obtain ⟨u0, u0_h, u0_W, u0_n, u0_S, u0_T, u0_P, u0_M, -, u0_ε, u0_η, -, -, u0_U, u0_X,
      u0_rad, u0_dir, u0_lab, -, -, -, -, offu, u0_jL, u0_jA, u0_jS, u0_sec, u0_b, u0_ρ, -⟩ :=
    hg1 (h + W) (by omega) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ _ => Nat.zero_le _)
  -- the old stage
  have hfk : ∀ r < k, f r < nt := hf
  have hDaC : Da * (Na + 1) ≤ 2 ^ h := by
    refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ (le_max_left _ _))) h2h
    omega
  obtain ⟨s, sh, sW, sn, sS, sT, sP, sM, -, sρ, sε, sjL, sjA, sjS, slab, -, sdir, sX, sstep,
      sshift, sCv, sAq, sη, sU, srad0, srad1, srad2, srad3, srad4, srad5, sb012, sb3, sb4, sb5,
      sdg3, sdg4, sdg5, soff⟩ :=
    exists_old_stage s0 p P h n Ka cA Na hp hn hpKa hKapos hcA hNa s_h s_n s_S s_T s_P s_b
      (by rw [s_U, mul_one]) s_X s_rad q lam hlam R k hk hRpos hRq hqhi (fun r => a (f r))
      (fun r hr r' hr' hne => hco _ (hfk r hr) _ (hfk r' hr') fun e => hne (hfinj r hr r' hr' e))
      (fun r hr => hAR _ (hfk r hr)) (fun r hr r' hr' => hAq _ (hfk r hr) _ (hfk r' hr'))
      L₂ L₃ (fun r => t₂ (f r)) (fun r => t₃ (f r)) (fun r hr => ht₂ _ (hfk r hr))
      (fun r hr => ht₃ _ (hfk r hr))
      (fun r hr r' hr' e => hfinj r hr r' hr' (hi₂ _ (hfk r hr) _ (hfk r' hr') e))
      (fun r hr r' hr' e => hfinj r hr r' hr' (hi₃ _ (hfk r hr) _ (hfk r' hr') e))
      (by rw [← hDa]; exact hDaC) shift' (by rw [← hDa, ← hX]; exact hsh')
      n m (fun g j k => τ g (j - n) k) ordOf d
      (fun i hi σ hσ j hj1 hj2 w x z => by
        rw [s_n] at hi
        rw [s_S] at hσ
        have := off1 i hi σ hσ j hj1 hj2 w x z
        simpa only [Nat.zero_add] using this)
  rw [← hDa, ← hX] at sX
  -- the younger stage
  have hu0b : ∏ j ∈ range u0.T, u0.b j = 1 := by simp [u0_b]
  have c1 := auto_conds u0 cB R' Nb (32 * p * P * 1)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) hPpos) one_pos)
    (by
      rw [hu0b, u0_n, u0_S, u0_P]
      have h1 : 32 * p ≤ cB * m := by
        calc 32 * p ≤ 32 * (K' * m) := by omega
          _ ≤ 200000 * (K' * m) := Nat.mul_le_mul_right _ (by norm_num)
          _ = cB * m := by rw [hcB]; ring
      calc 32 * p * P * 1 = 32 * p * P := by ring
        _ ≤ cB * m * P := Nat.mul_le_mul_right _ h1
        _ ≤ cB * m * P * R' := Nat.le_mul_of_pos_right _ hR'pos
        _ = cB * m * 1 * P * (1 * R') := by ring)
    (by rw [u0_h, u0_X])
    (by
      rw [hu0b, u0_n, u0_S, u0_P, u0_h, ← hDb]
      refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right h W))
      refine le_trans (Nat.mul_le_mul hDba (le_refl (Nb + 1))) ?_
      refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ (le_max_left _ _))) h2h
      omega)
    (fun N hN => by rw [u0_n]; exact hNb N hN)
  have hDDb : 10 * (u0.U₂ * B) ≤
      (cB * u0.n * u0.S * u0.P * ((∏ j ∈ range u0.T, u0.b j) * R')) ^ 2 := by
    rw [u0_U, u0_n, u0_S, u0_P, hu0b, ← hDb]
    have h1 := dd_arith p m K' R q cB (L₂ * L₃) 2 P le_rfl hpK hqhi hcB
    have e1 : 10 * (16 * p ^ 2 * P ^ 2 * 1 * B) =
        10 * (16 * p ^ 2 * P ^ 2 * (2 * q * 4 ^ 2 * (L₂ * L₃) ^ 2)) := by rw [hB]; ring
    have e2 : cB * m * 1 * P * (R * (L₂ * L₃)) ≤ Db := by
      have : cB * m * 1 * P * (R * (L₂ * L₃)) * 4 = Db := by rw [hDbe]; ring
      omega
    rw [e1]
    exact le_trans h1 (Nat.pow_le_pow_left e2 2)
  set u : Stage := u0.appendOptionsAssignedAuto q' lam' hlam' R' k B hk hR'pos hR'q hBq' A' hAco'
    hAR' hAq' cB hcBpos c1.1 hDDb c1.2.1 c1.2.2 (fun _ _ => 0) (fun _ _ => Nat.zero_le _) with hu
  have uh : u.h = h + W := u0_h
  have uW : u.W = W := u0_W
  have un : u.n = m := u0_n
  have uS : u.S = 1 := u0_S
  have uP : u.P = P := u0_P
  have uM : u.M = M := u0_M
  have uT : u.T = 4 := by show u0.T + 1 = 4; rw [u0_T]
  have uX : u.X0 = X1 := by
    show Stage.autoX u0 cB R' = X1
    unfold Stage.autoX
    rw [u0_h, u0_n, u0_S, u0_P, hu0b, ← hDb]
  have ustep : u.step = stepFun m X1 := by
    show stepFun u0.n (Stage.autoX u0 cB R') = _
    rw [u0_n]
    exact congrArg (stepFun m) uX
  have ushift : ∀ i w, u.shift i w = 0 := fun _ _ => rfl
  have uU : u.U₂ = U := by
    show u0.U₂ * B = U
    rw [u0_U, hU, mul_one]
  have uρ : u.ρ = stageDelta / (2 * M * 2 ^ W) := u0_ρ
  have sU' : s.U₂ = U := by rw [sU]
  have sh' : s.h = h := by rw [sh, s_h]
  have sW' : s.W = W := by rw [sW, s_W]
  have sP' : s.P = P := by rw [sP, s_P]
  have sM' : s.M = M := by rw [sM, s_M]
  have sρ' : s.ρ = stageDelta / (2 * M * 2 ^ W) := by rw [sρ, s_ρ]
  have sAq' : s.Aq = Aq1 := by rw [sAq, s_h, sU']
  have hUeq : u.U₂ = s.U₂ := by rw [uU, sU']
  have urad : ∀ j < 4, u.rad j = if j = 3 then B else secRad p P 2 1 j := by
    intro j hj
    show (if j = u0.T then B else u0.rad j) = _
    rw [u0_T, u0_rad]
  have ub : ∀ j, u.b j = if j = 3 then R' else 1 := by
    intro j
    show (if j = u0.T then R' else u0.b j) = _
    rw [u0_T, u0_b]
  have udg : ∀ i c, u.dg 3 i c = optDigit q' lam' (A' (i % k)) c := by
    intro i c
    show (if 3 = u0.T then (fun i c => optDigit q' lam' (A' (i % k)) c) else u0.dg 3) i c = _
    rw [u0_T, ite_eq_left rfl]
  have ujL : u.jL = 0 := u0_jL
  have ujA : u.jA = 1 := u0_jA
  have ujS : u.jS = 2 := u0_jS
  have ulab : ∀ i, u.labDig i = ptPack p (labelPt (((n + i : ℕ)) : ZMod p)) := u0_lab
  have udir : ∀ i, u.dir i = dirZ u.P d (n + i) := u0_dir
  have sjL' : s.jL = 0 := by rw [sjL, s_jL]
  have sjA' : s.jA = 1 := by rw [sjA, s_jA]
  have sjS' : s.jS = 2 := by rw [sjS, s_jS]
  have slab' : ∀ i, s.labDig i = ptPack p (labelPt (((i : ℕ)) : ZMod p)) := by
    intro i
    rw [slab, s_lab, Nat.zero_add]
  have sdir' : ∀ i, s.dir i = dirZ s.P d i := by
    intro i
    have := sdir i (by rw [s_dir, Nat.zero_add])
    exact this
  have ssec : ∀ μ : s.Mk, s.Valid μ → s.digit μ 2 = 0 := by
    intro μ hμ
    have := s.digit_double_lt hμ 2 (by omega)
    omega
  have utrav : ∀ ν : u.Mk, u.Valid ν → u.digit ν 2 = 0 := by
    intro ν hν
    have h1 := u.digit_double_lt hν 2 (by omega)
    have h2 := urad 2 (by norm_num)
    have h3 : secRad p P 2 1 2 = 1 := by simp [secRad]
    rw [ite_eq_right (by norm_num), h3] at h2
    omega
  refine ⟨s, u, ⟨sh', sW', sn, sS, sT, by rw [sε, s_ε], by rw [sη, s_η, zero_add], by rw [sCv],
    by rw [sU, sP, s_P]⟩, ⟨uh, uW, un, uS, uT, u0_ε, ?_, rfl, hUeq, by rw [uP, sP']⟩, ?_, ?_⟩
  · have e : u.η = u0.η + ((u0.n / k + 1 : ℕ) : ℝ) / u0.n := rfl
    rw [e, u0_η, u0_n, zero_add]
  swap
  · -- the retained pairs are not empty
    have hα : (s.W + 1) / 2 ≤ s.W - 1 ∧ s.W - 1 < s.W := by omega
    have mk : ∀ (v : Stage) (α : ℕ), α < v.W → ∃ μ : v.Mk, μ ∈ v.marks α := by
      intro v α hα
      have hR : 0 < v.R α := by
        rcases Nat.eq_zero_or_pos (v.R α) with e | e
        · have h1 := v.hR_lo α hα
          rw [e] at h1
          have h2 : (0 : ℝ) < stageDelta * v.P := by
            have : (0 : ℝ) < v.P := by exact_mod_cast v.hP.pos
            unfold stageDelta
            positivity
          simp only [Nat.cast_zero, zero_mul, mul_zero] at h1
          exact absurd h1 (not_le.2 h2)
        · exact e
      have hn0 : 0 < v.n := by have := v.hn; omega
      refine ⟨((0, 0, ⟨0, v.hZ⟩), (4 ^ α, 0, 0, fun _ => 0)), (v.mem_marks).2
        ⟨hn0, v.hS, ?_, v.hX0, hR, fun j => v.hb j⟩⟩
      show IsLevel α (4 ^ α)
      unfold IsLevel
      have : 1 ≤ 4 ^ α := Nat.one_le_pow _ _ (by norm_num)
      omega
    obtain ⟨μ, hμ⟩ := mk s (s.W - 1) hα.2
    obtain ⟨ν, hν⟩ := mk u 0 (by omega)
    exact ⟨μ, ν, ⟨_, hα.1, hα.2, hμ⟩, 0, by omega, hν⟩
  -- injectivity on the retained pairs
  intro μ μ' ν ν' hc hc' hsum
  have hPeq : u.P = s.P := by rw [uP, sP']
  have hMeq : u.M = s.M := by rw [uM, sM']
  have h6 : 6 ≤ s.T := by omega
  have h4 : 4 ≤ u.T := by omega
  have hfr : ∀ r < k, (a (f r) : ZMod q) ≠ 0 := by
    intro r hr h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 := hAR _ (hfk r hr)
    have h2 := Nat.le_of_dvd (by omega) h0
    have h3 := hAq _ (hfk r hr) _ (hfk r hr)
    have h4 : a (f r) + a (f r) ≤ (a (f r) + a (f r)) * R := Nat.le_mul_of_pos_right _ hRpos
    omega
  have hstepa : ∀ i < n, (s.step i).Prime ∧ s.step i ≤ 4 * s.X0 := by
    intro i hi
    rw [sstep, sX]
    have := (stepFun_spec hcn).1 i hi
    exact ⟨this.1, this.2.2⟩
  have hstepb : ∀ j < m, (u.step j).Prime ∧ X1 < u.step j ∧ u.step j ≤ 4 * X1 := by
    intro j hj
    rw [ustep]
    exact (stepFun_spec hcm).1 j hj
  have hdq : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < n + m, ∀ j < n + m, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have : Fact s.P.Prime := ⟨s.hP⟩
  have hDD : 64 * s.U₂ ≤ Db * Db := by
    have h2 : 16 * (10 * (16 * p ^ 2 * P ^ 2 * 1 * B)) ≤ Db * Db := by
      have h3 := dd_arith p m K' R q cB (L₂ * L₃) 2 P le_rfl hpK hqhi hcB
      have e1 : 10 * (16 * p ^ 2 * P ^ 2 * (2 * q * 4 ^ 2 * (L₂ * L₃) ^ 2)) =
          10 * (16 * p ^ 2 * P ^ 2 * 1 * B) := by rw [hB]; ring
      have e2 : cB * m * 1 * P * (R * (L₂ * L₃)) * 4 = Db := by rw [hDbe]; ring
      rw [e1] at h3
      calc 16 * (10 * (16 * p ^ 2 * P ^ 2 * 1 * B))
          ≤ 16 * (cB * m * 1 * P * (R * (L₂ * L₃))) ^ 2 := Nat.mul_le_mul_left _ h3
        _ = (cB * m * 1 * P * (R * (L₂ * L₃)) * 4) * (cB * m * 1 * P * (R * (L₂ * L₃)) * 4) := by
          ring
        _ = Db * Db := by rw [e2]
    have e : s.U₂ = 16 * p ^ 2 * P ^ 2 * 1 * B := by rw [sU', hU, mul_one]
    rw [e]
    omega
  refine Stage.crs_inj_key (K := ℕ × ℕ × ℕ) s u n m d sn un sS uS hPeq hMeq hUeq
    (by rw [sρ', sM', sW']) (by rw [uρ, sρ']) sdir' udir (hdq _ sP') Db X1 hDD
    (by rw [sh', sW', ← hUeq, ← uh]; exact u.hAq_ge) (by rw [sh', sW']; exact hX1D)
    (by rw [sX]; exact hgap) uX.le hstepa hstepb
    (fun i _ w => by rw [sshift, sX]; exact hsh' i w) (fun i _ w => by rw [ushift]; exact Nat.zero_le _)
    mm wordE idxE levE τ ordOf hord (by rw [sW']; exact hlev) (by rw [sX]; exact hidx) hdist
    (by rw [sW', sX]; exact hcomp) hτr ?_ ?_ ?_
    (fun μ => (μ.2.2.2.2 ⟨3, by omega⟩, μ.2.2.2.2 ⟨4, by omega⟩, μ.2.2.2.2 ⟨5, by omega⟩))
    (fun ν => (ν.2.2.2.2 ⟨3, by omega⟩, 0, 0)) ?_ ?_ ?_ hc hc' hsum
  · intro i hi j hj k₁ hk₁ k₂ hk₂ hne hobs
    have eshift : s.shift i = shift i := by
      funext w
      rw [sshift]
      simp only [hshift', hi, ite_true]
    rw [eshift, sstep, ustep, sAq', sX] at hobs
    exact hτsep _ hi _ hj k₁ hk₁ k₂ hk₂ hne hobs
  · intro i hi j hj k₁ hk₁ z
    have := soff i (by rw [sn]; exact hi) 0 (by rw [sS]; exact one_pos) (n + j) (by omega)
      (by omega) (wordE k₁) (idxE k₁) z
    rw [hord k₁ hk₁, Nat.add_sub_cancel_left] at this
    exact this
  · intro j hj i hi w x z
    exact offu j hj 0 one_pos i (by omega) (by omega) w x z
  · intro μ μ' ν ν' hc hc' hlow
    have key := Stage.consolidation_dec s u p n m k q q' R R' L₂ L₃ B hp3 hk hnm lam hlam lam'
      hRq (fun r => a (f r)) A' (fun r => t₂ (f r)) (fun r => t₃ (f r)) hfr
      (by
        intro i hi j hj x hx x' hx' b hb b' hb' h
        rw [← hR1000] at hb hb'
        exact hdec i hi j hj x hx x' hx' b hb b' hb' h)
      hB sn un hPeq sT uT sjL' sjA' sjS' ujL ujA ujS slab' ulab srad0 (by rw [srad1, sP'])
      srad2 srad3 srad4 srad5 (by rw [sP']; exact urad) sb3 sb4 sb5 ub sdg3 sdg4 sdg5 udg
      μ μ' ν ν' hc hc' hlow
    obtain ⟨c1, c2, ⟨c3, c4, c5⟩, c6, c7⟩ := key
    exact ⟨c1, c2, by simp only [c3, c4, c5], by simp only [c6], c7⟩
  · intro α α' μ μ' h3 h3' e1 ez ew ex er ek
    simp only [Prod.mk.injEq] at ek
    have q1 := s.mem_marks.1 h3
    have q2 := s.mem_marks.1 h3'
    have hσ : μ.1.2.1 = μ'.1.2.1 := by
      have a1 := q1.2.1
      have a2 := q2.2.1
      rw [sS] at a1 a2
      omega
    have hch : μ.2.2.2.2 = μ'.2.2.2.2 := by
      funext j
      have hj6 : j.val < 6 := by have := j.isLt; omega
      by_cases hj : j.val < 3
      · have c1 := q1.2.2.2.2.2 j
        have c2 := q2.2.2.2.2.2 j
        rw [sb012 _ hj] at c1 c2
        omega
      · have : j = ⟨3, by omega⟩ ∨ j = ⟨4, by omega⟩ ∨ j = ⟨5, by omega⟩ := by
          simp only [Fin.ext_iff]
          omega
        rcases this with h | h | h <;> rw [h]
        · exact ek.1
        · exact ek.2.1
        · exact ek.2.2
    exact Prod.ext (Prod.ext e1 (Prod.ext hσ (Fin.ext ez)))
      (Prod.ext ew (Prod.ext ex (Prod.ext er hch)))
  · intro α α' ν ν' h3 h3' e1 ez ew ex er ek
    simp only [Prod.mk.injEq, and_true] at ek
    have hσ : ν.1.2.1 = ν'.1.2.1 := by
      have a1 := (u.mem_marks.1 h3).2.1
      have a2 := (u.mem_marks.1 h3').2.1
      rw [uS] at a1 a2
      omega
    exact Stage.mk_ext_gen 3 (fun j hj => by rw [ub, ite_eq_right hj]) h3 h3' e1 hσ ez ew ex er
      (fun _ => ek)

end CillerueloQuasiSidon
