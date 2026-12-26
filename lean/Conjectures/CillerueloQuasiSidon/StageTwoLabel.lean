import Conjectures.CillerueloQuasiSidon.StageExists
import Conjectures.CillerueloQuasiSidon.StageLines
import Conjectures.CillerueloQuasiSidon.StageSwapLabel
import Conjectures.CillerueloQuasiSidon.StageTwoLeave
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Conjectures.CillerueloQuasiSidon.StagePlaneChange
import Mathlib.Tactic

/-!
# The two boundaries of the stage with two label positions

Step 3 of the schedule of positions.md: three consecutive stages `s`, `t`, `u`.

* `s` has the labels `i < n` of a prime `p` in position `0`, the active plane in `1` and, in
  position `3`, a line of the plane `𝔽_L^2` whose slope is the label (`Stage.addLine`);
* `t` gives every mark both labels: the principal one in position `0` and a secondary one, a point
  `n + σ` of `𝔽_L^2`, in position `3` (`exists_sec_stage` with `n'` secondary labels);
* `u` has the labels `j < n₃` of the prime `L` (the class `cu + j`, disjoint from the secondary
  labels of `t`) in position `3`, and in position `0` a line of `𝔽_p^2` with slope `n + j`
  (`Stage.addLine` and `Stage.swapLabel`).

`exists_two_label_boundaries` gives such stages with the injectivity of the sum on the retained
pairs of `(s, t)` (`Stage.crs_inj_prime`) and of `(t, u)` (`Stage.crs_inj_leave`). The line position
of `s` is read once the older label is known: a point of a line of slope `i` plus the label point
of `n + σ` determines both, since `(n + σ) + (n + σ') ≠ i` modulo `L`. The older and younger
principal labels of `(t, u)` are read in different positions, the secondary label of `t` and the
principal label of `u` in the same one.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 20000000 in
/-- **The boundaries into and out of a stage with two labels.** See the module docstring. -/
theorem exists_two_label_boundaries (W : ℕ) (hW3 : 3 ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (n n' n₃ L K K' K₃ : ℕ) [Fact L.Prime] (hn : 2 ≤ n)
    (hn' : 2 ≤ n') (hn₃ : 2 ≤ n₃) (hn₃n : n₃ ≤ n + 1) (h4n : 4 * n ≤ p) (hK : p ≤ K * n)
    (hn4 : n + 1 ≤ 4 ^ W) (hL : 2 * n + 2 * n' + n₃ ≤ L) (hK' : 4 * L ≤ K' * n')
    (hK₃ : L ≤ K₃ * n₃) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∃ s t u : Stage,
      (s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = 1 ∧ s.Cv = 512 * (K : ℝ) ∧
        s.frac = 1 / n + 1 / n + 2 * ε) ∧
      (t.h = h + W ∧ t.W = W ∧ t.n = n ∧ t.S = n' ∧ t.Cv = 64 * (K : ℝ) * K' ∧
        t.frac = 1 / n + 1 / n' + 2 * ε) ∧
      (u.h = h + W + W ∧ u.W = W ∧ u.n = n₃ ∧ u.S = 1 ∧ u.Cv = 512 * (K₃ : ℝ) ∧
        u.frac = 1 / n₃ + 1 / n₃ + 2 * ε) ∧
      (∀ k < 3, s.rad k = t.rad k) ∧
      (∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
        s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν') ∧
      (∃ μ ν, Stage.Crs s t μ ν) ∧
      (∀ k < 3, t.rad k = u.rad k) ∧
      (∀ (μ μ' : t.Mk) (ν ν' : u.Mk), Stage.Crs t u μ ν → Stage.Crs t u μ' ν' →
        t.val μ + u.val ν = t.val μ' + u.val ν' → μ = μ' ∧ ν = ν') ∧
      (∃ μ ν, Stage.Crs t u μ ν) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hLp : L.Prime := Fact.out
  have hLpos := hLp.pos
  have : NeZero L := ⟨hLpos.ne'⟩
  have hppos : 0 < p := by omega
  have hL3 : 3 ≤ L := by omega
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with e | e
    · rw [e, zero_mul] at hK
      omega
    · exact e
  have hK₃pos : 0 < K₃ := by
    rcases Nat.eq_zero_or_pos K₃ with e | e
    · rw [e, zero_mul] at hK₃
      omega
    · exact e
  obtain ⟨Nd, hNd⟩ : ∃ Nd, Nd = p + (2 * n + n' + n₃) := ⟨_, rfl⟩
  obtain ⟨P, M, Z, d, hPp, -, -, -, hdet, H⟩ := exists_sec_stage W (by omega) ε hε 0 n' Nd
  have : Fact P.Prime := ⟨hPp⟩
  have hPpos := hPp.pos
  have dj : ∀ a b la lb : ℕ, a + la ≤ b ∨ b + lb ≤ a →
      Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb)) := by
    intro a b la lb hab
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  -- the secondary label points
  have h2L : (2 : ZMod L) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  set sd : ℕ → ℕ := fun σ => ptPack L (labelPt (((n + σ : ℕ)) : ZMod L)) with hsd
  have hsdlt : ∀ i < n', 2 * sd i < 4 * L ^ 2 := fun i _ => ptPack_double_lt _
  have hsddec : ∀ i < n', ∀ j < n', ∀ k < n', ∀ l < n', sd i + sd j = sd k + sd l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    have hinjf : Set.InjOn (fun σ : ℕ => ((n + σ : ℕ) : ZMod L)) {σ | σ < n'} := by
      intro i hi j hj hij
      have hi' : n + i < L := by have : i < n' := hi; omega
      have hj' : n + j < L := by have : j < n' := hj; omega
      have := (ZMod.natCast_eq_natCast_iff' (n + i) (n + j) L).1 hij
      rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
      omega
    intro i hi j hj k hk l hl h
    exact labelPt_decode h2L (fun σ : ℕ => ((n + σ : ℕ) : ZMod L)) {σ | σ < n'} hinjf
      hi hj hk hl (ptPack_add_decode h)
  obtain ⟨g0, hg0⟩ := H p hp hp3 n 0 K hn (by omega) (by omega) hK n n (2 * n) n (by omega)
    (by omega) (dj _ _ _ _ (Or.inl (by omega))) (dj _ _ _ _ (Or.inl (by omega)))
    (dj _ _ _ _ (Or.inl (by omega)))
    1 1 1 2 1 (fun _ => 0) le_rfl (by omega) le_rfl le_rfl le_rfl one_pos (by norm_num)
    (fun _ _ => by norm_num) (fun i hi j hj k hk l hl _ => by omega)
  obtain ⟨g1, hg1⟩ := H p hp hp3 n n K hn (by omega) (by omega) hK (2 * n + n') n₃ 0 n
    (by omega) (by omega) (dj _ _ _ _ (Or.inl (by omega))) (dj _ _ _ _ (Or.inr (by omega)))
    (dj _ _ _ _ (Or.inr (by omega)))
    n' (4 * L) K' 3 (4 * L ^ 2) sd (by omega) le_rfl (by omega) hK' (by norm_num)
    (by positivity) (by nlinarith) hsdlt hsddec
  obtain ⟨gu, hgu⟩ := H L hLp hL3 n₃ (2 * n + n') K₃ hn₃ (by omega) (by omega) hK₃ 0 n n n
    (by omega) (by omega) (dj _ _ _ _ (Or.inr (by omega))) (dj _ _ _ _ (Or.inr (by omega)))
    (dj _ _ _ _ (Or.inl (by omega)))
    1 1 1 2 1 (fun _ => 0) le_rfl (by omega) le_rfl le_rfl le_rfl one_pos (by norm_num)
    (fun _ _ => by norm_num) (fun i hi j hj k hk l hl _ => by omega)
  set D := 32 * p * (4 * L * P) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W (n + 1) p (4 * L * P) hW3 hD
  refine ⟨max (max (max g0 g1) gu) h₁, fun h hh => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨⟨G0, G1⟩, GU⟩, B⟩ := hh
  obtain ⟨b1, b2, b3, b4⟩ := hb h B
  obtain ⟨c1, c2, c3, c4⟩ := hb (h + W) (by omega)
  simp only [← hDdef] at b1 b2 b3 b4 c1 c2 c3 c4
  set X := 2 ^ h / D with hX
  set X1 := 2 ^ (h + W) / D with hX1
  set X2 := 2 ^ (h + W + W) / D with hX2
  have hmul1 : X * 2 ^ W ≤ X1 := X0_mul_le D h W hD
  have hmul2 : X1 * 2 ^ W ≤ X2 := X0_mul_le D (h + W) W hD
  set U := 16 * p ^ 2 * P ^ 2 with hUdef
  set Aq1 := 4 ^ h / (U * (4 * L ^ 2)) + 1 with hAq1
  set Aq2 := 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * L ^ 2)) + 1 with hAq2
  have hn4' : n ≤ 4 ^ W := by omega
  have hn₃4 : n₃ ≤ 4 ^ W := by omega
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data_two W n n X X X1 Aq1 hn4' (le_trans (Nat.le_succ n) b1)
      (le_trans (Nat.le_succ n) b2) hmul1 b3 b4
  obtain ⟨shift2, m2, wordE2, idxE2, levE2, τ2, hsh2, hlev2, hidx2, hdist2, hcomp2, hτr2,
      hτsep2⟩ :=
    exists_boundary_data_two W n n₃ X1 X1 X2 Aq2 hn₃4 (le_trans (Nat.le_succ n) c1)
      (le_trans hn₃n c2) hmul2 c3 c4
  have hDeq : 32 * p * P * (4 * L) = D := by rw [hDdef]; ring
  have hDeq1 : 32 * L * P * 1 ≤ D := by rw [hDdef]; nlinarith
  have hXpos : 0 < X := by
    obtain ⟨hstep, -⟩ := stepFun_spec (le_trans (Nat.le_succ n) b1)
    have q := hstep 0 (by omega)
    omega
  have hX1pos : 0 < X1 := by
    obtain ⟨hstep, -⟩ := stepFun_spec (le_trans (Nat.le_succ n) c1)
    have q := hstep 0 (by omega)
    omega
  have hX2pos : 0 < X2 := by
    obtain ⟨hstep, -⟩ := stepFun_spec (le_trans hn₃n c2)
    have q := hstep 0 (by omega)
    omega
  -- the enumerations of the old inputs
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set ordOf2 : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m2 ∧ wordE2 k = w ∧ idxE2 k = x then h.choose else 0 with hordOf2
  have hord2 : ∀ k < m2, ordOf2 (wordE2 k) (idxE2 k) = k := by
    intro k hk
    have hex : ∃ k', k' < m2 ∧ wordE2 k' = wordE2 k ∧ idxE2 k' = idxE2 k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf2 (wordE2 k) (idxE2 k) = hex.choose := by simp only [hordOf2, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist2 _ q1 _ hk q2 q3
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
  have hsh' : ∀ i < n, ∀ w, shift' i w ≤ X ^ 2 := by
    intro i hi w
    simp only [hshift', hi, ite_true]
    exact hsh i hi w
  set shiftT : ℕ → ℕ → ℕ := fun i w => if i < n then shift2 i w else 0 with hshiftT
  have hshT : ∀ i w, shiftT i w ≤ (2 ^ (h + W) / (32 * p * P * (4 * L))) ^ 2 := by
    intro i w
    rw [hDeq, ← hX1]
    by_cases hi : i < n
    · simp only [hshiftT, hi, ite_true]
      exact hsh2 i hi w
    · simp only [hshiftT, hi, ite_false]
      exact Nat.zero_le _
  -- the three stages of `exists_sec_stage`
  obtain ⟨s0, s_h, s_W, s_n, s_S, s_T, s_P, s_M, s_Z, s_ε, -, -, -, s_U, s_X, s_rad, s_dir,
      s_lab, -, -, -, off1, -, s_jL, s_jA, s_jS, s_sec, s_b, s_ρ, -⟩ :=
    hg0 h G0 (fun _ _ => 0) (fun g j k => τ g (j - n) k) ordOf (fun _ _ => Nat.zero_le _)
  obtain ⟨t, t_h, t_W, t_n, t_S, t_T, t_P, t_M, -, t_ε, -, t_Cv, t_sh, t_U, t_X, t_rad, t_dir,
      t_lab, t_step, t_stepP, t_frac, offt1, offt2, t_jL, t_jA, t_jS, t_sec, t_b, t_ρ, t_Aq⟩ :=
    hg1 (h + W) (by omega) shiftT (fun g j k => τ2 (g - n) (j - (2 * n + n')) k) ordOf2 hshT
  obtain ⟨u0, u0_h, u0_W, u0_n, u0_S, u0_T, u0_P, u0_M, u0_Z, u0_ε, -, u0_Cv, -, u0_U, u0_X,
      u0_rad, u0_dir, u0_lab, -, -, -, -, offu2, u0_jL, u0_jA, u0_jS, u0_sec, u0_b, u0_ρ, -⟩ :=
    hgu (h + W + W) (by omega) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ _ => Nat.zero_le _)
  -- the line position of the first stage
  obtain ⟨hstep, hinj⟩ := stepFun_spec (le_trans (Nat.le_succ n) b1)
  have hXD : X * D ≤ 2 ^ h := Nat.div_mul_le_self _ _
  have hsq : X * D * (X * D) ≤ 4 ^ h := by
    have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul hXD hXD
  have hUD : 10 * (U * (4 * L ^ 2)) ≤ D * D := by
    have : D * D = 256 * (U * (4 * L ^ 2)) := by rw [hDdef, hUdef]; ring
    omega
  have hbig : 10 * (X * X) * (U * (4 * L ^ 2)) ≤ 4 ^ h := by
    calc 10 * (X * X) * (U * (4 * L ^ 2)) = (X * X) * (10 * (U * (4 * L ^ 2))) := by ring
      _ ≤ (X * X) * (D * D) := Nat.mul_le_mul_left _ hUD
      _ = X * D * (X * D) := by ring
      _ ≤ 4 ^ h := hsq
  have s_U' : s0.U₂ = U := by rw [s_U, mul_one]
  have hUh : s0.U₂ * (4 * L ^ 2) ≤ 4 ^ s0.h := by
    rw [s_U', s_h]
    refine le_trans ?_ hbig
    have : 0 < X * X := Nat.mul_pos hXpos hXpos
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hup : ∀ i < s0.n, ∀ w : ℕ, ∀ x < X, 2 * (stepFun n X i * x + shift' i w) <
      4 ^ s0.h / (s0.U₂ * (4 * L ^ 2)) + 1 := by
    intro i hi w x hx
    rw [s_n] at hi
    rw [s_U', s_h]
    have hUpos : 0 < U := by positivity
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hbig
    have h1 : stepFun n X i * x ≤ 4 * (X * X) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul (hstep i hi).2.2 hx.le
    have h2 := hsh' i hi w
    rw [sq] at h2
    omega
  have hvol1 : 2 ^ h ≤ 512 * K * (n * 1 * X * P * L) := by
    have h1 : 2 ^ h < (X + 1) * D := (div_bounds (2 ^ h) D hD).2
    have h2 : (X + 1) * D ≤ 2 * X * D := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * X * D = 256 * (p * (X * P * L)) := by rw [hDdef]; ring
    have h4 : p * (X * P * L) ≤ K * n * (X * P * L) := Nat.mul_le_mul_right _ hK
    have h5 : 512 * K * (n * 1 * X * P * L) = 512 * (K * n * (X * P * L)) := by ring
    omega
  have hvol2 : n * 1 * X * P * L ≤ 512 * K * 2 ^ h := by
    have h1 : n * 1 * X * P * L ≤ X * D := by
      have e1 : n * 1 * X * P * L = n * (X * P * L) := by ring
      have e2 : X * D = 128 * p * (X * P * L) := by rw [hDdef]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ h ≤ 512 * K * 2 ^ h := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hCvpos : (0 : ℝ) < 512 * (K : ℝ) := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    positivity
  have hnL : 0 + s0.n ≤ L := by rw [s_n]; omega
  have hX0le : X ≤ s0.X0 := by
    rw [s_X]
    refine Nat.div_le_div_left ?_ (by positivity)
    have e : D = 32 * p * P * 1 * (4 * L) := by rw [hDdef]; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by omega)
  set s : Stage := s0.addLine s_T s_jL s_jA s_jS 0 L hnL X (stepFun n X) shift'
    (512 * (K : ℝ)) hCvpos hXpos hX0le
    (by rw [s_n]; exact fun i hi => (hstep i hi).2.1.le)
    (by
      rw [s_n]
      exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
        (fun e => hij (hinj i hi j hj e)))
    hUh hup
    (by rw [s_h, s_n, s_S, s_P]; exact_mod_cast hvol1)
    (by rw [s_h, s_n, s_S, s_P]; exact_mod_cast hvol2) with hs
  have hcore : LayoutCore p P M d 0 s0 :=
    { hP := s_P, hM := s_M, hS := s_S, hT := s_T, hU := s_U', hrad := s_rad.trans (by
        funext k
        simp only [secRad, simpleRad]
        split_ifs <;> rfl),
      hdir := s_dir,
      hlab := s_lab, hjL := s_jL, hjA := s_jA, hjS := s_jS,
      hsec := fun i => congrFun s_sec i, hb := s_b, hρ := by rw [s_ρ, s_W] }
  have hLay : LineLayout p P M d 0 L s :=
    Stage.addLine_lineLayout s0 _ _ _ _ 0 L _ X _ _ _ _ _ _ _ _ _ _ _ _ hcore
  have hfrac : s.frac = 1 / n + 1 / n + 2 * ε := by
    have e : s.frac = 1 / s0.n + (if s0.S = 1 then (0 : ℝ) else 1 / s0.S) + 1 / s0.n +
        2 * s0.ε := rfl
    rw [e, s_n, s_S, s_ε]
    simp
  have sh : s.h = h := s_h
  have sW : s.W = W := s_W
  have sn : s.n = n := s_n
  have sP : s.P = P := hLay.hP
  have sM : s.M = M := hLay.hM
  have sX : s.X0 = X := rfl
  have sstep : s.step = stepFun n X := rfl
  have sshift : ∀ i < n, s.shift i = shift i := by
    intro i hi
    funext w
    show shift' i w = shift i w
    simp only [hshift', hi, ite_true]
  have sAq : s.Aq = 4 ^ h / (U * (4 * L ^ 2)) + 1 := by
    show 4 ^ s0.h / (s0.U₂ * (4 * L ^ 2)) + 1 = _
    rw [s_h, s_U']
  have sU : s.U₂ = U * (4 * L ^ 2) := hLay.hU
  -- the line position of the third stage
  obtain ⟨hstepU, hinjU⟩ := stepFun_spec (le_trans hn₃n c2)
  have hXD2 : X2 * D ≤ 2 ^ (h + W + W) := Nat.div_mul_le_self _ _
  have hsq2 : X2 * D * (X2 * D) ≤ 4 ^ (h + W + W) := by
    have h4 : (4 : ℕ) ^ (h + W + W) = 2 ^ (h + W + W) * 2 ^ (h + W + W) := by
      rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul hXD2 hXD2
  set U' := 16 * L ^ 2 * P ^ 2 * 1 with hU'
  have hUD2 : 10 * (U' * (4 * p ^ 2)) ≤ D * D := by
    have : D * D = 256 * (U' * (4 * p ^ 2)) := by rw [hDdef, hU']; ring
    omega
  have hbig2 : 10 * (X2 * X2) * (U' * (4 * p ^ 2)) ≤ 4 ^ (h + W + W) := by
    calc 10 * (X2 * X2) * (U' * (4 * p ^ 2)) = (X2 * X2) * (10 * (U' * (4 * p ^ 2))) := by ring
      _ ≤ (X2 * X2) * (D * D) := Nat.mul_le_mul_left _ hUD2
      _ = X2 * D * (X2 * D) := by ring
      _ ≤ 4 ^ (h + W + W) := hsq2
  have hUhU : u0.U₂ * (4 * p ^ 2) ≤ 4 ^ u0.h := by
    rw [u0_U, u0_h]
    refine le_trans ?_ hbig2
    have : 0 < X2 * X2 := Nat.mul_pos hX2pos hX2pos
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hupU : ∀ i < u0.n, ∀ w : ℕ, ∀ x < X2, 2 * (stepFun n₃ X2 i * x + (fun _ _ => 0) i w) <
      4 ^ u0.h / (u0.U₂ * (4 * p ^ 2)) + 1 := by
    intro i hi w x hx
    rw [u0_n] at hi
    rw [u0_U, u0_h]
    have hUpos : 0 < U' := by positivity
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hbig2
    have h1 : stepFun n₃ X2 i * x ≤ 4 * (X2 * X2) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul (hstepU i hi).2.2 hx.le
    show 2 * (stepFun n₃ X2 i * x + 0) ≤ _
    omega
  have hvolU1 : 2 ^ u0.h ≤ 512 * (K₃ : ℝ) * ((u0.n : ℝ) * u0.S * X2 * u0.P * p) := by
    have h1 : 2 ^ (h + W + W) < (X2 + 1) * D := (div_bounds (2 ^ (h + W + W)) D hD).2
    have h2 : (X2 + 1) * D ≤ 2 * X2 * D := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * X2 * D = 256 * (L * (X2 * P * p)) := by rw [hDdef]; ring
    have h4 : L * (X2 * P * p) ≤ K₃ * n₃ * (X2 * P * p) := Nat.mul_le_mul_right _ hK₃
    have h5 : 512 * K₃ * (n₃ * 1 * X2 * P * p) = 512 * (K₃ * n₃ * (X2 * P * p)) := by ring
    have h6 : 2 ^ (h + W + W) ≤ 512 * K₃ * (n₃ * 1 * X2 * P * p) := by omega
    rw [u0_h, u0_n, u0_S, u0_P]
    exact_mod_cast h6
  have hvolU2 : (u0.n : ℝ) * u0.S * X2 * u0.P * p ≤ 512 * (K₃ : ℝ) * 2 ^ u0.h := by
    have h1 : n₃ * 1 * X2 * P * p ≤ X2 * D := by
      have e1 : n₃ * 1 * X2 * P * p = n₃ * (X2 * P * p) := by ring
      have e2 : X2 * D = 128 * L * (X2 * P * p) := by rw [hDdef]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ (h + W + W) ≤ 512 * K₃ * 2 ^ (h + W + W) := Nat.le_mul_of_pos_left _ (by omega)
    have h6 : n₃ * 1 * X2 * P * p ≤ 512 * K₃ * 2 ^ (h + W + W) := by omega
    rw [u0_h, u0_n, u0_S, u0_P]
    exact_mod_cast h6
  have hCv₃pos : (0 : ℝ) < 512 * (K₃ : ℝ) := by
    have : (0 : ℝ) < K₃ := by exact_mod_cast hK₃pos
    positivity
  have hnu : n + u0.n ≤ p := by rw [u0_n]; omega
  have hX0leU : X2 ≤ u0.X0 := by
    rw [u0_X]
    exact Nat.div_le_div_left hDeq1 (by positivity)
  set u1 : Stage := u0.addLine u0_T u0_jL u0_jA u0_jS n p hnu X2 (stepFun n₃ X2)
    (fun _ _ => 0) (512 * (K₃ : ℝ)) hCv₃pos hX2pos hX0leU
    (by rw [u0_n]; exact fun i hi => (hstepU i hi).2.1.le)
    (by
      rw [u0_n]
      exact fun i hi j hj hij => (Nat.coprime_primes (hstepU i hi).1 (hstepU j hj).1).2
        (fun e => hij (hinjU i hi j hj e)))
    hUhU hupU hvolU1 hvolU2 with hu1
  set u : Stage := u1.swapLabel rfl u0_jL u0_jA u0_jS with hu
  -- the younger stage
  have htU : t.U₂ = s.U₂ := by rw [t_U, sU]
  have htrad : t.rad = lineRad p P L := by
    rw [t_rad]
    funext k
    unfold secRad lineRad simpleRad
    split_ifs <;> first | rfl | omega
  have hXtX1 : t.X0 = X1 := by
    rw [t_X, hX1, hDdef]
    congr 1
  obtain ⟨hstep1, -⟩ := stepFun_spec (le_trans (Nat.le_succ n) b2)
  have tstep : t.step = stepFun n X1 := by rw [t_step, hXtX1]
  have hdig2 : ∀ (w : Stage) (ν : w.Mk), w.Valid ν → 2 < w.T → w.rad 2 = 1 → w.digit ν 2 = 0 := by
    intro w ν hν h2 h1
    have := w.digit_double_lt hν 2 h2
    omega
  have ht3 : ∀ ν : t.Mk, t.digit ν 3 = sd ν.1.2.1 := by
    intro ν
    have := t.digit_jS ν
    rw [t_jS] at this
    rw [this, t_sec]
  have htrad2 : t.rad 2 = 1 := by rw [htrad]; simp [lineRad, simpleRad]
  have htT : t.T = 4 := t_T
  have htchoice : ∀ (ν : t.Mk), t.Valid ν → ∀ k : Fin t.T, ν.2.2.2.2 k = 0 := by
    rintro ν ⟨a, -, hν⟩ k
    have := (t.mem_marks.1 hν).2.2.2.2.2 k
    rw [t_b] at this
    omega
  have hty : YoungerStage p s.P s.M d n 1 s.U₂ (lineRad p P L) 4 t (fun _ => 0) (Stage.lineOth t) :=
    { hP := t_P.trans sP.symm
      hM := t_M.trans sM.symm
      hsec := by
        intro ν ν' hν hν' _ hoth
        have h3 := hoth 3 (by norm_num) (by norm_num)
        rw [Stage.lineOth_of_valid hν, Stage.lineOth_of_valid hν', ht3, ht3] at h3
        have q : ν.1.2.1 < n' := by
          obtain ⟨a, -, h⟩ := hν
          exact t_S ▸ (t.mem_marks.1 h).2.1
        have q' : ν'.1.2.1 < n' := by
          obtain ⟨a, -, h⟩ := hν'
          exact t_S ▸ (t.mem_marks.1 h).2.1
        rcases hsddec _ q _ q _ q' _ q' (by rw [h3]) with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
      hdir := t_dir
      hρ := by rw [t_ρ, t_W, sM]
      hU := by
        rw [sU]
        simp [lineRad, simpleRad, Finset.prod_range_succ, hUdef]
        left; ring
      hoth := by
        intro ν k h2 h4
        by_cases hν : t.Valid ν
        · rw [Stage.lineOth_of_valid hν]
          have := t.digit_double_lt hν k (by rw [htT]; exact h4)
          rwa [htrad] at this
        · have h0 : Stage.lineOth t ν = 0 := by simp [Stage.lineOth, hν]
          rw [h0]
          have : 0 < lineRad p P L k := by
            unfold lineRad simpleRad
            split_ifs <;> positivity
          simpa using this
      hval := by
        intro ν hν
        have h0 : t.digit ν 0 = ptPack p (labelPt (((n + ν.1.1 : ℕ)) : ZMod p)) := by
          have := t.digit_jL ν; rw [t_jL] at this; rw [this, t_lab]
        have h1 : t.digit ν 1 = ptPack t.P (t.pt ν) := by
          have := t.digit_jA ν; rwa [t_jA] at this
        have hlow : t.lower ν = lowerOf (lineRad p P L) 4 p t.P (((n + ν.1.1 : ℕ)) : ZMod p)
            (t.pt ν) (Stage.lineOth t ν) := by
          unfold Stage.lower lowerOf
          rw [htrad, Stage.lineOth_of_valid hν]
          refine Eq.trans (congrArg (pack (lineRad p P L) (t.digit ν)) htT) ?_
          simp [pack, lowerDigits, h0, h1]
        rw [Stage.val_eq_newVal t n ν, hlow, htU]
      hmk := by
        intro a a' ν ν' ha ha' hν hν' h1 h2 h3 h4 h5 _ hoth
        have hv : t.Valid ν := ⟨a, ha, hν⟩
        have hv' : t.Valid ν' := ⟨a', ha', hν'⟩
        have h6 := hoth 3 (by norm_num) (by norm_num)
        rw [Stage.lineOth_of_valid hv, Stage.lineOth_of_valid hv', ht3, ht3] at h6
        have q : ν.1.2.1 < n' := t_S ▸ (t.mem_marks.1 hν).2.1
        have q' : ν'.1.2.1 < n' := t_S ▸ (t.mem_marks.1 hν').2.1
        have hσ : ν.1.2.1 = ν'.1.2.1 := by
          rcases hsddec _ q _ q _ q' _ q' (by rw [h6]) with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
        have hch : ν.2.2.2.2 = ν'.2.2.2.2 := by
          funext k
          rw [htchoice ν hv k, htchoice ν' hv' k]
        exact Prod.ext (Prod.ext h1 (Prod.ext hσ (Fin.ext h2))) (Prod.ext h3 (Prod.ext h4
          (Prod.ext h5 hch))) }
  -- decoding of the positions above the plane
  have hdec : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), s.Valid μ → s.Valid μ' → t.Valid ν → t.Valid ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      (∀ k, 2 ≤ k → k < 4 → Stage.lineOth s μ k + Stage.lineOth t ν k = Stage.lineOth s μ' k + Stage.lineOth t ν' k) →
      ∀ k, 2 ≤ k → k < 4 → Stage.lineOth s μ k = Stage.lineOth s μ' k ∧ Stage.lineOth t ν k = Stage.lineOth t ν' k := by
    intro μ μ' ν ν' hμ hμ' hν hν' e1 _ hsum k h2 h4
    have h3 := hsum 3 (by norm_num) (by norm_num)
    rw [Stage.lineOth_of_valid hμ, Stage.lineOth_of_valid hμ', Stage.lineOth_of_valid hν,
      Stage.lineOth_of_valid hν'] at h3 ⊢
    have hk : k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl
    · rw [Stage.LineLayout_digit2 hLay, Stage.LineLayout_digit2 hLay,
        hdig2 t ν hν (by omega) htrad2, hdig2 t ν' hν' (by omega) htrad2]
      exact ⟨rfl, rfl⟩
    have hi : μ.1.1 < n := by
      obtain ⟨a, -, h⟩ := hμ
      exact sn ▸ (s.mem_marks.1 h).1
    have q : ν.1.2.1 < n' := by
      obtain ⟨a, -, h⟩ := hν
      exact t_S ▸ (t.mem_marks.1 h).2.1
    have q' : ν'.1.2.1 < n' := by
      obtain ⟨a, -, h⟩ := hν'
      exact t_S ▸ (t.mem_marks.1 h).2.1
    have hx := Stage.LineLayout_digit_lt hLay hμ
    have hx' := Stage.LineLayout_digit_lt hLay hμ'
    set x := μ.2.2.2.2 ⟨3, by rw [hLay.hT]; omega⟩ with hxd
    set x' := μ'.2.2.2.2 ⟨3, by rw [hLay.hT]; omega⟩ with hxd'
    have ex : s.digit μ 3 = Stage.lineDigit L (0 + μ.1.1) x := Stage.LineLayout_digit3 hLay μ
    have ex' : s.digit μ' 3 = Stage.lineDigit L (0 + μ.1.1) x' := by
      rw [e1]; exact Stage.LineLayout_digit3 hLay μ'
    rw [ex, ex', ht3, ht3] at h3 ⊢
    have key := ptPack_add_decode (p := L) h3
    have k1 := congrArg Prod.fst key
    have k2 := congrArg Prod.snd key
    simp only [labelPt, Prod.fst_add, Prod.snd_add] at k1 k2
    have hm : (((n + ν.1.2.1 : ℕ)) : ZMod L) ≠ (((n + ν'.1.2.1 : ℕ)) : ZMod L) →
        (((n + ν.1.2.1 : ℕ)) : ZMod L) + (((n + ν'.1.2.1 : ℕ)) : ZMod L) ≠
          (((0 + μ.1.1 : ℕ)) : ZMod L) := by
      intro _ h
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    obtain ⟨e3, e4⟩ := line_label_decode k1 k2 hm
    have hxx : x = x' := by
      have := congrArg ZMod.val e4
      rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hx'] at this
    have hσ : ν.1.2.1 = ν'.1.2.1 := by
      have := congrArg ZMod.val e3
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      omega
    rw [hxx, hσ]
    exact ⟨rfl, rfl⟩
  have tW : t.W = s.W := by rw [t_W, sW]
  have tn : t.n = s.n := by rw [t_n, sn]
  have hst : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν' := by
    intro μ μ' ν ν' hc hc' hsum
    have : Fact s.P.Prime := ⟨s.hP⟩
    have hdetq : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
        det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
      intro q _ e
      subst e
      exact fun i hi j hj hij => hdet i (by omega) j (by omega) hij
    have hXD1 : X1 * (128 * p * P * L) ≤ 2 ^ (h + W) := by
      have e : 128 * p * P * L = D := by rw [hDdef]; ring
      rw [e, hX1]
      exact Nat.div_mul_le_self _ _
    refine Stage.crs_inj_prime s t p 0 n hp3 d (lineRad p P L) 4 (Stage.lineOth s) (Stage.lineOth t)
      (by
        have key : ∀ (a b : ℕ) [Fact a.Prime], a = P → b = M →
            OlderStage p a b d 0 (lineRad p a L) 4 s (Stage.lineOth s) →
            OlderStage p a b d 0 (lineRad p P L) 4 s (Stage.lineOth s) := by
          intro a b _ ea eb h
          subst ea
          exact h
        exact key _ _ sP sM (by
          have h' : LineLayout p s.P s.M d 0 L s := by rwa [sP, sM]
          exact h'.older))
      hty hdec tW tn (by rw [sn]; omega) (by rw [sn]; omega)
      (by rw [sn]; exact dj _ _ _ _ (Or.inl (by omega))) (hdetq _ sP) s.X0 le_rfl (128 * p * P * L) X1 ?_ ?_
      (by rw [sh, sW]; exact hXD1) (by rw [sX]; exact b3) ?_ ?_ ?_ ?_ hXtX1.le
      m wordE idxE levE τ (by rw [sW]; exact hlev) (by rw [sX]; exact hidx) hdist
      (by rw [sW, sX]; exact hcomp) (by rw [sn]; exact hτr) ?_ ?_ ?_ hc hc' hsum
    · rw [sU, hUdef]
      have e1 : (128 * p * P * L) * (128 * p * P * L) = 16384 * (p ^ 2 * P ^ 2 * L ^ 2) := by ring
      have e2 : 64 * (16 * p ^ 2 * P ^ 2 * (4 * L ^ 2)) = 4096 * (p ^ 2 * P ^ 2 * L ^ 2) := by ring
      omega
    · rw [sh, sW, ← htU]
      have := t.hAq_ge
      rwa [t_h] at this
    · rw [sn, sstep, sX]
      exact fun i hi => ⟨(hstep i hi).1.pos, (hstep i hi).2.2⟩
    · rw [sn, tstep]
      exact hstep1
    · rw [sn, sX]
      intro i hi w
      rw [sshift i hi]
      exact hsh i hi w
    · intro j _ w
      rw [t_sh]
      have q := hshT j w
      have e : 2 ^ (h + W) / (32 * p * P * (4 * L)) = X1 := by rw [hX1, ← hDeq]
      rwa [e] at q
    · rw [sn, tstep, sstep]
      intro i hi j hj k hk k' hk' hne hobs
      rw [sshift i hi, sAq] at hobs
      exact hτsep i hi j hj k hk k' hk' hne hobs
    · rw [sn]
      intro i hi j hj k hk z
      have := off1 i hi 0 one_pos (n + j) (by omega) (by omega) (wordE k) (idxE k) z
      rw [hord k hk] at this
      simp only [Nat.zero_add, Nat.add_sub_cancel_left] at this
      exact this
    · intro j hj σ hσ i hi w x z
      rw [tn, sn] at hj
      rw [t_S] at hσ
      rw [sn] at hi
      exact offt2 j hj σ hσ (0 + i) (by omega) (by omega) w x z

  -- the third stage
  have hu0rad : u0.rad = simpleRad L P := u0_rad.trans (by
    funext k
    simp only [secRad, simpleRad]
    split_ifs <;> rfl)
  have uh : u.h = h + W + W := u0_h
  have uW : u.W = W := u0_W
  have un : u.n = n₃ := u0_n
  have uS : u.S = 1 := u0_S
  have uP : u.P = P := u0_P
  have uM : u.M = M := u0_M
  have uX : u.X0 = X2 := rfl
  have ustep : u.step = stepFun n₃ X2 := rfl
  have uU : u.U₂ = 16 * L ^ 2 * P ^ 2 * (4 * p ^ 2) := by
    show u0.U₂ * (4 * p ^ 2) = _
    rw [u0_U, hU', mul_one]
  have hUeq : u.U₂ = t.U₂ := by rw [uU, t_U]; ring
  have urad1 : u1.rad = lineRad L P p := by
    funext k
    show (if k = 3 then 4 * p ^ 2 else u0.rad k) = lineRad L P p k
    rw [hu0rad]
    rfl
  have urad : u.rad = lineRad p P L := by
    funext k
    show u1.rad (Equiv.swap 0 3 k) = lineRad p P L k
    rw [urad1]
    by_cases h0 : k = 0
    · subst h0
      simp [lineRad, simpleRad]
    · by_cases h3 : k = 3
      · subst h3
        simp [lineRad, simpleRad]
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h3]
        simp [lineRad, simpleRad, h3, h0]
  have u1b : ∀ k, u1.b k = if k = 3 then p else 1 := fun k => rfl
  have ub0 : u.b 0 = p := by
    show u1.b (Equiv.swap 0 3 0) = p
    rw [Equiv.swap_apply_left]
    simp [u1b]
  have ubk : ∀ k, k ≠ 0 → u.b k = 1 := by
    intro k hk
    by_cases h3 : k = 3
    · subst h3
      show u1.b (Equiv.swap 0 3 3) = 1
      rw [Equiv.swap_apply_right]
      simp [u1b]
    · show u1.b (Equiv.swap 0 3 k) = 1
      rw [Equiv.swap_apply_of_ne_of_ne hk h3]
      simp [u1b, h3]
  have tshift : ∀ i < n, t.shift i = shift2 i := by
    intro i hi
    rw [t_sh]
    funext w
    simp only [hshiftT, hi, ite_true]
  have hshT1 : ∀ i w, t.shift i w ≤ X1 ^ 2 := by
    intro i w
    rw [t_sh]
    have q := hshT i w
    have e : 2 ^ (h + W) / (32 * p * P * (4 * L)) = X1 := by rw [hX1, ← hDeq]
    rwa [e] at q
  have hDD : 64 * t.U₂ ≤ D * D := by
    rw [htU, sU, hUdef]
    have e1 : D * D = 16384 * (p ^ 2 * P ^ 2 * L ^ 2) := by rw [hDdef]; ring
    have e2 : 64 * (16 * p ^ 2 * P ^ 2 * (4 * L ^ 2)) = 4096 * (p ^ 2 * P ^ 2 * L ^ 2) := by ring
    omega
  have hut : ∀ (μ μ' : t.Mk) (ν ν' : u.Mk), Stage.Crs t u μ ν → Stage.Crs t u μ' ν' →
      t.val μ + u.val ν = t.val μ' + u.val ν' → μ = μ' ∧ ν = ν' := by
    intro μ μ' ν ν' hc hc' hsum
    have tstep' : t.step = stepFun n X1 := tstep
    have hdetq' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < Nd, ∀ j < Nd, i ≠ j →
        det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
      intro q _ e
      subst e
      exact hdet
    refine Stage.crs_inj_leave t u p L n (2 * n + n') Nd d hL3 h4n (by rw [un]; omega)
      (by rw [t_S]; omega) (by rw [un]; omega) t_n (by rw [uS]) (uP.trans t_P.symm)
      (uM.trans t_M.symm) hUeq t_T rfl (by rw [t_P]; exact htrad) (by rw [t_P]; exact urad) t_jL t_jA t_jS rfl u0_jA u0_jS
      t_lab (fun σ => congrFun t_sec σ) (fun j => u0_lab j) t_b ub0 ubk (fun j c => rfl)
      t_dir (fun j => u0_dir j)
      (by rw [t_ρ, t_M, t_W]) (by show u0.ρ = _; rw [u0_ρ, t_M, uW]) (by rw [t_W, uW])
      (by rw [un]; omega) (by omega) (hdetq' _ t_P) D X2 hDD
      (calc 4 ^ (t.h + t.W) = 4 ^ u.h := by rw [t_h, t_W, uh]
        _ ≤ u.U₂ * u.Aq := u.hAq_ge
        _ = t.U₂ * u.Aq := by rw [hUeq])
      (by rw [t_h, t_W]; exact hXD2) (by rw [hXtX1]; exact c3)
      (by
        rw [tstep', hXtX1]
        exact fun i hi => ⟨(hstep1 i hi).1.pos, (hstep1 i hi).2.2⟩)
      (by rw [un, ustep]; exact hstepU)
      (by
        intro i hi w
        rw [hXtX1]
        exact hshT1 i w)
      (fun j _ w => Nat.zero_le _) (by rw [uX]) m2 wordE2 idxE2 levE2 τ2
      (by rw [t_W]; exact hlev2) (by rw [hXtX1]; exact hidx2) hdist2
      (by rw [t_W, hXtX1]; exact hcomp2) (by rw [un]; exact hτr2)
      (by
        rw [un, tstep', ustep]
        intro i hi j hj k hk k' hk' hne hobs
        rw [tshift i hi, t_Aq] at hobs
        exact hτsep2 i hi j hj k hk k' hk' hne hobs)
      (by
        intro i hi σ hσ j hj k hk z
        rw [t_S] at hσ
        rw [un] at hj
        have := offt1 i hi σ hσ (2 * n + n' + j) (by omega) (by omega) (wordE2 k) (idxE2 k) z
        rw [hord2 k hk] at this
        simpa only [Nat.add_sub_cancel_left] using this)
      (by
        intro j hj i hi w x z
        rw [un] at hj
        exact offu2 j hj 0 (by omega) (n + i) (by omega) (by omega) w x z) hc hc' hsum
  have hfracT : t.frac = 1 / n + 1 / n' + 2 * ε := by
    rw [t_frac]
    have : n' ≠ 1 := by omega
    simp [this]
  have hfracU : u.frac = 1 / n₃ + 1 / n₃ + 2 * ε := by
    have e : u.frac = 1 / u0.n + (if u0.S = 1 then (0 : ℝ) else 1 / u0.S) + 1 / u0.n +
        2 * u0.ε := rfl
    rw [e, u0_n, u0_S, u0_ε]
    simp
  exact ⟨s, t, u, ⟨sh, sW, sn, hLay.hS, rfl, hfrac⟩, ⟨t_h, t_W, t_n, t_S, t_Cv, hfracT⟩,
    ⟨uh, uW, un, uS, rfl, hfracU⟩, (fun k _ => by rw [hLay.hrad, htrad]), hst, Stage.exists_crs s t (by rw [sW]; omega)
      (by rw [t_W]; omega), (fun k _ => by rw [htrad, urad]), hut, Stage.exists_crs t u (by rw [t_W]; omega) (by rw [uW]; omega)⟩

end CillerueloQuasiSidon
