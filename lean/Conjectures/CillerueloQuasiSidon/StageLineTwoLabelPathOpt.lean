import Conjectures.CillerueloQuasiSidon.StageLinePathOpt
import Conjectures.CillerueloQuasiSidon.StageLineTwoLabelOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLabelOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLinesOpt
import Conjectures.CillerueloQuasiSidon.StageLineTwoLabelPath
import Mathlib.Tactic

/-!
# The path from a `LineStartOpt` stage to the stage with two labels and options

`exists_line_two_label_path_opt`: from every `LineStartOpt` stage `u` at a large level, the path of
`exists_line_path_from_opt` to the exchanged younger stage `s` of the insertion of the position
`4`, followed by the boundary `s → t` into the exchanged stage `t` with two labels and options
(`TwoLabelOptLayout`, secondary position `4`), which is `crs_inj_two_label_opt` carried over by
`Stage.crs_inj_swapG`. The volume constant is `2 * (128 κ K')`, with `κ` bounded.
-/

open Finset

namespace CillerueloQuasiSidon

lemma twoLabelOpt_arith64 (p κ P Q L n S E K' Rd R : ℕ) (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hEK : E ≤ K' * S) (hLE : 2 * L ≤ E) :
    64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) ≤
      (128 * κ * K' * n * S * P * (Q * R)) * (128 * κ * K' * n * S * P * (Q * R)) := by
  have h1 : 2 * L ≤ K' * S := le_trans hLE hEK
  have h2 : 4 * L ^ 2 ≤ (K' * S) ^ 2 := by nlinarith
  have h3 := opt_pq_le p κ n Rd R hκp hRd16
  have h4 : 4 * (p ^ 2 * Rd) * (4 * L ^ 2) ≤ (κ * n * R) ^ 2 * (K' * S) ^ 2 := Nat.mul_le_mul h3 h2
  have e1 : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) =
      (P ^ 2 * Q ^ 2) * (1024 * (4 * (p ^ 2 * Rd) * (4 * L ^ 2))) := by ring
  have e2 : (128 * κ * K' * n * S * P * (Q * R)) * (128 * κ * K' * n * S * P * (Q * R)) =
      (P ^ 2 * Q ^ 2) * (16384 * ((κ * n * R) ^ 2 * (K' * S) ^ 2)) := by ring
  rw [e1, e2]
  refine Nat.mul_le_mul_left _ ?_
  calc 1024 * (4 * (p ^ 2 * Rd) * (4 * L ^ 2)) ≤ 1024 * ((κ * n * R) ^ 2 * (K' * S) ^ 2) :=
        Nat.mul_le_mul_left _ h4
    _ ≤ 16384 * ((κ * n * R) ^ 2 * (K' * S) ^ 2) := Nat.mul_le_mul_right _ (by norm_num)

set_option maxHeartbeats 16000000 in
theorem exists_line_two_label_path_opt (κ : ℕ) (e W : ℕ) (hW4 : 4 ≤ W) (heW : e ≤ W) (ε : ℝ)
    (p : ℕ) [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W) (k : ℕ) (hk : 0 < k)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd) (hSec : SecPlane P M Z d W ε Hs Nd)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (S E K' cu n₃ : ℕ) (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E)
    (hEK : E ≤ K' * S) (hKS : K' * S ≤ 4 * L) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * Q)
    (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hLS : 6 * n + 2 * S ≤ L) (hcu : 3 * n ≤ cu) (hcuNd : cu + n₃ ≤ Nd)
    (het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
      ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R : ℕ) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) (A0 A1 A2 A3 A4 : ℕ → ℕ)
    (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1) (o2 : OptSteps q R k A2)
    (o3 : OptSteps q R k A3) (o4 : OptSteps q R k A4) (o01 : OptStepsPair q R k A0 A1)
    (o12 : OptStepsPair q R k A1 A2) (o23 : OptStepsPair q R k A2 A3)
    (o34 : OptStepsPair q R k A3 A4) :
    ∃ H : ℕ, ∀ j (u : Stage), LineStartOpt p κ P M Z Q d dQ W ε n K j q Rd R k lam A0 u → H ≤ u.h →
      ∀ (shiftT : ℕ → ℕ → ℕ) (τT : ℕ → ℕ → ℕ → ℝ) (ordT : ℕ → ℕ → ℕ),
      (∀ i w, shiftT i w ≤ (2 ^ (u.h + 4 * W) / (128 * κ * K' * n * S * P * (Q * R))) ^ 2) →
      ∃ (s t : Stage)
        (hs : TwoLineOptLayout p P M d (cls n j) Q L (Stage.planeDigit Q dQ) q Rd lam k R A3 s)
        (ht : TwoLabelOptLayout p P M d (cls n (j + 1)) Q L (Stage.planeDigit Q dQ) (secPts n L)
          q Rd lam k R A4 t),
        t.h = u.h + 4 * W ∧ t.W = W ∧ t.n = n ∧ t.S = S ∧ t.Z = Z ∧ t.ε = ε ∧
        t.X0 = 2 ^ (u.h + 4 * W) / (128 * κ * K' * n * S * P * (Q * R)) ∧
        t.step = stepFun n (2 ^ (u.h + 4 * W) / (128 * κ * K' * n * S * P * (Q * R))) ∧
        t.shift = shiftT ∧ t.Cv = 2 * ((128 * κ * K' : ℕ) : ℝ) ∧
        t.Aq = 4 ^ (u.h + 4 * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        t.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
          ((n / k + 1 : ℕ) : ℝ) / n ∧
        OffTo d (cls n (j + 1)) cu n₃ n S τT ordT t ∧ OffFrom d (cls n j) n n S t ∧
        Stage.Path (1024 * (κ : ℝ) * K') e u
          (t.swapG (by have := ht.hT; omega) ht.hjL ht.hjA (by have := ht.hjS; omega)) := by
  classical
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by omega
  have hPpos := (Fact.out : P.Prime).pos
  have hQpos := (Fact.out : Q.Prime).pos
  have hLpos := (Fact.out : L.Prime).pos
  have hL3 : 3 ≤ L := by omega
  have hppos : 0 < p := by omega
  have hκ0 : 0 < κ := opt_a_pos hppos hκp
  have hK'0 : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h | h
    · rw [h, zero_mul] at hEK; omega
    · exact h
  have hW3 : 3 ≤ W := by omega
  have hC := hSec.classData hHs p hp hp3 hpNd n K hn hK
  obtain ⟨H1, hpath⟩ := exists_line_path_from_opt κ e W hW3 heW ε p n K hn h3n hK hWn hn4 k hk he
    P M Z d hdet hC Q dQ hdetQ L (by omega) q Rd lam hlam R hRpos hRq hRd hκp hRd16 A0 A1 A2 A3 o0 o1 o2
    o3 o01 o12 o23
  have dj : ∀ a b la lb : ℕ, a + la ≤ b ∨ b + lb ≤ a →
      Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb)) := by
    intro a b la lb hab
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  have hxn : ∀ x, x < 3 → x * n + n ≤ 3 * n := fun x hx => by nlinarith
  have keyT : ∀ a : ℕ, a < 3 → ∀ b : ℕ, b < 3 → a ≠ b → ∃ g : ℕ, ∀ h, g ≤ h →
      ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * κ * K' * n * S * P * (Q * R))) ^ 2) →
      ∃ t : Stage, TwoLabelOptLayout p P M d (a * n) Q L (Stage.planeDigit Q dQ) (secPts n L)
        q Rd lam k R A4 t ∧
        t.h = h ∧ t.W = W ∧ t.n = n ∧ t.S = S ∧ t.Z = Z ∧ t.ε = ε ∧
        t.X0 = 2 ^ h / (128 * κ * K' * n * S * P * (Q * R)) ∧
        t.step = stepFun n (2 ^ h / (128 * κ * K' * n * S * P * (Q * R))) ∧ t.shift = shift ∧
        t.Cv = 2 * ((128 * κ * K' : ℕ) : ℝ) ∧
        t.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        t.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
          ((n / k + 1 : ℕ) : ℝ) / n ∧
        OffTo d (a * n) cu n₃ n S τ ordOf t ∧ OffFrom d (b * n) n n S t := by
    intro a ha b hb hab
    have h1 := hxn a ha
    have h2 := hxn b hb
    exact hSec.twoLabelOpt p hp hp3 κ Q L E K K' n S (a * n) cu n₃ (b * n) n dQ (secPts n L) hn
      (by omega) (by omega) (by omega) hK hcuNd (by omega) (dj _ _ _ _ (Or.inl (by omega)))
      (disjoint_Ico_class hab) (dj _ _ _ _ (Or.inr (by omega))) hS1 hSH hSE hEK hLE hEQ hRS
      (secPts_lt n L S) (secPts_dec n L S hL3 hLS) hdetQ q Rd lam hlam R k hk hRpos hRq hRd A4
      o4.hco o4.hAR o4.hAq hκp hRd16
  choose! g hg using keyT
  set D0 := 128 * κ * n * P * Q * R with hD0
  set Dt := 128 * κ * K' * n * S * P * (Q * R) with hDt
  have hD0pos : 0 < D0 := by positivity
  have hDtD : Dt = D0 * (K' * S) := by rw [hDt, hD0]; ring
  have hC1 : D0 * L ≤ Dt := by
    rw [hDtD]; exact Nat.mul_le_mul_left _ (le_trans (by omega) hEK)
  have hC2 : Dt ≤ 4 * (D0 * L) := by
    rw [hDtD]
    calc D0 * (K' * S) ≤ D0 * (4 * L) := Nat.mul_le_mul_left _ hKS
      _ = _ := by ring
  obtain ⟨h₁, harith⟩ := two_label_arith_opt W n D0 L Dt hW4 hD0pos hLpos hC1 hC2
  refine ⟨max (max H1 h₁) (g 0 1 + g 1 0 + g 2 0 + g 0 2 + g 1 2 + g 2 1), ?_⟩
  intro j u hu hH shiftT τT ordT hsh
  simp only [max_le_iff] at hH
  obtain ⟨⟨hH1, hH2⟩, hH3⟩ := hH
  have hcls : ∀ x, cls n x + n ≤ 3 * n := fun x => by
    have := Nat.mod_lt x (by norm_num : 0 < 3)
    show x % 3 * n + n ≤ 3 * n
    nlinarith
  have hcj : cls n j = j % 3 * n := rfl
  have hjm : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hab : (j + 1) % 3 ≠ j % 3 := by omega
  have hgab : g ((j + 1) % 3) (j % 3) ≤ g 0 1 + g 1 0 + g 2 0 + g 0 2 + g 1 2 + g 2 1 := by
    have h3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases h3 with h | h | h
    · have e1 : (j + 1) % 3 = 1 := by omega
      rw [e1, h]; omega
    · have e1 : (j + 1) % 3 = 2 := by omega
      rw [e1, h]; omega
    · have e1 : (j + 1) % 3 = 0 := by omega
      rw [e1, h]; omega
  -- the arithmetic
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := harith u.h hH2
  set X0s := 2 ^ (u.h + 3 * W) / (D0 * (4 * L)) with hX0s
  set Ys := 2 ^ (u.h + 2 * W) / D0 * 2 ^ W / (2 * L) with hYs
  set X1 := 2 ^ (u.h + 4 * W) / Dt with hX1
  set Aq := 4 ^ (u.h + 3 * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1
    with hAq
  obtain ⟨shiftS, m, wordE, idxE, levE, τS, hshS, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data_steps W n X0s Ys X1 Aq hn4 b1 b2 b3 b4 b5
  set ordS : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordS
  have hord : ∀ k < m, ordS (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordS (wordE k) (idxE k) = hex.choose := by simp only [hordS, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set shiftS' : ℕ → ℕ → ℕ := fun i w => if i < n then shiftS i w else 0 with hshiftS'
  have hsh' : ∀ i w, shiftS' i w ≤ X0s ^ 2 := by
    intro i w
    by_cases hi : i < n
    · simp only [hshiftS', hi, ite_true]; exact hshS i hi w
    · simp only [hshiftS', hi, ite_false]; exact Nat.zero_le _
  set τpath : ℕ → ℕ → ℕ → ℝ := fun g jj k => τS (g - cls n j) (jj - cls n (j + 1)) k with hτpath
  obtain ⟨s, hs, s_h, s_W, s_n, s_shift, s_Cv, s_frac, s_Aq, s_step, s_X, s_off, hpathu⟩ :=
    hpath j u hu hH1 shiftS' τpath ordS (by
      intro i w
      have := hsh' i w
      exact this)
  obtain ⟨t, ht, t_h, t_W, t_n, t_S, t_Z, t_ε, t_X, t_step, t_shift, t_Cv, t_Aq, t_frac, to1,
    to2⟩ := hg ((j + 1) % 3) (by omega) (j % 3) (by omega) hab (u.h + 4 * W) (by omega)
    shiftT τT ordT hsh
  have hsP : s.P = P := hs.hP
  have hsM : s.M = M := hs.hM
  have : Fact s.P.Prime := ⟨s.hP⟩
  have hs' : TwoLineOptLayout p s.P s.M d (cls n j) Q L (Stage.planeDigit Q dQ) q Rd lam k R A3 s := by
    rwa [hsP, hsM]
  have ht' : TwoLabelOptLayout p s.P s.M d (cls n (j + 1)) Q L (Stage.planeDigit Q dQ)
      (secPts n L) q Rd lam k R A4 t := by
    rwa [hsP, hsM]
  have hd : ∀ i < p, ∀ j < p, i ≠ j → ∀ x < Q, ∀ y < Q, ∀ x' < Q, ∀ y' < Q,
      Stage.planeDigit Q dQ i x + Stage.planeDigit Q dQ j y =
        Stage.planeDigit Q dQ i x' + Stage.planeDigit Q dQ j y' → x = x' ∧ y = y' :=
    fun i hi j hj hij x hx y hy x' hx' y' hy' h =>
      Stage.planeDigit_add_decode hdetQ hi hj hij hx hy hx' hy' h
  obtain ⟨hst, hinjs⟩ := stepFun_spec b1
  obtain ⟨hst', -⟩ := stepFun_spec b2
  have hXY : X0s ≤ Ys := b6
  have hX1le : X1 * Dt ≤ 2 ^ (s.h + s.W) := by
    rw [s_h, s_W, show u.h + 3 * W + W = u.h + 4 * W by ring]
    exact Nat.div_mul_le_self _ _
  have hXt : t.X0 ≤ X1 := by rw [t_X]
  have hcpc : cls n j + s.n ≤ p := by rw [s_n]; have := hcls j; omega
  have hcpc' : cls n (j + 1) + s.n ≤ p := by rw [s_n]; have := hcls (j + 1); omega
  have hjn : j % 3 ≠ (j + 1) % 3 := by omega
  have hbound : ∀ i < s.n, cls n j + i < 3 * n := by
    intro i hi; rw [s_n] at hi; have := hcls j; omega
  have hdets : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ s.P d i) (dirZ s.P d j) ≠ 0 := by
    have key : ∀ (a : ℕ) [Fact a.Prime], a = P →
        ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ a d i) (dirZ a d j) ≠ 0 := by
      intro a _ ea
      subst ea
      exact hdet
    exact key s.P hsP
  have hDD : 64 * s.U₂ ≤ Dt * Dt := by
    rw [hs.hU]
    exact twoLabelOpt_arith64 p κ P Q L n S E K' Rd R hκp hRd16 hEK hLE
  have cinj : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν' := by
    intro μ μ' ν ν' hc hc' hsum
    refine crs_inj_two_label_opt s t p (cls n j) (cls n (j + 1)) Q L (3 * n) q Rd k R hp3 d
      (Stage.planeDigit Q dQ) (secPts n L) lam hlam hk A3 A4 o3.hAc o4.hAc hRq o34.hco o3.hAR
      o4.hAR o34.hAq hs' ht' hd (fun σ => rfl)
      (by omega) (by have := hcls j; omega)
      (fun i hi σ hσ σ' hσ' hne => by
        have := hbound i hi
        omega)
      (by rw [t_W, s_W]) (by rw [t_n, s_n])
      (by rw [t_h, s_h, s_W]; ring) hcpc hcpc' (by rw [s_n]; exact disjoint_Ico_class hjn)
      hdets Ys (by rw [s_X]; exact hXY) Dt X1 hDD hX1le b4
      (fun i hi => by
        rw [s_step]
        rw [s_n] at hi
        have := hst i hi
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) this.2.1, this.2.2⟩)
      (fun j' hj' => by rw [t_step]; rw [s_n] at hj'; exact hst' j' hj')
      (fun i hi w => by
        rw [s_shift, s_X, sq]
        have : i < n := by rw [s_n] at hi; exact hi
        have h2 := hsh' i w
        rw [sq] at h2
        exact h2)
      (fun j' hj' w => by rw [t_shift]; exact hsh j' w)
      hXt m wordE idxE levE τS (by rw [s_W]; exact hlev) (by rw [s_X]; exact hidx) hdist
      (by rw [s_W, s_X]; exact hcomp) (by rw [s_n]; exact hτr)
      (fun i hi j' hj' k hk k' hk' hne hobs => by
        rw [s_n] at hi hj'
        rw [t_step, s_step, s_Aq] at hobs
        have e : s.shift i = shiftS i := by
          rw [s_shift]; funext w; simp only [hshiftS', hi, ite_true]
        rw [e] at hobs
        exact hτsep i hi j' hj' k hk k' hk' hne hobs)
      (fun i hi j' hj' k hk z => by
        rw [s_n] at hi hj'
        have := s_off i hi (cls n (j + 1) + j') (by omega) (by omega) (wordE k) (idxE k) z
        simp only [hτpath, hord k hk] at this
        have e1 : cls n j + i - cls n j = i := by omega
        have e2 : cls n (j + 1) + j' - cls n (j + 1) = j' := by omega
        rw [e1, e2] at this
        exact this)
      (fun j' hj' σ hσ i hi w x z => by
        rw [t_n] at hj'
        rw [s_n] at hi
        exact to2 j' hj' σ (by rw [← t_S]; exact hσ) (cls n j + i) (by omega) (by omega) w x z)
      hc hc' hsum
  have hTs : 4 ≤ s.T := by have := hs.hT; omega
  have hTt : 4 ≤ t.T := by have := ht.hT; omega
  have hSs : s.jS ≠ 3 := by have := hs.hjS; omega
  have hSt : t.jS ≠ 3 := by have := ht.hjS; omega
  have hstep : Stage.Step e (s.swapG hTs hs.hjL hs.hjA hSs) (t.swapG hTt ht.hjL ht.hjA hSt) := by
    refine Stage.step_of_crs e (by change t.h = s.h + s.W; omega)
      (fun k _ => by
        show s.rad (Equiv.swap 1 3 k) = t.rad (Equiv.swap 1 3 k)
        rw [hs.hrad, ht.hrad]) ?_
    intro μ μ' ν ν' hc hc' hsum
    exact Stage.crs_inj_swapG s t hTs hs.hjL hs.hjA hSs hTt ht.hjL ht.hjA hSt
      (fun k _ => by rw [ht.hrad, hs.hrad]) cinj μ μ' ν ν' hc hc' hsum
  have hκ0' : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hK'0' : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have hKK : (1 : ℝ) ≤ K' := by exact_mod_cast hK'0
  have hfine : Stage.Fine (1024 * (κ : ℝ) * K') e (t.swapG hTt ht.hjL ht.hjA hSt) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show t.Cv ≤ _
      rw [t_Cv]
      push_cast
      nlinarith [mul_nonneg hκ0' hK'0']
    · show 1 ≤ t.W
      omega
    · show e ≤ t.W
      omega
    · show t.frac ≤ _
      rw [t_frac]
      exact het
  refine ⟨s, t, hs, ht, t_h, t_W, t_n, t_S, t_Z, t_ε, t_X, t_step, t_shift, t_Cv, t_Aq, t_frac,
    to1, to2, ?_⟩
  have hp1 : Stage.Path (1024 * (κ : ℝ) * K') e u (s.swapG hTs hs.hjL hs.hjA hSs) := by
    refine Stage.Path.mono ?_ le_rfl hpathu
    nlinarith [mul_nonneg hκ0' (sub_nonneg.2 hKK)]
  exact hp1.tail ⟨hstep, hfine⟩


end CillerueloQuasiSidon
