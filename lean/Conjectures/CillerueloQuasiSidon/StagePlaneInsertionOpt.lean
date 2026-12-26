import Conjectures.CillerueloQuasiSidon.StageOptLayout
import Conjectures.CillerueloQuasiSidon.StagePlaneInsertion
import Conjectures.CillerueloQuasiSidon.OptionPairs
import Conjectures.CillerueloQuasiSidon.StageTwoLabelStage
import Mathlib.Tactic

/-!
# The boundary at the insertion of the line of a new plane, with an options position `2`

`exists_plane_insertion_opt` is `exists_plane_insertion` for stages with the options position `2`
(radix `2 q`, `R` choices, the option of label `i` being the one of the step `A (i % k)`): the
older stage is a `Stage.restep` of a stage `u` with `Stage.OptData` of a stage of the layout of
`exists_stage`; the younger stage is a `Stage.restep` of the `Stage.OptData` stage of a stage with
a line position (`ExtraLayout`). The two stages use disjoint, pairwise coprime sets of option
steps `Aa`, `Ab`, so the options decode at the boundary (`option_pair_decode_coprime`).
-/

open Finset

namespace CillerueloQuasiSidon

/-- `r` is `u` with other steps and shifts. -/
def Stage.IsRestep (r u : Stage) : Prop :=
  ∃ step shift h1 h2 h3, r = u.restep step shift h1 h2 h3

lemma Stage.IsRestep.rad {r u : Stage} (h : r.IsRestep u) : r.rad = u.rad := by
  obtain ⟨step, shift, h1, h2, h3, rfl⟩ := h
  rfl

/-- The facts about the older stage (a first stage of a generation, with options position `2`)
that an insertion boundary uses. -/
structure OptBase (p κ P M Z W n q Rd R k : ℕ) [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ)
    (d : ℕ → ℤ × ℤ) (ε : ℝ) (c c₁ c₂ h : ℕ) (shift : ℕ → ℕ → ℕ)
    (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ) (sb u : Stage) : Prop where
  core : LayoutCore p P M d c sb
  opt : Stage.OptData sb q Rd lam R k A (32 * κ) shift u
  hh : sb.h = h
  hW : sb.W = W
  hn : sb.n = n
  hZ : sb.Z = Z
  hε : sb.ε = ε
  hfrac : sb.frac = 1 / n + 2 * ε
  off1 : OffTo d c c₁ n n 1 τ ordOf u
  off2 : OffFrom d c₂ n n 1 u

/-- What an older stage with an options position needs about the stage `r` of an insertion. -/
structure InsertionTargetOpt (p κ P M Z : ℕ) (d : ℕ → ℤ × ℤ) [Fact P.Prime] (n q Rd R k : ℕ)
    [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ) (c : ℕ → ℕ) (r : Stage) : Prop where
  base : ∃ (sb u : Stage) (shift : ℕ → ℕ → ℕ), LayoutCore p P M d (2 * n) sb ∧
    Stage.OptData sb q Rd lam R k A (32 * κ) shift u ∧ r.IsRestep u
  hZ : r.Z = Z
  hX : r.X0 = 2 ^ r.h / (32 * κ * n * P * R)
  hstep : ∀ i < n, r.X0 ≤ r.step i ∧ r.step i ≤ 4 * r.X0
  havoid : ∀ l < n, ∀ i < n, ¬ c l ∣ r.step i
  hshift : ∀ i < n, ∀ w, r.shift i w ≤ r.X0 ^ 2
  younger : ∀ i < n, ∀ j, n ≤ j → j < n + n → ∀ w x (z : Fin r.Z),
    Near (((crd (dirZ r.P d j) (r.dir i) (r.off i 0 w x z)).1.val : ℝ) / r.P) r.ρ ∧
    Near (((crd (dirZ r.P d j) (r.dir i) (r.off i 0 w x z)).2.val : ℝ) / r.P -
      ((z.val : ℕ) : ℝ) / r.M) r.ρ

lemma InsertionTargetOpt.rad_opt {p κ P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact P.Prime] {n q Rd R k : ℕ}
    [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {c : ℕ → ℕ} {r : Stage}
    (h : InsertionTargetOpt p κ P M Z d n q Rd R k lam A c r) : r.rad = optRad p P Rd := by
  obtain ⟨sb, u, shift, hb, hu, hr⟩ := h.base
  rw [hr.rad, hu.rad_opt hb]


set_option maxHeartbeats 8000000 in
/-- **The insertion of the line of a new plane, with an options position `2`.** See the module
docstring. -/
theorem exists_plane_insertion_opt (p κ P Q M Z W n q Rd k R : ℕ) [Fact p.Prime] [Fact P.Prime]
    [Fact Q.Prime] [Fact q.Prime] (hp3 : 3 ≤ p) (ε : ℝ) (d d' : ℕ → ℤ × ℤ) (lam : ZMod q)
    (hlam : lam ≠ 0) (Aa Ab : ℕ → ℕ) (hk : 0 < k) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hWn : 448 * n * n ≤ 2 ^ W)
    (hκ : 0 < κ)
    (hDD : 64 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * κ * n * P * R) * (32 * κ * n * P * R)) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ (sbS uS s : Stage) (cB : ℕ) (shiftS : ℕ → ℕ → ℕ),
      ExtraLayout p P M d 0 Q (Stage.planeDigit Q d') sbS →
      Stage.OptData sbS q Rd lam R k Ab cB shiftS uS → s.IsRestep uS →
      s.h = h + W → s.W = W → s.n = n →
      s.X0 = 2 ^ (h + W) / (128 * κ * n * P * Q * R) →
      s.step = stepFun n (2 ^ h / (32 * κ * n * P * R) * 2 ^ W / (2 * Q)) →
      (∀ i < n, ∀ w, s.shift i w ≤ s.X0 ^ 2) →
      (∀ j < n, ∀ i < n, ∀ w x (z : Fin s.Z),
        Near (((crd (dirZ s.P d (2 * n + i)) (s.dir j) (s.off j 0 w x z)).1.val : ℝ) / s.P) s.ρ ∧
        Near (((crd (dirZ s.P d (2 * n + i)) (s.dir j) (s.off j 0 w x z)).2.val : ℝ) / s.P -
          ((z.val : ℕ) : ℝ) / s.M) s.ρ) →
      (∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
        (∀ i w, shift i w ≤ (2 ^ h / (32 * κ * n * P * R)) ^ 2) →
        ∃ sb u, OptBase p κ P M Z W n q Rd R k lam Aa d ε (2 * n) 0 n h shift τ ordOf sb u) →
      ∀ c : ℕ → ℕ, (∀ l < n, (c l).Prime ∧ (2 * Q) ^ 2 * n.factorial < c l ∧
        32 * n * n ≤ c l) →
      ∃ r : Stage, r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 2 * (32 * κ : ℕ) ∧
        r.frac = 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        InsertionTargetOpt p κ P M Z d n q Rd R k lam Aa c r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
  classical
  have hQp : Q.Prime := Fact.out
  have : NeZero Q := ⟨hQp.ne_zero⟩
  have hQpos : 0 < Q := hQp.pos
  have hqp : q.Prime := Fact.out
  have hqpos : 0 < q := hqp.pos
  have hRdpos : 0 < Rd := by omega
  have hW3 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · rw [h] at hWn
      have : 448 ≤ 448 * n * n := by nlinarith
      omega
    · exact h
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  have hppos : 0 < κ := hκ
  have hPpos := (Fact.out : P.Prime).pos
  set D := 32 * κ * n * P * R with hDdef
  set U := 16 * p ^ 2 * P ^ 2 * Rd with hUdef
  have hD : 0 < D := by positivity
  have hU : 0 < U := by positivity
  obtain ⟨A₀, hA₀⟩ := exists_insertion_steps_avoid (2 * Q) n n (2 ^ W) (by omega) (by omega)
    (by omega) hWn
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C := A₀ + 2 * Q * N₀ + 16 * Q * 2 ^ W + 4 * Q * Q + 8 * Q + 1 with hCdef
  refine ⟨D * C, fun h hhC sbS uS s cB shiftS hlay hOD hsr s_h s_W s_n s_X s_step s_shift s_off
    hbase c hcp => ?_⟩
  obtain ⟨st, shf, e1, e2, e3, rfl⟩ := hsr
  set s : Stage := uS.restep st shf e1 e2 e3 with hsdef
  set X0 := 2 ^ h / D with hX0
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans hhC (Nat.lt_two_pow_self).le)
  have hXA₀ : A₀ ≤ X0 := by omega
  have hXN : 2 * Q * N₀ ≤ X0 := by omega
  have hXW : 16 * Q * 2 ^ W ≤ X0 := by omega
  have hXQ : 4 * Q * Q ≤ X0 := by omega
  have hX8 : 8 * Q ≤ X0 := by omega
  have hXpos : 0 < X0 := by omega
  have h2W : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have hmul : X0 * 2 ^ W ≤ X1 := X0_mul_le D h W hD
  have hX01 : X0 ≤ X1 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hmul
  have hX1up : X1 ≤ 2 * (X0 * 2 ^ W) := by
    have h1 : X1 < 2 ^ W * (X0 + 1) := by
      obtain ⟨-, h2⟩ := div_bounds (2 ^ h) D hD
      rw [← hX0] at h2
      rw [hX1, Nat.div_lt_iff_lt_mul hD, pow_add]
      calc 2 ^ h * 2 ^ W < (X0 + 1) * D * 2 ^ W := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ W * (X0 + 1) * D := by ring
    have h3 : 2 ^ W ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_left _ hXpos
    have e : 2 ^ W * (X0 + 1) = X0 * 2 ^ W + 2 ^ W := by ring
    omega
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
  have hsq0 : 64 * U * (X0 * X0) ≤ 4 ^ h := hsqU h
  have hsq1 : 64 * U * (X1 * X1) ≤ 4 ^ (h + W) := hsqU (h + W)
  -- the new steps
  set Y := X0 * 2 ^ W / (2 * Q) with hY
  have hYN : N₀ ≤ Y := by
    rw [hY, Nat.le_div_iff_mul_le (by omega)]
    calc N₀ * (2 * Q) = 2 * Q * N₀ := by ring
      _ ≤ X0 := hXN
      _ ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
  have hY1 : Y * (2 * Q) ≤ X0 * 2 ^ W := Nat.div_mul_le_self _ _
  have hY2 : X0 * 2 ^ W < (Y + 1) * (2 * Q) := (div_bounds (X0 * 2 ^ W) (2 * Q) (by omega)).2
  obtain ⟨hb, -⟩ := stepFun_spec (hN₀ Y hYN)
  have hbinj := (stepFun_spec (hN₀ Y hYN)).2
  set b := stepFun n Y with hbdef
  have hbF : ∀ j < n, X0 * 2 ^ W < 2 * Q * b j ∧ 2 * Q * b j ≤ 4 * (X0 * 2 ^ W) := by
    intro j hj
    obtain ⟨-, h1, h2⟩ := hb j hj
    constructor
    · refine lt_of_lt_of_le hY2 ?_
      rw [mul_comm (Y + 1)]
      exact Nat.mul_le_mul_left _ h1
    · calc 2 * Q * b j ≤ 2 * Q * (4 * Y) := Nat.mul_le_mul_left _ h2
        _ = 4 * (Y * (2 * Q)) := by ring
        _ ≤ 4 * (X0 * 2 ^ W) := Nat.mul_le_mul_left _ hY1
  -- the old steps
  set E : ℕ → Finset ℤ := fun j => diffSet (diffSet (planeSet Q (dirZ Q d' (0 + j)))) with hE
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hA₀ X0 hXA₀ b E
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hbF j hj
      exact ⟨(hb j hj).1, h1, by rw [mul_assoc 4]; exact h2⟩)
    (fun j hj => ⟨le_trans (card_planeSet_diff_diff Q _) (by omega),
      fun x hx => planeSet_diff_diff_bound hx⟩) n c le_rfl hcp
  set a : ℕ → ℕ := fun i => stepZ ((2 * Q) ^ 2 * n.factorial) z (i + 1) with ha
  have haR : ∀ i < n, X0 ≤ a i ∧ a i ≤ 2 * X0 := fun i hi =>
    hz1 (i + 1) (by omega) (by omega)
  have hacop : ∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (a i) (a j) := fun i hi j hj hij =>
    hz2 (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hF2 : (2 * Q) ^ 2 = 4 * Q ^ 2 := by ring
  have hunit : ∀ i < n, ∀ j < n, IsUnit ((a i : ℕ) : ZMod (4 * Q ^ 2 * b j)) ∧
      Separated (4 * Q ^ 2 * b j) (a i) X0 (E j) := by
    intro i hi j hj
    have := hz3 j hj (i + 1) (by omega) (by omega)
    rw [← hF2]
    exact this
  -- shifts and τ
  set T := 8 * Q * (X0 * 2 ^ W) + 1 with hT
  have hQT : ∀ j < n, 4 * Q ^ 2 * b j ≤ 8 * Q * (X0 * 2 ^ W) := by
    intro j hj
    calc 4 * Q ^ 2 * b j = 2 * Q * (2 * Q * b j) := by ring
      _ ≤ 2 * Q * (4 * (X0 * 2 ^ W)) := Nat.mul_le_mul_left _ (hbF j hj).2
      _ = 8 * Q * (X0 * 2 ^ W) := by ring
  have hQlo : ∀ j < n, 2 * Q * (X0 * 2 ^ W) ≤ 4 * Q ^ 2 * b j := by
    intro j hj
    calc 2 * Q * (X0 * 2 ^ W) ≤ 2 * Q * (2 * Q * b j) := Nat.mul_le_mul_left _ (hbF j hj).1.le
      _ = 4 * Q ^ 2 * b j := by ring
  set Aq := 4 ^ h / U + 1 with hAq'
  have hlineu : ∀ m : ZMod Q × ZMod Q, ∀ u ∈ planeSet Q m, 0 ≤ u ∧ u < 4 * (Q : ℤ) ^ 2 := by
    intro m u hu
    have q := planeSet_bounds hu
    exact ⟨q.1, by nlinarith⟩
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X0 X0 T (4 * Q ^ 2) Aq a b (fun j => planeSet Q (dirZ Q d' (0 + j)))
      (Nat.succ_pos _) le_rfl hn4 (fun i hi j hj => (hunit i hi j hj).1)
      (fun i hi j hj => (hunit i hi j hj).2)
      (fun j hj => ⟨Nat.mul_pos (by positivity) (hb j hj).1.pos, by
        have := hQT j hj; omega⟩)
      (fun j hj => by
        refine le_trans ?_ (hQlo j hj)
        calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * Q * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega))
      (fun j hj u hu => by
        refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
        have h1 : 4 * Q ^ 2 ≤ 4 * Q ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
        exact_mod_cast h1)
      (fun j hj => by
        have h1 := card_planeSet_diff Q (dirZ Q d' (0 + j))
        have h2 := hQlo j hj
        calc 4 * X0 * (diffSet (planeSet Q (dirZ Q d' (0 + j)))).card * 2 ^ W
            ≤ 4 * X0 * (4 * Q) * 2 ^ W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = 8 * (2 * Q * (X0 * 2 ^ W)) := by ring
          _ ≤ 10 * (4 * Q ^ 2 * b j) := Nat.mul_le_mul (by norm_num) h2)
  set shift' : ℕ → ℕ → ℕ := fun i w => if i < n then shift i w else 0 with hshift'
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  have hshb : ∀ i < n, ∀ w, shift' i w ≤ 8 * Q * (X0 * 2 ^ W) := by
    intro i hi w
    have := hsh i hi w
    simp only [hshift', hi, ite_true]
    omega
  have hshX : ∀ i < n, ∀ w, shift' i w ≤ X0 * X0 := by
    intro i hi w
    refine le_trans (hshb i hi w) ?_
    have : 8 * Q * 2 ^ W ≤ X0 := le_trans (Nat.mul_le_mul_right _ (by omega)) hXW
    calc 8 * Q * (X0 * 2 ^ W) = (8 * Q * 2 ^ W) * X0 := by ring
      _ ≤ X0 * X0 := Nat.mul_le_mul_right _ this
  obtain ⟨sb0, u0, hOB⟩ := hbase shift' (fun g j k => τ (g - 2 * n) j k) ordOf
    (fun i w => by
      by_cases hi : i < n
      · exact le_trans (hshX i hi w) (by rw [sq])
      · simp only [hshift', hi, ite_false]; exact Nat.zero_le _)
  have hcore := hOB.core
  have hopt := hOB.opt
  have hb_all : ∀ kk, sb0.b kk = 1 := hcore.hb
  have es_X : u0.X0 = X0 := by
    rw [hopt.hX0]
    unfold Stage.autoX
    have hprod : ∏ kk ∈ range sb0.T, sb0.b kk = 1 := Finset.prod_eq_one fun kk _ => hb_all kk
    rw [hprod, hOB.hh, hOB.hn, hcore.hS, hcore.hP, hX0, hDdef]
    congr 1
    ring
  have hr_h : u0.h = h := by rw [hopt.hh, hOB.hh]
  have r_n : u0.n = n := by rw [hopt.hn, hOB.hn]
  have r_W : u0.W = W := by rw [hopt.hW, hOB.hW]
  have r_Z : u0.Z = Z := by rw [hopt.hZ, hOB.hZ]
  have es_U : u0.U₂ = U := by rw [hopt.hU₂, hcore.hU, hUdef]
  have es_Aq : u0.Aq = Aq := by rw [hopt.hAq, hOB.hh, hcore.hU, hAq', hUdef]
  have hupS : ∀ i < u0.n, ∀ w, ∀ x < u0.X0, 2 * (a i * x + shift' i w) < u0.Aq := by
    intro i hi w x hx
    rw [r_n] at hi
    rw [es_X] at hx
    rw [es_Aq]
    have h1 : a i * x ≤ 2 * (X0 * X0) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul (haR i hi).2 hx.le
    have h2 := hshX i hi w
    have h3 : 2 * (a i * x + shift' i w) ≤ 4 ^ h / U := by
      rw [Nat.le_div_iff_mul_le hU]
      have h4 : 2 * (a i * x + shift' i w) ≤ 64 * (X0 * X0) := by omega
      calc 2 * (a i * x + shift' i w) * U ≤ 64 * (X0 * X0) * U := Nat.mul_le_mul_right _ h4
        _ = 64 * U * (X0 * X0) := by ring
        _ ≤ 4 ^ h := hsq0
    omega
  set r : Stage := u0.restep a shift' (by rw [es_X, r_n]; exact fun i hi => (haR i hi).1)
    (by rw [r_n]; exact hacop) hupS with hrdef
  have eP : r.P = P := by
    change u0.P = P
    rw [hopt.hP, hcore.hP]
  have eM : r.M = M := by
    change u0.M = M
    rw [hopt.hM, hcore.hM]
  have hrh : r.h = h := hr_h
  have hrW : r.W = W := r_W
  have hrn : r.n = n := r_n
  have hrX : r.X0 = X0 := es_X
  have hrA : r.Aq = Aq := es_Aq
  have hrU : r.U₂ = U := es_U
  have hpos : 0 < r.U₂ := by rw [hrU]; exact hU
  -- the given younger stage
  have hXX : s.X0 = X1 / (4 * Q) := by
    rw [s_X, hX1, Nat.div_div_eq_div_mul]
    congr 1
    rw [hDdef]; ring
  set X' := X1 / (4 * Q) with hX'
  have hX'mul : X' * (4 * Q) ≤ X1 := Nat.div_mul_le_self _ _
  have hbL : ∀ j < n, Q * b j ≤ 2 * X1 := by
    intro j hj
    have h1 := (hbF j hj).2
    have h2 : 2 * Q * b j = 2 * (Q * b j) := by ring
    omega
  have hAcA : ∀ r < k, 0 < Aa r ∧ Aa r < q := by
    intro r hr
    have h1 := hAaR r hr
    have h2 := hAq r hr 0 hk
    have h3 : Aa r * R ≤ (Aa r + Ab 0) * R := Nat.mul_le_mul_right _ (by omega)
    have h4 : Aa r ≤ Aa r * R := Nat.le_mul_of_pos_right _ hRpos
    exact ⟨by omega, by omega⟩
  have hAcB : ∀ r < k, 0 < Ab r ∧ Ab r < q := by
    intro r hr
    have h1 := hAbR r hr
    have h2 := hAq 0 hk r hr
    have h3 : Ab r * R ≤ (Aa 0 + Ab r) * R := Nat.mul_le_mul_right _ (by omega)
    have h4 : Ab r ≤ Ab r * R := Nat.le_mul_of_pos_right _ hRpos
    exact ⟨by omega, by omega⟩
  have h2T0 : 2 < u0.T := by rw [hopt.hT, hcore.hT]; omega
  have hT0 : u0.T = 4 := by rw [hopt.hT, hcore.hT]
  have h2TS : 2 < uS.T := by rw [hOD.hT, hlay.hT]; omega
  have hs0 : OlderStage p u0.P u0.M d (2 * n) (optRad p u0.P Rd) 4 u0 (u0.optOth q lam Aa k) :=
    OlderStage.optify_core hcore hopt hlam hk hAcA hRq
  have hs_older := hs0.restep a shift' (by rw [es_X, r_n]; exact fun i hi => (haR i hi).1)
    (by rw [r_n]; exact hacop) hupS
  have eSP : uS.P = P := by rw [hOD.hP, hlay.hP]
  have eSM : uS.M = M := by rw [hOD.hM, hlay.hM]
  have eUP : uS.P = r.P := by rw [eSP, eP]
  have eUM : uS.M = r.M := by rw [eSM, eM]
  have hsU : uS.U₂ = U * (4 * Q ^ 2) := by
    rw [hOD.hU₂, hlay.hU, hUdef]; ring
  have ht1 := (YoungerStage.optify_extra (U := U) hlay hOD hlam hk hAcB hRq
    (by rw [hUdef, eSP])).restep hsU st shf e1 e2 e3
  have ht : YoungerStage p r.P r.M d 0 (4 * Q ^ 2) r.U₂ (optRad p r.P Rd) 4 s
      (fun ν => s.digit ν 3) (s.optOth q lam Ab k) := by
    rw [hrU]
    rw [eUP, eUM] at ht1
    exact ht1
  have sS : s.S = 1 := by
    change uS.S = 1
    rw [hOD.hS, hlay.hS]
  have hrj : r.jA = 1 := by
    change u0.jA = 1
    rw [hopt.hjA, hcore.hjA]
  have hrCv : r.Cv = 2 * (32 * κ : ℕ) := hopt.hCv
  have hrfrac : r.frac = 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n := by
    change u0.frac = _
    rw [hopt.hfrac, hOB.hfrac, hOB.hn]
  have hdet' : ∀ (q' : ℕ) [Fact q'.Prime], q' = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q' d i) (dirZ q' d j) ≠ 0 := by
    intro q' _ e
    subst e
    exact hdet
  have hshs : ∀ i < n, r.shift i = shift i := by
    intro i hi
    funext w
    show shift' i w = shift i w
    simp only [hshift', hi, ite_true]
  have hdig : ∀ ν : s.Mk, s.Valid ν →
      ((s.digit ν 3 : ℕ) : ℤ) ∈ planeSet Q (dirZ Q d' (0 + ν.1.1)) ∧ s.digit ν 3 < 4 * Q ^ 2 := by
    intro ν hν
    have h3T : 3 < uS.T := by rw [hOD.hT, hlay.hT]; omega
    obtain ⟨e, hc⟩ := Stage.optExtra_digit3 hlay hOD h3T ν hν
    have e' : s.digit ν 3 = Stage.planeDigit Q d' (0 + ν.1.1) (ν.2.2.2.2 ⟨3, h3T⟩) := e
    refine ⟨?_, ?_⟩
    · rw [e']
      exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 hc, rfl⟩
    · have := hlay.hsmall (0 + ν.1.1) (ν.2.2.2.2 ⟨3, h3T⟩)
      rw [e']
      omega
  have hbs : ∀ j, s.step j = b j := fun j => congrFun s_step j
  have hAcB' : ∀ i < k, ∀ j < k, Nat.Coprime (Aa i) (Ab j) := hAco
  have hxlt : ∀ (μ : r.Mk) a, μ ∈ r.marks a → μ.2.2.2.2 ⟨2, h2T0⟩ < R := by
    intro μ a hμ
    have := (r.mem_marks.1 hμ).2.2.2.2.2 ⟨2, h2T0⟩
    have e : r.b 2 = R := hopt.hb2
    simpa [e] using this
  have hylt : ∀ (ν : s.Mk) a, ν ∈ s.marks a → ν.2.2.2.2 ⟨2, h2TS⟩ < R := by
    intro ν a hν
    have := (s.mem_marks.1 hν).2.2.2.2.2 ⟨2, h2TS⟩
    have e : s.b 2 = R := hOD.hb2
    simpa [e] using this
  have hdec : ∀ (μ μ' : r.Mk) (ν ν' : s.Mk), r.Valid μ → r.Valid μ' → s.Valid ν → s.Valid ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      (∀ kk, 2 ≤ kk → kk < 4 → u0.optOth q lam Aa k μ kk + uS.optOth q lam Ab k ν kk =
        u0.optOth q lam Aa k μ' kk + uS.optOth q lam Ab k ν' kk) →
      ∀ kk, 2 ≤ kk → kk < 4 → u0.optOth q lam Aa k μ kk = u0.optOth q lam Aa k μ' kk ∧
        uS.optOth q lam Ab k ν kk = uS.optOth q lam Ab k ν' kk := by
    intro μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum kk hk2 hk4
    obtain ⟨a1, -, hm1⟩ := hμ
    obtain ⟨a2, -, hm2⟩ := hμ'
    obtain ⟨a3, -, hm3⟩ := hν
    obtain ⟨a4, -, hm4⟩ := hν'
    have hs2 := hsum 2 le_rfl (by norm_num)
    rw [Stage.optOth_two u0 q lam Aa k μ h2T0, Stage.optOth_two u0 q lam Aa k μ' h2T0,
      Stage.optOth_two uS q lam Ab k ν h2TS, Stage.optOth_two uS q lam Ab k ν' h2TS,
      ← e1, ← e2] at hs2
    have hi : μ.1.1 % k < k := Nat.mod_lt _ hk
    have hj : ν.1.1 % k < k := Nat.mod_lt _ hk
    obtain ⟨hx, hy⟩ := option_pair_decode_coprime q hlam (hAco _ hi _ hj) (hAaR _ hi) (hAbR _ hj)
      (hAq _ hi _ hj) (hxlt μ a1 hm1) (hxlt μ' a2 hm2) (hylt ν a3 hm3) (hylt ν' a4 hm4)
      hs2
    interval_cases kk
    · rw [Stage.optOth_two u0 q lam Aa k μ h2T0, Stage.optOth_two u0 q lam Aa k μ' h2T0,
        Stage.optOth_two uS q lam Ab k ν h2TS, Stage.optOth_two uS q lam Ab k ν' h2TS,
        ← e1, ← e2]
      exact ⟨congrArg (optDigit q lam (Aa (μ.1.1 % k))) hx,
        congrArg (optDigit q lam (Ab (ν.1.1 % k))) hy⟩
    · rw [Stage.optOth_ne u0 q lam Aa k μ (by norm_num), Stage.optOth_ne u0 q lam Aa k μ' (by norm_num),
        Stage.optOth_ne uS q lam Ab k ν (by norm_num), Stage.optOth_ne uS q lam Ab k ν' (by norm_num)]
      exact ⟨rfl, rfl⟩
  have hUA : U * Aq ≤ 2 * 4 ^ h := by
    have := r.hAq_le
    rwa [hrU, hrA, hrh] at this
  have hs' : s.U₂ = U * (4 * Q ^ 2) := hsU
  have hBq : 4 ^ (h + W) ≤ U * (4 * Q ^ 2 * s.Aq) := by
    have := s.hAq_ge
    rw [s_h, hs'] at this
    rwa [← mul_assoc]
  have htarget : InsertionTargetOpt p κ P M Z d n q Rd R k lam Aa c r := by
    refine ⟨⟨sb0, u0, shift', hcore, hopt, a, shift', _, _, _, rfl⟩, r_Z, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrX, hrh]
    · intro i hi
      rw [hrX]
      exact ⟨(haR i hi).1, le_trans (haR i hi).2 (by omega)⟩
    · intro l hl i hi
      exact hz4 l hl (i + 1) (by omega) (by omega)
    · intro i hi w
      rw [hrX, ← sq] at *
      exact le_trans (hshX i hi w) (by rw [sq])
    · intro i hi j hj1 hj2 w x z'
      exact hOB.off2 i hi 0 one_pos j hj1 hj2 w x z'
  have hrP : r.P = P := eP
  refine ⟨r, hrh, hrW, hrn, hrP, hrj, hrCv, hrfrac, htarget, fun μ μ' ν ν' hc hc' hsum => ?_⟩
  have : Fact r.P.Prime := ⟨by rw [eP]; exact Fact.out⟩
  have hdetr := hdet' _ eP
  refine Stage.crs_inj_of r s p (2 * n) 0 hp3 d (4 * Q ^ 2) (fun ν => s.digit ν 3)
    (fun j => planeSet Q (dirZ Q d' (0 + j))) (optRad p r.P Rd) 4 (u0.optOth q lam Aa k)
    (uS.optOth q lam Ab k) hs_older ht
    hdec (by rw [hrW, s_W]) (by rw [s_n, hrn]) (by rw [hrn]; omega)
    (by rw [hrn]; omega) (by
      rw [hrn, Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_Ico] at h1 h2
      omega) hdetr
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [hrW]; exact hlev) (by rw [hrX]; exact hidx)
    hdist (by rw [hrW, hrX]; exact hcomp) (by rw [hrn]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [hrn]
    intro j hj
    rw [hbs]
    exact Nat.mul_pos (by positivity) (hb j hj).1.pos
  · rw [hrn]
    intro i hi j hj
    rw [hbs]
    exact (hunit i hi j hj).1
  · rw [hrn, hrX]
    intro i hi j hj
    rw [hbs]
    exact (hunit i hi j hj).2
  · rw [hrn, hrX]
    intro j hj
    rw [hbs]
    refine le_trans ?_ (hQlo j hj)
    calc X0 ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 * Q * (X0 * 2 ^ W) := Nat.le_mul_of_pos_left _ (by omega)
  · rw [hrn]
    intro j hj u hu
    refine ⟨(hlineu _ u hu).1, lt_of_lt_of_le (hlineu _ u hu).2 ?_⟩
    have h1 : 4 * Q ^ 2 ≤ 4 * Q ^ 2 * b j := Nat.le_mul_of_pos_right _ (hb j hj).1.pos
    rw [hbs]
    exact_mod_cast h1
  · intro ν hν
    exact (hdig ν hν).1
  · -- the word scale
    intro μ ν av bv hav hμ hbv hν
    have q := r.mem_marks.1 hμ
    have q' := s.mem_marks.1 hν
    have hi : μ.1.1 < n := hrn ▸ q.1
    have hj : ν.1.1 < n := s_n ▸ q'.1
    have hr4 := (hdig ν ⟨bv, hbv, hν⟩).2
    have hx : μ.2.2.1 < X0 := hrX ▸ q.2.2.2.1
    have hy : ν.2.2.1 < X' := hXX ▸ q'.2.2.2.1
    have hav' : av < W := hrW ▸ hav
    have hw : 2 * μ.2.1 < 3 * 4 ^ av := q.2.2.1.2
    have h4a : 4 * 4 ^ av ≤ 4 ^ W := by
      calc 4 * 4 ^ av = 4 ^ (av + 1) := by ring
        _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) hav'
    have h8w : 8 * μ.2.1 < 3 * 4 ^ W := by omega
    set Z4 := 4 ^ (h + W) with hZ4
    have hZ4' : Z4 = 4 ^ h * 4 ^ W := by rw [hZ4, pow_add]
    have h1 : U * Aq * μ.2.1 * 8 < 6 * Z4 := by
      have h2 : U * Aq * μ.2.1 ≤ 2 * 4 ^ h * μ.2.1 := Nat.mul_le_mul_right _ hUA
      have h3 : 4 ^ h * (8 * μ.2.1) < 4 ^ h * (3 * 4 ^ W) :=
        Nat.mul_lt_mul_of_pos_left h8w (by positivity)
      calc U * Aq * μ.2.1 * 8 ≤ 2 * 4 ^ h * μ.2.1 * 8 := Nat.mul_le_mul_right _ h2
        _ = 2 * (4 ^ h * (8 * μ.2.1)) := by ring
        _ < 2 * (4 ^ h * (3 * 4 ^ W)) := Nat.mul_lt_mul_of_pos_left h3 (by norm_num)
        _ = 6 * Z4 := by rw [hZ4']; ring
    have e1 : a μ.1.1 * μ.2.2.1 ≤ 2 * (X1 * X1) := by
      calc a μ.1.1 * μ.2.2.1 ≤ (2 * X0) * X0 := Nat.mul_le_mul (haR _ hi).2 hx.le
        _ = 2 * (X0 * X0) := by ring
        _ ≤ 2 * (X1 * X1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hX01 hX01)
    have e2 : shift' μ.1.1 μ.2.1 ≤ X1 * X1 :=
      le_trans (hshX _ hi _) (Nat.mul_le_mul hX01 hX01)
    have e3 : s.digit ν 3 ≤ X1 * X1 := by
      have h5 : 4 * Q ^ 2 ≤ X1 := by
        have : 4 * Q ^ 2 = 4 * Q * Q := by ring
        omega
      have h6 : X1 ≤ X1 * X1 := Nat.le_mul_self _
      omega
    have e4 : 4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1) ≤ 2 * (X1 * X1) := by
      have h5 : 4 * Q * ν.2.2.1 ≤ X1 := by
        refine le_trans ?_ hX'mul
        rw [mul_comm X']; exact Nat.mul_le_mul_left _ hy.le
      calc 4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1) = (Q * b ν.1.1) * (4 * Q * ν.2.2.1) := by ring
        _ ≤ (2 * X1) * X1 := Nat.mul_le_mul (hbL _ hj) h5
        _ = 2 * (X1 * X1) := by ring
    have e5 : 4 * Q ^ 2 * s.shift ν.1.1 ν.2.1 ≤ X1 * X1 := by
      have h5 : 2 * Q * X' ≤ X1 := by
        have : X' * (4 * Q) = 2 * (2 * Q * X') := by ring
        omega
      have h6 := s_shift _ hj ν.2.1
      rw [hXX] at h6
      calc 4 * Q ^ 2 * s.shift ν.1.1 ν.2.1 ≤ 4 * Q ^ 2 * X' ^ 2 := Nat.mul_le_mul_left _ h6
        _ = (2 * Q * X') * (2 * Q * X') := by ring
        _ ≤ X1 * X1 := Nat.mul_le_mul h5 h5
    have hrest : a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 3 +
        4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1) ≤ 7 * (X1 * X1) := by
      rw [Nat.mul_add (4 * Q ^ 2)]
      omega
    have hUrest : 64 * (U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 3 +
        4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1))) ≤ 7 * Z4 := by
      calc _ ≤ 64 * (U * (7 * (X1 * X1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest)
        _ = 7 * (64 * U * (X1 * X1)) := by ring
        _ ≤ 7 * Z4 := Nat.mul_le_mul_left _ hsq1
    rw [hbs]
    show r.Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 3 +
      4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1) < 4 * Q ^ 2 * s.Aq
    rw [hrA]
    refine Nat.lt_of_mul_lt_mul_left (a := U) ?_
    have e : U * (Aq * μ.2.1 + a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 3 +
        4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1)) = U * Aq * μ.2.1 +
        U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 3 +
          4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1)) := by ring
    rw [e]
    have : 0 < Z4 := by positivity
    generalize U * (a μ.1.1 * μ.2.2.1 + shift' μ.1.1 μ.2.1 + s.digit ν 3 +
      4 * Q ^ 2 * (b ν.1.1 * ν.2.2.1 + s.shift ν.1.1 ν.2.1)) = R' at hUrest ⊢
    generalize U * (4 * Q ^ 2 * s.Aq) = B at hBq ⊢
    generalize U * Aq * μ.2.1 = A' at h1 ⊢
    omega
  · rw [hrn]
    intro i hi j hj k' hk k'' hk' hne hobs
    rw [hshs i hi, hrA, hbs] at hobs
    exact hτsep i hi j hj k' hk k'' hk' hne hobs
  · rw [hrn]
    intro i hi j hj k' hk z'
    have := hOB.off1 i hi 0 one_pos (0 + j) (by omega) (by omega) (wordE k') (idxE k') z'
    simp only [hord k' hk, Nat.add_sub_cancel_left, Nat.zero_add] at this ⊢
    exact this
  · intro j hj σ hσ i hi w x z'
    obtain rfl : σ = 0 := by omega
    rw [s_n] at hj
    rw [hrn] at hi
    exact s_off j hj i hi w x z'

end CillerueloQuasiSidon
