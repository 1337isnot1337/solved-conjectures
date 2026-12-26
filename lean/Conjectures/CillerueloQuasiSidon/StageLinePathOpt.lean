import Conjectures.CillerueloQuasiSidon.StageLineInsPairOpt
import Conjectures.CillerueloQuasiSidon.StageLineTargetOpt
import Conjectures.CillerueloQuasiSidon.StageLineOlderOpt
import Conjectures.CillerueloQuasiSidon.StageChangeOptAux
import Conjectures.CillerueloQuasiSidon.StagePlaneChangeOpt
import Conjectures.CillerueloQuasiSidon.StageSwapGen
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Mathlib.Tactic

/-!
# The insertion of the position `4` from a `LineStartOpt` stage

`exists_line_path_from_opt`: from every `LineStartOpt` stage `u` at a large level (swapped positions
`1` and `3`, with an options position `2`) a path of three stages of quality `e` leads to the
exchange of the younger stage `s` of the insertion of the line of slope the label in the plane
`𝔽_L²` (`TwoLineOptLayout`, six positions): the stage `v` before the older stage (`LineClassOpt`,
class `j + 1`), the older stage `r` (`LineTargetOpt`) and `s`. The four consecutive stages use the
option steps `A0, A1, A2, A3`, consecutively disjoint (`OptStepsPair`).
-/

open Finset

namespace CillerueloQuasiSidon

lemma LineClassOpt.layout {p κ R M Z L : ℕ} [Fact p.Prime] [Fact R.Prime] [Fact L.Prime]
    {d dL : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ} {n K j q Rd Rc k : ℕ} [Fact q.Prime] {lam : ZMod q}
    {A : ℕ → ℕ} {vs v : Stage} (h : LineClassOpt p κ R M Z L d dL W ε n K j q Rd Rc k lam A vs v) :
    OptLineLayout p R M d (cls n j) L (Stage.planeDigit L dL) q Rd lam k Rc A v := by
  obtain ⟨shs, hos⟩ := h.opt
  exact Stage.OptLineLayout.of_optData h.lay hos

lemma hDD_of_opt (p κ P Q n Rd R : ℕ) (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd) ≤
      (128 * κ * n * P * Q * R) * (128 * κ * n * P * Q * R) := by
  have e1 : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd) =
      (P ^ 2 * Q ^ 2) * (4096 * (p ^ 2 * Rd)) := by ring
  have e2 : (128 * κ * n * P * Q * R) * (128 * κ * n * P * Q * R) =
      (P ^ 2 * Q ^ 2) * (16384 * (κ * n * R) ^ 2) := by ring
  have := opt_pq_le p κ n Rd R hκp hRd16
  rw [e1, e2]
  refine Nat.mul_le_mul_left _ ?_
  calc 4096 * (p ^ 2 * Rd) = 1024 * (4 * (p ^ 2 * Rd)) := by ring
    _ ≤ 1024 * (κ * n * R) ^ 2 := Nat.mul_le_mul_left _ this
    _ ≤ 16384 * (κ * n * R) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)

set_option maxHeartbeats 16000000 in
theorem exists_line_path_from_opt (κ : ℕ) (e W : ℕ) (hW3 : 3 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ)
    [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W) (k : ℕ) (hk : 0 < k)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (hL : 3 * n ≤ L)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R : ℕ) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) (A0 A1 A2 A3 : ℕ → ℕ)
    (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1) (o2 : OptSteps q R k A2)
    (o3 : OptSteps q R k A3) (o01 : OptStepsPair q R k A0 A1) (o12 : OptStepsPair q R k A1 A2)
    (o23 : OptStepsPair q R k A2 A3) :
    ∃ H : ℕ, ∀ j (u : Stage), LineStartOpt p κ P M Z Q d dQ W ε n K j q Rd R k lam A0 u → H ≤ u.h →
      ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤
        (2 ^ (u.h + 3 * W) / ((128 * κ * n * P * Q * R) * (4 * L))) ^ 2) →
      ∃ (s : Stage) (hs : TwoLineOptLayout p P M d (cls n j) Q L (Stage.planeDigit Q dQ) q Rd lam k R
          A3 s),
        s.h = u.h + 3 * W ∧ s.W = W ∧ s.n = n ∧ s.shift = shift ∧
        s.Cv = 2 * ((512 * κ : ℕ) : ℝ) ∧
        s.frac = 1 / n + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        s.Aq = 4 ^ (u.h + 3 * W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        s.step = stepFun n (2 ^ (u.h + 2 * W) / (128 * κ * n * P * Q * R) * 2 ^ W / (2 * L)) ∧
        s.X0 = 2 ^ (u.h + 3 * W) / ((128 * κ * n * P * Q * R) * (4 * L)) ∧
        (∀ i < n, ∀ j', cls n (j + 1) ≤ j' → j' < cls n (j + 1) + n → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j') (s.off i 0 w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (cls n j + i) j' (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j') (s.off i 0 w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        Stage.Path (1024 * (κ : ℝ)) e u
          (s.swapG (by have := hs.hT; omega) hs.hjL hs.hjA (by have := hs.hjS; omega)) := by
  classical
  have hPpos := (Fact.out : P.Prime).pos
  have hQpos := (Fact.out : Q.Prime).pos
  have hLpos := (Fact.out : L.Prime).pos
  have hp3 : 3 ≤ p := by omega
  have hppos : 0 < p := by omega
  have hnpos : 0 < n := by omega
  have hκpos : 0 < κ := opt_a_pos hppos hκp
  set D := 128 * κ * n * P * Q * R with hDdef
  have hD : 0 < D := by positivity
  have hDE : 32 * κ * (4 * n * P * Q * R) = D := by rw [hDdef]; ring
  have hDD := hDD_of_opt p κ P Q n Rd R hκp hRd16
  have hxn : ∀ x, x < 3 → x * n + n ≤ 3 * n := fun x hx => by nlinarith
  have key : ∀ a : ℕ, a < 3 → ∃ H : ℕ, ∀ h, H ≤ h → ∀ (shift : ℕ → ℕ → ℕ)
      (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (h + W) / (D * (4 * L))) ^ 2) →
      ∀ cc : ℕ → ℕ, (∀ l < n, (cc l).Prime ∧ (2 * L) ^ 2 * n.factorial < cc l ∧
        32 * n * n ≤ cc l) →
      ∃ s r : Stage, s.h = h + W ∧ s.W = W ∧ s.n = n ∧ s.shift = shift ∧
        s.Cv = 2 * ((512 * κ : ℕ) : ℝ) ∧
        s.frac = 1 / n + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        s.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        s.X0 = 2 ^ (h + W) / (D * (4 * L)) ∧
        s.step = stepFun n (2 ^ h / D * 2 ^ W / (2 * L)) ∧
        TwoLineOptLayout p P M d (a * n) Q L (Stage.planeDigit Q dQ) q Rd lam k R A3 s ∧
        OffTo d (a * n) (((a + 1) % 3) * n) n n 1 τ ordOf s ∧
        r.h = h ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 2 * ((128 * κ : ℕ) : ℝ) ∧
        r.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        LineTargetOpt p κ P M Z Q d dQ n q Rd R k lam A2 (((a + 2) % 3) * n) (((a + 1) % 3) * n) cc r ∧
        (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
          r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') := by
    intro a ha
    have h1 := hxn ((a + 2) % 3) (by omega)
    have h2 := hxn a ha
    have h3 := hxn ((a + 1) % 3) (by omega)
    exact exists_line_insertion_pair_opt p κ P Q L M Z W n K q Rd k R (((a + 2) % 3) * n) (a * n)
      (((a + 1) % 3) * n) (((a + 1) % 3) * n) hp3 ε d dQ hC hW3 hK lam hlam A2 A3 hk hRpos hRq hRd
      o2.hco o3.hco o23.hco o2.hAR o3.hAR o2.hAq o3.hAq o23.hAq hκp hRd16 hdet hdetQ hn (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (disjoint_Ico_class (by omega)) (disjoint_Ico_class (by omega))
      (disjoint_Ico_class (by omega)) (disjoint_Ico_class (by omega))
      (disjoint_Ico_class (by omega)) hWn hDD
  choose! Hp hpair using key
  obtain ⟨g, hold⟩ := exists_lineOlderStageOpt hC hW3 hp3 h3n hn hK hdetQ q Rd lam hlam R k hk hRpos
    hRq hRd A1 o1.hco o1.hAR o1.hAq hκp hRd16
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n κ (4 * n * P * Q * R) hW3 (by rw [hDE]; exact hD)
  set Cbig := (2 * L) ^ 2 * n.factorial + 32 * n * n with hCbig
  refine ⟨Hp 0 + Hp 1 + Hp 2 + g + h₁ + D * Cbig + 1, fun j u hu hH shift τ ordOf hsh => ?_⟩
  obtain ⟨vb, u0, hT0, hL0, hA0, hS0, rfl, hq⟩ := hu
  have hHp : Hp (j % 3) ≤ Hp 0 + Hp 1 + Hp 2 := by
    have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> omega
  have hv₀h : (u0.swapPlane5 hT0 hL0 hA0 hS0).h = u0.h := rfl
  rw [hv₀h] at hH hsh ⊢
  have vW : u0.W = W := hq.hW
  set hv := u0.h + W with hhv
  obtain ⟨b1, b2, b3, b4⟩ := hb hv (by omega)
  rw [hDE] at b1 b2 b3 b4
  set X := 2 ^ hv / D with hX
  obtain ⟨cstep, -⟩ := stepFun_spec b1
  have hXC : Cbig ≤ X := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans (by omega) (Nat.lt_two_pow_self).le)
  have hcc : ∀ l < n, (stepFun n X l).Prime ∧ (2 * L) ^ 2 * n.factorial < stepFun n X l ∧
      32 * n * n ≤ stepFun n X l := by
    intro l hl
    have := (cstep l hl).2.1
    exact ⟨(cstep l hl).1, by omega, by omega⟩
  have e3 : u0.h + 3 * W = hv + W + W := by omega
  rw [e3] at hsh ⊢
  have hmod : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨s, r, s_h, s_W, s_n, s_shift, s_Cv, s_frac, s_Aq, s_X, s_step, slay, off1, r_h, r_W,
    r_n, -, -, r_Cv, r_frac, rt0, hrs⟩ := hpair (j % 3) hmod (hv + W) (by omega) shift τ ordOf hsh
    (stepFun n X) hcc
  have e1 : (j % 3 + 1) % 3 = (j + 1) % 3 := by omega
  have e2 : (j % 3 + 2) % 3 = (j + 1 + 1) % 3 := by omega
  rw [e1] at rt0 off1
  rw [e2] at rt0
  have rt : LineTargetOpt p κ P M Z Q d dQ n q Rd R k lam A2 (cls n (j + 1 + 1)) (cls n (j + 1))
      (stepFun n X) r := rt0
  have rX : r.X0 = 2 ^ (hv + W) / D := by rw [rt.hX, r_h]
  have hrlo : ∀ l < n, 2 ^ (hv + W) / D ≤ r.step l := fun l hl => rX ▸ (rt.hstep l hl).1
  have hrhi : ∀ l < n, r.step l ≤ 4 * (2 ^ (hv + W) / D) := fun l hl => rX ▸ (rt.hstep l hl).2
  have hmul : X * 2 ^ W ≤ 2 ^ (hv + W) / D := by rw [hX]; exact X0_mul_le _ _ W hD
  have hXX : X ≤ 2 ^ (hv + W) / D :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h] at b4; omega
    · exact h
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl =>
    lt_of_lt_of_le hXpos (le_trans hXX (hrlo l hl))
  have hdz : ∀ x ∈ diffSet (diffSet ({0} : Finset ℤ)), x = 0 := by
    intro x hx
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hx
    simpa using hx
  obtain ⟨shiftv, m, wordE, idxE, levE, τv, hshv, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X X (X * X + 1) 1
      (4 ^ hv / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd) + 1)
      (stepFun n X) r.step (fun _ => {0}) (Nat.succ_pos _) le_rfl hn4
      (fun i hi l hl => by
        rw [one_mul, ZMod.isUnit_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd (cstep i hi).1).2 (rt.havoid i hi l hl))
      (fun i _ l _ x hx hne => absurd (by rw [hdz x hx]; simp) hne)
      (fun l hl => ⟨by rw [one_mul]; exact hrpos l hl, by
        rw [one_mul]; have := hrhi l hl; omega⟩)
      (fun l hl => by rw [one_mul]; exact le_trans hXX (hrlo l hl))
      (fun l hl x hx => by
        rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩)
      (fun l hl => by
        rw [diffSet_singleton_zero, Finset.card_singleton, one_mul]
        have := le_trans hmul (hrlo l hl)
        calc 4 * X * 1 * 2 ^ W = 4 * (X * 2 ^ W) := by ring
          _ ≤ 10 * r.step l := Nat.mul_le_mul (by norm_num) this)
  set shiftv' : ℕ → ℕ → ℕ := fun i w => if i < n then shiftv i w else 0 with hshiftv'
  have hsv : ∀ i < n, shiftv' i = shiftv i := fun i hi => by
    funext w
    simp [hshiftv', hi]
  obtain ⟨vs, v, vh, hvc, hvo, vX⟩ := hold hv (by omega) (j + 1) r.step shiftv' m wordE idxE levE
    τv (fun i w => by
      by_cases hi : i < n
      · have := hshv i hi w
        rw [hsv i hi, sq]
        show shiftv i w ≤ X * X
        omega
      · simp [hshiftv', hi]) hlev hidx hdist hcomp hτr
    (by
      intro i hi l hl k hk k' hk' hne hobs
      rw [hsv i hi] at hobs
      exact hτsep i hi l hl k hk k' hk' hne hobs)
  have vX' : v.X0 = X := vX
  have hvW : v.W = W := hvc.hW
  have vstep : v.step = stepFun n X := by rw [hvc.hstep, vX']
  have hvl := hvc.layout
  have hq0 := hq.toLineClassOpt.layout
  have hrl := rt.layout
  -- the boundaries
  have hqv : Stage.Step e (u0.swapPlane5 hT0 hL0 hA0 hS0)
      (v.swapPlane5 hvl.hT hvl.hjL hvl.hjA hvl.hjS) := by
    refine Stage.step_of_crs e (by change v.h = u0.h + u0.W; omega)
      (fun k _ => by
        show u0.rad (Equiv.swap 1 3 k) = v.rad (Equiv.swap 1 3 k)
        rw [hvl.hrad, hq0.hrad]) ?_
    exact Stage.crs_inj_swapPlane5 u0 v hT0 hL0 hA0 hS0 hvl.hT hvl.hjL hvl.hjA hvl.hjS
      (by rw [hvl.hU, hq0.hU]) (by rw [hvl.hrad, hq0.hrad])
      fun μ μ' ν ν' hc hc' hsum =>
        LineReadyOpt.crs_inj hlam hk A0 A1 o0.hAc o1.hAc hRq o01.hco o0.hAR o1.hAR o01.hAq hκp hRd16 hn
          hp3 h3n hdet hdetQ hq hvc (by omega) hc hc' hsum
  have hvr : Stage.Step e (v.swapPlane5 hvl.hT hvl.hjL hvl.hjA hvl.hjS)
      (r.swapPlane5 hrl.hT hrl.hjL hrl.hjA hrl.hjS) := by
    refine Stage.step_of_crs e (by change r.h = v.h + v.W; omega)
      (fun k _ => by
        show v.rad (Equiv.swap 1 3 k) = r.rad (Equiv.swap 1 3 k)
        rw [hvl.hrad, hrl.hrad]) ?_
    exact LineTargetOpt.crs_inj_swap hlam hk A1 A2 o1.hAc o2.hAc hRq o12.hco o1.hAR o2.hAR
      o12.hAq hDD hp3 h3n hdet hdetQ hvc hvo (vstep ▸ rt) r_W r_n (by omega)
      (by rw [vX', rX]; exact b3) hvl.hT hvl.hjL hvl.hjA hvl.hjS hrl.hT hrl.hjL hrl.hjA hrl.hjS
  have hrs' : Stage.Step e (r.swapPlane5 hrl.hT hrl.hjL hrl.hjA hrl.hjS)
      (s.swapG (by have := slay.hT; omega) slay.hjL slay.hjA (by have := slay.hjS; omega)) := by
    have hradrs : ∀ kk < 4, s.rad kk = r.rad kk := by
      intro kk hkk
      rw [slay.hrad, hrl.hrad]
      exact twoLineOptRad_lt hkk
    refine Stage.step_of_crs e (by change s.h = r.h + r.W; omega)
      (fun k hk => (hradrs _ (by rw [Equiv.swap_apply_def]; split_ifs <;> omega)).symm) ?_
    exact Stage.crs_inj_swapG r s (by have := hrl.hT; omega) hrl.hjL hrl.hjA
      (by have := hrl.hjS; omega) (by have := slay.hT; omega) slay.hjL slay.hjA
      (by have := slay.hjS; omega) hradrs
      hrs
  have hK0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h1n : (0 : ℝ) ≤ 1 / n := by positivity
  have fA : Stage.Fine (1024 * (κ : ℝ)) e (v.swapPlane5 hvl.hT hvl.hjL hvl.hjA hvl.hjS) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show v.Cv ≤ _
      rw [hvc.hCv]; push_cast; linarith
    · show 1 ≤ v.W
      rw [hvc.hW]; omega
    · show e ≤ v.W
      rw [hvc.hW]; omega
    · show v.frac ≤ _
      rw [hvc.hfrac]
      linarith
  have fB : Stage.Fine (1024 * (κ : ℝ)) e (r.swapPlane5 hrl.hT hrl.hjL hrl.hjA hrl.hjS) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show r.Cv ≤ _
      rw [r_Cv]; push_cast; linarith
    · show 1 ≤ r.W
      omega
    · show e ≤ r.W
      omega
    · show r.frac ≤ _
      rw [r_frac]
      linarith
  have fC : Stage.Fine (1024 * (κ : ℝ)) e
      (s.swapG (by have := slay.hT; omega) slay.hjL slay.hjA (by have := slay.hjS; omega)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show s.Cv ≤ _
      rw [s_Cv]; push_cast; linarith
    · show 1 ≤ s.W
      omega
    · show e ≤ s.W
      omega
    · show s.frac ≤ _
      rw [s_frac]; exact he
  refine ⟨s, slay, by omega, s_W, s_n, s_shift, s_Cv, s_frac, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s_Aq]
  · rw [s_step, show hv + W = u0.h + 2 * W by omega]
  · rw [s_X]
  · intro i hi j' hj1 hj2 w x z
    exact off1 i hi 0 one_pos j' hj1 hj2 w x z
  · exact ((Relation.TransGen.single ⟨hqv, fA⟩).tail ⟨hvr, fB⟩).tail ⟨hrs', fC⟩


end CillerueloQuasiSidon
