import Conjectures.CillerueloQuasiSidon.StageOptify
import Conjectures.CillerueloQuasiSidon.StageTwoLabelExists
import Conjectures.CillerueloQuasiSidon.StageTwoLinesOpt
import Conjectures.CillerueloQuasiSidon.StageAppend
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# The options position `2` for the stage with two labels

`Stage.fillOpt_spec`: the data of a stage with an options position `2` filled in by
`Stage.fillOptionsAssignedAuto` in a stage with positions of radix `1` at `2`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

theorem fillOpt_spec (s : Stage) (hm : 2 < s.T) (hmL : 2 ≠ s.jL) (hmA : 2 ≠ s.jA)
    (hmS : 2 ≠ s.jS) (hrm : s.rad 2 = 1) (hbm : s.b 2 = 1) (q Rd : ℕ) [hq : Fact q.Prime]
    (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd)
    (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * Rd) ≤ (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2)
    (hX0le : autoX s c R ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s c R) (4 * autoX s c R)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s c R ^ 2) :
    ∃ u : Stage, u.T = s.T ∧ u.jL = s.jL ∧ u.jA = s.jA ∧ u.jS = s.jS ∧ u.h = s.h ∧
      u.W = s.W ∧ u.n = s.n ∧ u.S = s.S ∧ u.P = s.P ∧ u.M = s.M ∧ u.Z = s.Z ∧ u.ε = s.ε ∧
      u.ρ = s.ρ ∧ u.U₂ = s.U₂ * Rd ∧ u.X0 = autoX s c R ∧
      u.step = stepFun s.n (autoX s c R) ∧ u.shift = shift ∧ u.Cv = 2 * c ∧
      u.frac = s.frac + ((s.n / k + 1 : ℕ) : ℝ) / s.n ∧
      u.Aq = 4 ^ s.h / (s.U₂ * Rd) + 1 ∧
      (∀ k', u.rad k' = if k' = 2 then Rd else s.rad k') ∧
      (∀ k', u.b k' = if k' = 2 then R else s.b k') ∧
      (∀ k', k' ≠ 2 → u.dg k' = s.dg k') ∧
      (∀ i x, u.dg 2 i x = optDigit q lam (A (i % k)) x) ∧
      u.labDig = s.labDig ∧ u.secDig = s.secDig ∧
      (∀ d c' c₁ n₁ n S τ ordOf, OffTo d c' c₁ n₁ n S τ ordOf s → OffTo d c' c₁ n₁ n S τ ordOf u) ∧
      (∀ d c₂ n₂ n S, OffFrom d c₂ n₂ n S s → OffFrom d c₂ n₂ n S u) ∧
      (∀ d (f : ℕ → ℕ) i, s.dir i = dirZ s.P d (f i) → u.dir i = dirZ u.P d (f i)) := by
  refine ⟨s.fillOptionsAssignedAuto 2 hm hmL hmA hmS hrm hbm q lam hlam R k Rd hk hRpos hR
    hRd A hco hAR hAq c hc hX hDD hX0le hpr shift hshift, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, rfl, ?_, ?_, ?_, fun _ _ => rfl,
    rfl, rfl, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
  · rfl
  · show (1 : ℝ) / s.n + (if s.S = 1 then (0 : ℝ) else 1 / s.S) +
      (s.η + ((s.n / k + 1 : ℕ) : ℝ) / s.n) + 2 * s.ε = _
    unfold frac
    ring
  · intro k'
    rfl
  · intro k'
    rfl
  · intro k' h2
    show (if k' = 2 then _ else s.dg k') = s.dg k'
    simp [h2]

end Stage

/-- **The stage with two labels, with an options position `2`.** A trivial position `5` is
appended (`Stage.appendPos`) and the options position `2` filled in (`Stage.fillOptionsAssignedAuto`). -/
theorem TwoLabelLayout.optify {p P M Q L c' : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ}
    {sd : ℕ → ℕ} {t : Stage} (ht : TwoLabelLayout p P M d c' Q L dig sd t)
    (hAqt : t.Aq = 4 ^ t.h / t.U₂ + 1) (hUle : t.U₂ ≤ 4 ^ t.h)
    (q Rd : ℕ) [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * t.n * t.S * P * (Q * R) ≤ 2 ^ t.h)
    (hDD : 10 * (t.U₂ * Rd) ≤ (c * t.n * t.S * P * (Q * R)) ^ 2)
    (hX0le : 2 ^ t.h / (c * t.n * t.S * P * (Q * R)) ≤ t.X0)
    (hpr : t.n ≤ ((Ioc (2 ^ t.h / (c * t.n * t.S * P * (Q * R)))
      (4 * (2 ^ t.h / (c * t.n * t.S * P * (Q * R))))).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ)
    (hshift : ∀ i w, shift i w ≤ (2 ^ t.h / (c * t.n * t.S * P * (Q * R))) ^ 2) :
    ∃ w : Stage, TwoLabelOptLayout p P M d c' Q L dig sd q Rd lam k R A w ∧ w.h = t.h ∧
      w.W = t.W ∧ w.n = t.n ∧ w.S = t.S ∧ w.Z = t.Z ∧ w.ε = t.ε ∧
      w.X0 = 2 ^ t.h / (c * t.n * t.S * P * (Q * R)) ∧
      w.step = stepFun t.n (2 ^ t.h / (c * t.n * t.S * P * (Q * R))) ∧ w.shift = shift ∧
      w.Cv = 2 * c ∧ w.frac = t.frac + ((t.n / k + 1 : ℕ) : ℝ) / t.n ∧
      w.Aq = 4 ^ t.h / (t.U₂ * Rd) + 1 ∧
      (∀ c'' c₁ n₁ n S τ ordOf, OffTo d c'' c₁ n₁ n S τ ordOf t → OffTo d c'' c₁ n₁ n S τ ordOf w) ∧
      (∀ c₂ n₂ n S, OffFrom d c₂ n₂ n S t → OffFrom d c₂ n₂ n S w) := by
  have hT5 : t.T = 5 := ht.hT
  have hpb : ∏ k ∈ range t.T, t.b k = Q := by
    rw [hT5]
    simp [ht.hb]
  have hpbR : ∏ k ∈ range t.T, (t.b k : ℝ) = Q := by
    rw [hT5]
    simp [ht.hb]
  set t1 := t.appendPos 1 1 one_pos one_pos 0 le_rfl (fun _ _ => 0)
    (fun i _ c' hc' => by omega) (fun i _ c₁ hc₁ c₂ hc₂ _ => by omega)
    (fun i hi => by
      have : IsEmpty {j : ℕ // j < t.n ∧ ¬ ∀ c₁ < 1, ∀ c₂ < 1, ∀ c₁' < 1, ∀ c₂' < 1,
          (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁ + (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂ =
            (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁' + (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂' →
          (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁ = (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁' ∧
            (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂ = (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂'} :=
        ⟨fun ⟨j, _, hj⟩ => hj fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
      rw [Nat.card_of_isEmpty]; simp)
    t.X0 t.step t.shift t.Cv t.hCv t.hX0 le_rfl t.hXstep t.hcop
    (by rw [mul_one]; exact hUle)
    (fun i hi w x hx => by rw [mul_one, ← hAqt]; exact t.hup i hi w x hx)
    (by rw [hpbR, Nat.cast_one, mul_one]; have := t.hvol_ge; rwa [hpbR] at this)
    (by rw [hpbR, Nat.cast_one, mul_one]; have := t.hvol_le; rwa [hpbR] at this) with ht1
  have ht1T : t1.T = 6 := by show t.T + 1 = 6; rw [hT5]
  have ht1b : ∀ k', t1.b k' = if k' = 5 then 1 else t.b k' := by
    intro k'; show (if k' = t.T then 1 else t.b k') = _; rw [hT5]
  have hpb1 : ∏ k ∈ range t1.T, t1.b k = Q := by
    rw [ht1T]
    simp [Finset.prod_range_succ, ht1b, ht.hb]
  have hP1 : t1.P = P := ht.hP
  have hU1 : t1.U₂ = t.U₂ := Nat.mul_one _
  have hXe : Stage.autoX t1 c R = 2 ^ t.h / (c * t.n * t.S * P * (Q * R)) := by
    unfold Stage.autoX
    rw [hpb1, hP1]
    rfl
  have hradT : ∀ k', t1.rad k' = twoLineOptRad p P Rd Q L k' ∨ True := fun _ => Or.inr trivial
  have hr2 : t1.rad 2 = 1 := by
    show (if 2 = t.T then 1 else t.rad 2) = 1
    rw [ht.hrad, hT5]; simp [twoLineRad, simpleRad]
  have hb2 : t1.b 2 = 1 := by
    rw [ht1b]; simp [ht.hb]
  obtain ⟨w, wT, wjL, wjA, wjS, wh, wW, wn, wS, wP, wM, wZ, wε, wρ, wU, wX0, wstep, wsh, wCv,
    wfrac, wAq, wrad, wb, wdg, wdg2, wlab, wsec, woT, woF, wdir⟩ :=
    Stage.fillOpt_spec t1 (by rw [ht1T]; norm_num) (by show 2 ≠ t.jL; rw [ht.hjL]; norm_num)
      (by show 2 ≠ t.jA; rw [ht.hjA]; norm_num) (by show 2 ≠ t.jS; rw [ht.hjS]; norm_num)
      hr2 hb2 q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq c hc
      (by rw [hpb1, hP1]; exact hX) (by rw [hpb1, hP1, hU1]; exact hDD)
      (by rw [hXe]; exact hX0le) (by rw [hXe]; exact hpr) shift (by rw [hXe]; exact hshift)
  rw [hXe] at wX0 wstep
  rw [hU1] at wU wAq
  have hfr1 : t1.frac = t.frac := by
    unfold Stage.frac
    show 1 / (t.n : ℝ) + (if t.S = 1 then (0 : ℝ) else 1 / t.S) + (t.η + 0) + 2 * t.ε =
      1 / (t.n : ℝ) + (if t.S = 1 then (0 : ℝ) else 1 / t.S) + t.η + 2 * t.ε
    ring
  have hdg3' : t1.dg 3 = t.dg 3 := by
    show (if 3 = t.T then _ else t.dg 3) = _
    rw [hT5]; simp
  refine ⟨w, ?_, wh, wW, wn, wS, wZ, wε, wX0, wstep, wsh, wCv, by rw [wfrac, hfr1]; rfl,
    wAq, fun c'' c₁ n₁ n S τ ordOf h => woT d c'' c₁ n₁ n S τ ordOf h,
    fun c₂ n₂ n S h => woF d c₂ n₂ n S h⟩
  refine
    { hP := wP.trans ht.hP
      hM := wM.trans ht.hM
      hT := by rw [wT, ht1T]
      hU := by rw [wU, ht.hU]
      hrad := ?_
      hdir := fun i => wdir d (fun i => c' + i) i (ht.hdir i)
      hlab := fun i => by rw [wlab]; exact ht.hlab i
      hjL := by rw [wjL]; exact ht.hjL
      hjA := by rw [wjA]; exact ht.hjA
      hjS := by rw [wjS]; exact ht.hjS
      hsec := fun σ => by rw [wsec]; exact ht.hsec σ
      hb2 := by rw [wb 2]; simp
      hb3 := by rw [wb 3, ht1b]; simp [ht.hb]
      hb := fun kk h2 h3 => ?_
      hdg2 := wdg2
      hdg3 := fun i x => by rw [wdg 3 (by norm_num), hdg3']; exact ht.hdg3 i x
      hinj := fun i hi x hx y hy e => ht.hinj i (by rw [wn] at hi; exact hi) x hx y hy e
      hρ := by rw [wρ, wW]; exact ht.hρ
      hRd := hRd }
  · funext k'
    rw [wrad k']
    show (if k' = 2 then Rd else if k' = t.T then 1 else t.rad k') = _
    rw [ht.hrad, hT5]
    by_cases h2 : k' = 2
    · simp [h2, twoLineOptRad]
    · by_cases h5 : k' = 5
      · simp [h5, twoLineOptRad]
      · simp [h2, h5, twoLineOptRad, twoLineRad]
  · rw [wb kk]; simp only [h2, ↓reduceIte]; rw [ht1b]
    by_cases h5 : kk = 5
    · simp [h5]
    · simp [h5, ht.hb, h3]


/-- Pure arithmetic of the options position of the stage with two labels. -/
lemma twoLabelOpt_arith (p κ P Q L n S E K' Rd R : ℕ) (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hEK : E ≤ K' * S) (hLE : 2 * L ≤ E) :
    10 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) ≤
      (128 * κ * K' * n * S * P * (Q * R)) ^ 2 := by
  have h1 : 2 * L ≤ K' * S := le_trans hLE hEK
  have h2 : 4 * L ^ 2 ≤ (K' * S) ^ 2 := by nlinarith
  have h3 := opt_pq_le p κ n Rd R hκp hRd16
  have h4 : 4 * (p ^ 2 * Rd) * (4 * L ^ 2) ≤ (κ * n * R) ^ 2 * (K' * S) ^ 2 := Nat.mul_le_mul h3 h2
  have e1 : 10 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) =
      (P ^ 2 * Q ^ 2) * (160 * (4 * (p ^ 2 * Rd) * (4 * L ^ 2))) := by ring
  have e2 : (128 * κ * K' * n * S * P * (Q * R)) ^ 2 =
      (P ^ 2 * Q ^ 2) * (16384 * ((κ * n * R) ^ 2 * (K' * S) ^ 2)) := by ring
  rw [e1, e2]
  refine Nat.mul_le_mul_left _ ?_
  calc 160 * (4 * (p ^ 2 * Rd) * (4 * L ^ 2)) ≤ 160 * ((κ * n * R) ^ 2 * (K' * S) ^ 2) :=
        Nat.mul_le_mul_left _ h4
    _ ≤ 16384 * ((κ * n * R) ^ 2 * (K' * S) ^ 2) := Nat.mul_le_mul_right _ (by norm_num)

lemma twoLabelOpt_X0 (p κ P Q n S E K' R : ℕ) (hκp : 46 * p ≤ κ * n) (hEK : E ≤ K' * S)
    (hR : 1 ≤ R) : 128 * p * P * Q * E ≤ 128 * κ * K' * n * S * P * (Q * R) := by
  have hpn : p ≤ κ * n := by omega
  calc 128 * p * P * Q * E ≤ 128 * (κ * n) * P * Q * (K' * S) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hpn))) hEK
    _ ≤ 128 * (κ * n) * P * Q * (K' * S) * R := Nat.le_mul_of_pos_right _ hR
    _ = _ := by ring

lemma twoLabelOpt_U (p P Q L h : ℕ) (hh : 16 * p * P * Q * L ≤ h) :
    16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) ≤ 4 ^ h := by
  have h1 : h < 2 ^ h := Nat.lt_two_pow_self
  have h2 : (16 * p * P * Q * L) * (16 * p * P * Q * L) ≤ 2 ^ h * 2 ^ h :=
    Nat.mul_le_mul (le_trans hh h1.le) (le_trans hh h1.le)
  have e : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
  rw [e]
  refine le_trans (le_of_eq ?_) h2
  ring

set_option maxHeartbeats 8000000 in
theorem SecPlane.twoLabelOpt {P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {Hs Nd : ℕ} (hSec : SecPlane P M Z d W ε Hs Nd) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (κ Q L E K K' n S c' c₁ n₁ c₂ n₂ : ℕ) [Fact Q.Prime] [Fact L.Prime] (dQ : ℕ → ℤ × ℤ)
    (sd : ℕ → ℕ) (hn : 2 ≤ n) (hnp : n ≤ p) (hcNd : c' + n ≤ Nd) (hcp : c' + n ≤ p)
    (hK : p ≤ K * n) (h1 : c₁ + n₁ ≤ Nd) (h2 : c₂ + n₂ ≤ Nd)
    (d1 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₁ (c₁ + n₁)))
    (d2 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₂ (c₂ + n₂)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)))
    (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E) (hEK : E ≤ K' * S) (hLE : 2 * L ≤ E)
    (hEQ : E ≤ 4 * L * Q) (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hsdlt : ∀ i < S, 2 * sd i < 4 * L ^ 2)
    (hsddec : ∀ i < S, ∀ j < S, ∀ k < S, ∀ l < S, sd i + sd j = sd k + sd l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (128 * κ * K' * n * S * P * (Q * R))) ^ 2) →
      ∃ t : Stage, TwoLabelOptLayout p P M d c' Q L (Stage.planeDigit Q dQ) sd q Rd lam k R A t ∧
        t.h = h ∧ t.W = W ∧ t.n = n ∧ t.S = S ∧ t.Z = Z ∧ t.ε = ε ∧
        t.X0 = 2 ^ h / (128 * κ * K' * n * S * P * (Q * R)) ∧
        t.step = stepFun n (2 ^ h / (128 * κ * K' * n * S * P * (Q * R))) ∧ t.shift = shift ∧
        t.Cv = 2 * ((128 * κ * K' : ℕ) : ℝ) ∧
        t.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        t.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
          ((n / k + 1 : ℕ) : ℝ) / n ∧
        OffTo d c' c₁ n₁ n S τ ordOf t ∧ OffFrom d c₂ n₂ n S t := by
  classical
  have hPp : P.Prime := Fact.out
  have hQ : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := (Fact.out : L.Prime).pos
  have hP0 : 0 < P := hPp.pos
  have hp0 : 0 < p := by omega
  have hκ0 : 0 < κ := opt_a_pos hp0 hκp
  have hK'0 : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with e | e
    · rw [e, zero_mul] at hEK; omega
    · exact e
  obtain ⟨g₀, hg₀⟩ := SecPlane.twoLabel hSec p hp hp3 Q L E K K' n S c' c₁ n₁ c₂ n₂ dQ sd hn hnp
    hcNd hcp hK h1 h2 d1 d2 d3 hS1 hSH hSE hEK hLE hEQ hRS hsdlt hsddec hdetQ
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set D := 128 * κ * K' * n * S * P * (Q * R) with hDdef
  have hD : 0 < D := by positivity
  refine ⟨g₀ + D * (N₀ + 1) + 16 * p * P * Q * L, fun h hh shift τ ordOf hsh => ?_⟩
  have hh0 : g₀ ≤ h := by omega
  have hh1 : D * (N₀ + 1) ≤ h := by omega
  have hh2 : 16 * p * P * Q * L ≤ h := by omega
  obtain ⟨t, tl, t_h, t_W, t_n, t_S, t_Z, t_ε, t_X, t_step, t_shift, t_Cv, t_Aq, t_frac, to1,
    to2⟩ := hg₀ h hh0 (fun _ _ => 0) τ ordOf (fun _ _ => Nat.zero_le _)
  have hXN : N₀ ≤ 2 ^ h / D := (Nat.le_div_iff_mul_le hD).2 (by
    rw [mul_comm]
    have : D * N₀ ≤ D * (N₀ + 1) := Nat.mul_le_mul_left _ (by omega)
    exact le_trans (by omega) (Nat.lt_two_pow_self).le)
  have hDle : D ≤ 2 ^ h := by
    have : D ≤ D * (N₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (by omega) (Nat.lt_two_pow_self).le
  have hUt : t.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) := tl.hU
  have hnS : t.n = n := t_n
  have hSS : t.S = S := t_S
  have hPt : t.P = P := tl.hP
  have hn0 : 0 < n := by omega
  have hDe : 128 * κ * K' * n * S * P * (Q * R) = D := rfl
  have hpr0 : 128 * κ * K' * n * S * P * (Q * R) = (128 * κ * K') * n * S * P * (Q * R) := rfl
  have hA1 : (128 * κ * K') * t.n * t.S * P * (Q * R) ≤ 2 ^ t.h := by
    rw [hnS, hSS, t_h]; exact hDle
  have hA2 : 10 * (t.U₂ * Rd) ≤ ((128 * κ * K') * t.n * t.S * P * (Q * R)) ^ 2 := by
    rw [hUt, hnS, hSS]
    exact twoLabelOpt_arith p κ P Q L n S E K' Rd R hκp hRd16 hEK hLE
  have hA3 : 2 ^ t.h / ((128 * κ * K') * t.n * t.S * P * (Q * R)) ≤ t.X0 := by
    rw [hnS, hSS, t_h, t_X]
    refine Nat.div_le_div_left ?_ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hp0) hP0) hQ) (by omega))
    exact twoLabelOpt_X0 p κ P Q n S E K' R hκp hEK hRpos
  have hA4 : t.n ≤ ((Ioc (2 ^ t.h / ((128 * κ * K') * t.n * t.S * P * (Q * R)))
      (4 * (2 ^ t.h / ((128 * κ * K') * t.n * t.S * P * (Q * R))))).filter Nat.Prime).card := by
    rw [hnS, hSS, t_h]
    exact hN₀ _ hXN
  obtain ⟨w, wl, w_h, w_W, w_n, w_S, w_Z, w_ε, w_X, w_step, w_shift, w_Cv, w_frac, w_Aq, wo1,
    wo2⟩ := TwoLabelLayout.optify tl (by rw [t_Aq, t_h, hUt])
      (by rw [hUt, t_h]; exact twoLabelOpt_U p P Q L h hh2)
      q Rd lam hlam R k hk hRpos hRq hRd A hco hAR hAq (128 * κ * K') (Nat.mul_pos (Nat.mul_pos (by norm_num) hκ0) hK'0)
      hA1 hA2 hA3 hA4 shift (by rw [hnS, hSS, t_h]; exact hsh)
  have hw1 : w.n = n := w_n.trans hnS
  have hw2 : w.S = S := w_S.trans hSS
  refine ⟨w, wl, w_h.trans t_h, w_W.trans t_W, hw1, hw2, w_Z.trans t_Z, w_ε.trans t_ε, ?_, ?_,
    w_shift, w_Cv, ?_, ?_, ?_, ?_⟩
  · rw [w_X, hnS, hSS, t_h]
  · rw [w_step, hnS, hSS, t_h]
  · rw [w_Aq, t_h, hUt]
  · rw [w_frac, t_frac, hnS]
  · exact wo1 _ _ _ _ _ _ _ to1
  · exact wo2 _ _ _ _ to2


end CillerueloQuasiSidon
