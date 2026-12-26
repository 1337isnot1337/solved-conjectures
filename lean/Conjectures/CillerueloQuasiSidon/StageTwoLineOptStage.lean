import Conjectures.CillerueloQuasiSidon.StageLineInsOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLineStage
import Conjectures.CillerueloQuasiSidon.StageLineReadyOpt
import Conjectures.CillerueloQuasiSidon.StageSecOptBase
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# The younger stage of the insertion of a line over a stage with options exists

`TwoLineOptLayout.of_optData`: the `Stage.optify` of a `TwoLineLayout` stage is a
`TwoLineOptLayout` stage. `ClassData.twoLineStageOpt`: from class data, for every large level
`h` and any shifts `shift`, `τ`, `ordOf` there is a stage `s` (a `TwoLineOptLayout` stage, the
`Stage.restep` of an optified `TwoLineLayout` stage) at level `h + W` with
`X0 = ⌊2^{h+W} / (D (4 L))⌋`, `D = 128 p n P Q R`, steps `stepFun n ⌊⌊2^h / D⌋ 2^W / (2 L)⌋`, the
given shifts, the offsets of `τ` towards the class `c₁` and the accuracy towards the class `c` of
the older stage. These are the hypotheses on the younger stage of `exists_line_insertion_opt`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The `TwoLineOptLayout` of the `Stage.optify` of a `TwoLineLayout` stage. -/
lemma TwoLineOptLayout.of_optData {p P M c Q L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ}
    {b u : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hb : TwoLineLayout p P M d c Q L dig b)
    (hu : OptData b q Rd lam R k A cA shift u) :
    TwoLineOptLayout p P M d c Q L dig q Rd lam k R A u := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU', hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hbb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have hTu : u.T = 6 := by rw [hT', hb.hT]
  have hPu : u.P = P := hP.trans hb.hP
  refine
    { hP := hPu
      hM := hM.trans hb.hM
      hS := by rw [hS', hb.hS]
      hT := hTu
      hU := by rw [hU', hb.hU]
      hrad := ?_
      hdir := fun i => hdir d (fun i => c + i) i (hb.hdir i)
      hlab := fun i => by rw [hlab]; exact hb.hlab i
      hjL := by rw [hjL', hb.hjL]
      hjA := by rw [hjA', hb.hjA]
      hjS := by rw [hjS', hb.hT]
      hsec := fun i => by rw [hsec]; exact hb.hsec i
      hb2 := by rw [hbb 2]; simp
      hb3 := by rw [hbb 3, hb.hT]; simp [hb.hb]
      hb4 := by rw [hbb 4, hb.hT]; simp [hb.hb]
      hb := fun kk h2 h3 h4 => by
        rw [hbb kk, hb.hT]
        by_cases h5 : kk = 5
        · simp [h5]
        · simp [h2, h5, hb.hb, h3, h4]
      hdg2 := hdg2
      hdg3 := fun i x => by
        rw [hdg 3 (by omega) (by rw [hb.hT]; omega)]
        exact hb.hdg3 i x
      hdg4 := fun i x => by
        rw [hdg 4 (by omega) (by rw [hb.hT]; omega)]
        exact hb.hdg4 i x
      hinj := fun i hi x hx y hy e => hb.hinj i (by rw [← hn]; exact hi) x hx y hy e
      hρ := by rw [hρ, hb.hρ, hW]
      hRd := hRd }
  funext kk
  rw [hrad kk, hb.hT, hb.hrad]
  by_cases h2 : kk = 2
  · simp [h2, twoLineOptRad]
  by_cases h5 : kk = 5
  · simp [h5, twoLineOptRad]
  by_cases h3 : kk = 3
  · simp [h3, twoLineOptRad, twoLineRad]
  by_cases h4 : kk = 4
  · simp [h4, twoLineOptRad, twoLineRad]
  · simp [h2, h3, h4, h5, twoLineOptRad, twoLineRad]

end Stage

lemma TwoLineLayout.prod_b {p P M c Q L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {v : Stage}
    (hv : TwoLineLayout p P M d c Q L dig v) : ∏ k ∈ range v.T, v.b k = Q * L := by
  rw [hv.hT]
  simp [Finset.prod_range_succ, hv.hb]

/-- **The options position on a stage with two lines.** -/
theorem exists_optify_twoLine {p P M c Q L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {v : Stage}
    (hv : TwoLineLayout p P M d c Q L dig v) (_hn : 2 ≤ v.n) (hP : 0 < P) (hQpos : 0 < Q)
    (hLpos : 0 < L) (q Rd : ℕ)
    [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (Rc k : ℕ) (hk : 0 < k) (hRpos : 0 < Rc)
    (hR : Rc ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, Rc ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * Rc < q)
    (hp : 0 < p) (κ : ℕ) (hap : 46 * p ≤ κ * v.n) (N₀ : ℕ)
    (hN₀ : ∀ N, N₀ ≤ N → v.n ≤ ((Ioc N (4 * N)).filter Nat.Prime).card)
    (hX0 : v.X0 = 2 ^ v.h / (512 * p * P * Q * L))
    (hbig : 512 * κ * v.n * 1 * P * ((Q * L) * Rc) * (N₀ + 1) ≤ 2 ^ v.h)
    (hRd16 : Rd ≤ 512 * Rc ^ 2)
    (shift : ℕ → ℕ → ℕ)
    (hshift : ∀ i w, shift i w ≤ (2 ^ v.h / (512 * κ * v.n * P * Q * L * Rc)) ^ 2) :
    ∃ u, Stage.OptData v q Rd lam Rc k A (512 * κ) shift u := by
  have hprod := hv.prod_b
  have hS := hv.hS
  have hPv := hv.hP
  have hDle : 512 * p * P * Q * L ≤ 512 * κ * v.n * v.S * v.P * ((∏ k ∈ range v.T, v.b k) * Rc) := by
    rw [hprod, hS, hPv]
    have : 1 ≤ Rc := hRpos
    have hpan : p ≤ κ * v.n := by omega
    calc 512 * p * P * Q * L ≤ 512 * (κ * v.n) * P * Q * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ hpan)))
      _ ≤ 512 * (κ * v.n) * P * Q * L * Rc := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  obtain ⟨cX, cX0, cpr⟩ := auto_conds v (512 * κ) Rc N₀ (512 * p * P * Q * L) (by positivity) hDle
    hX0 (by rw [hprod, hS, hPv]; simpa using hbig) hN₀
  have hrad1 : v.rad v.jS = 1 := by rw [hv.hjS, hv.hrad]; simp [twoLineRad, simpleRad]
  have hautoX : Stage.autoX v (512 * κ) Rc = 2 ^ v.h / (512 * κ * v.n * P * Q * L * Rc) := by
    unfold Stage.autoX
    rw [hprod, hS, hPv]
    congr 1
    ring
  have hU' : 10 * (v.U₂ * Rd) ≤
      (512 * κ * v.n * v.S * v.P * ((∏ k ∈ range v.T, v.b k) * Rc)) ^ 2 := by
    rw [hv.hU, hprod, hS, hPv]
    have e1 : 10 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) =
        (P ^ 2 * Q ^ 2 * L ^ 2) * (2560 * (p ^ 2 * Rd)) := by ring
    have e2 : (512 * κ * v.n * 1 * P * ((Q * L) * Rc)) ^ 2 =
        (P ^ 2 * Q ^ 2 * L ^ 2) * (262144 * (κ * v.n * Rc) ^ 2) := by ring
    have := opt_pq_le p κ v.n Rd Rc hap hRd16
    rw [e1, e2]
    refine Nat.mul_le_mul_left _ ?_
    calc 2560 * (p ^ 2 * Rd) = 640 * (4 * (p ^ 2 * Rd)) := by ring
      _ ≤ 640 * (κ * v.n * Rc) ^ 2 := Nat.mul_le_mul_left _ this
      _ ≤ 262144 * (κ * v.n * Rc) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  exact Stage.optData_of_optify v hrad1 hv.hjS q Rd lam hlam Rc k hk hRpos hR hRd A hco hAR hAq
    (512 * κ) (by have := opt_a_pos hp hap; omega) cX hU' cX0 (by simpa using cpr) shift (by rw [hautoX]; exact hshift)

/-- Replacing the steps and shifts of a stage does not change its layout. -/
lemma TwoLineOptLayout.restep {p P M c Q L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {q Rd : ℕ}
    [Fact q.Prime] {lam : ZMod q} {k R : ℕ} {A : ℕ → ℕ} {s : Stage}
    (h : TwoLineOptLayout p P M d c Q L dig q Rd lam k R A s) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ)
    (h1 : ∀ i < s.n, s.X0 ≤ step i)
    (h2 : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (h3 : ∀ i < s.n, ∀ w, ∀ x < s.X0, 2 * (step i * x + shift i w) < s.Aq) :
    TwoLineOptLayout p P M d c Q L dig q Rd lam k R A (s.restep step shift h1 h2 h3) :=
  { hP := h.hP, hM := h.hM, hS := h.hS, hT := h.hT, hU := h.hU, hrad := h.hrad, hdir := h.hdir,
    hlab := h.hlab, hjL := h.hjL, hjA := h.hjA, hjS := h.hjS, hsec := h.hsec, hb2 := h.hb2,
    hb3 := h.hb3, hb4 := h.hb4, hb := h.hb, hdg2 := h.hdg2, hdg3 := h.hdg3, hdg4 := h.hdg4,
    hinj := h.hinj, hρ := h.hρ, hRd := h.hRd }

set_option maxHeartbeats 8000000 in
theorem ClassData.twoLineStageOpt {p κ P M Z Q L : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact P.Prime]
    [Fact Q.Prime] [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p P M Z d W ε n K)
    (hW3 : 3 ≤ W) (hp3 : 3 ≤ p) (hn : 2 ≤ n) (hK : p ≤ K * n)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hDD : 64 * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd) ≤
      (128 * κ * n * P * Q * R) * (128 * κ * n * P * Q * R))
    (c' c₁ c : ℕ) (h0 : c' + n ≤ p) (h1 : c₁ + n ≤ p) (h2 : c + n ≤ p) (hcL : c' + n ≤ L)
    (d1 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c₁ (c₁ + n)))
    (d2 : Disjoint (Set.Ico c' (c' + n)) (Set.Ico c (c + n)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c (c + n))) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ (h + W) / ((128 * κ * n * P * Q * R) * (4 * L))) ^ 2) →
      ∃ s : Stage, s.h = h + W ∧ s.W = W ∧ s.n = n ∧ s.Z = Z ∧ s.ε = ε ∧
        TwoLineOptLayout p P M d c' Q L (Stage.planeDigit Q dQ) q Rd lam k R A s ∧
        s.X0 = 2 ^ (h + W) / ((128 * κ * n * P * Q * R) * (4 * L)) ∧
        s.step = stepFun n (2 ^ h / (128 * κ * n * P * Q * R) * 2 ^ W / (2 * L)) ∧
        s.shift = shift ∧ s.Cv = 2 * ((512 * κ : ℕ) : ℝ) ∧
        s.frac = 1 / n + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        s.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 ∧
        OffTo d c' c₁ n n 1 τ ordOf s ∧ OffFrom d c n n 1 s := by
  classical
  have hLpos : 0 < L := (Fact.out : L.Prime).pos
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hQpos : 0 < Q := (Fact.out : Q.Prime).pos
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hRdpos : 0 < Rd := by omega
  have hppos : 0 < p := by omega
  have hnpos : 0 < n := by omega
  have hκpos : 0 < κ := opt_a_pos hppos hκp
  set D := 128 * κ * n * P * Q * R with hDdef
  set U := 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * Rd with hUdef
  have hD : 0 < D := by positivity
  obtain ⟨g₁, hg₁⟩ := hC.twoLineStage (Q := Q) (L := L) (dQ := dQ) hW3 hp3 hK hdetQ c' c₁ c h0
    h1 h2 hcL d1 d2 d3
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C := 2 * L * N₀ + 4 * L + 1 with hCdef
  refine ⟨g₁ + D * C + D * (4 * L) * (N₀ + 1), fun h hh shift τ ordOf hshift => ?_⟩
  set X0 := 2 ^ h / D with hX0
  set X1 := 2 ^ (h + W) / D with hX1
  have hCX : C ≤ X0 := (Nat.le_div_iff_mul_le hD).2
    (by rw [mul_comm]; exact le_trans (by omega) (Nat.lt_two_pow_self).le)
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
  have hsq1 : 64 * U * (X1 * X1) ≤ 4 ^ (h + W) := by
    refine le_trans ?_ (hsq (h + W))
    calc 64 * U * (X1 * X1) ≤ D * D * (X1 * X1) := Nat.mul_le_mul_right _ hDD
      _ = _ := by ring
  -- the nonoptified stage
  have hD0 : D ≤ D * 1 := by omega
  have hshift0 : ∀ i w, shift i w ≤ (2 ^ (h + W) / (32 * p * (4 * Q * P) * (4 * L))) ^ 2 := by
    intro i w
    refine le_trans (hshift i w) (Nat.pow_le_pow_left ?_ 2)
    refine Nat.div_le_div_left ?_ (by positivity)
    have : 32 * p * (4 * Q * P) ≤ D := by
      rw [hDdef]
      have hpn : p ≤ κ * n := by omega
      calc 32 * p * (4 * Q * P) = 128 * p * P * Q := by ring
        _ ≤ 128 * (κ * n) * P * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ hpn))
        _ ≤ 128 * (κ * n) * P * Q * R := Nat.le_mul_of_pos_right _ hRpos
        _ = _ := by ring
    exact Nat.mul_le_mul_right _ this
  obtain ⟨s0, s0_h, s0_W, s0_n, s0_Z, s0_ε, lay0, s0_X, -, -, -, s0_frac, -, off1, off2⟩ :=
    hg₁ h (by omega) shift τ ordOf hshift0
  have hs0n : 2 ≤ s0.n := by rw [s0_n]; exact hn
  have hX0' : s0.X0 = 2 ^ s0.h / (512 * p * P * Q * L) := by
    rw [s0_X, s0_h]
    congr 1
    ring
  have hbig : 512 * κ * s0.n * 1 * P * ((Q * L) * R) * (N₀ + 1) ≤ 2 ^ s0.h := by
    rw [s0_n, s0_h]
    calc 512 * κ * n * 1 * P * ((Q * L) * R) * (N₀ + 1) = D * (4 * L) * (N₀ + 1) := by
          rw [hDdef]; ring
      _ ≤ h := by omega
      _ ≤ 2 ^ h := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (h + W) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsh' : ∀ i w, shift i w ≤ (2 ^ s0.h / (512 * κ * s0.n * P * Q * L * R)) ^ 2 := by
    intro i w
    have e : 512 * κ * s0.n * P * Q * L * R = D * (4 * L) := by rw [s0_n, hDdef]; ring
    rw [e, s0_h]
    exact hshift i w
  obtain ⟨u, hu⟩ := exists_optify_twoLine lay0 hs0n hPpos hQpos hLpos q Rd lam hlam R k hk hRpos hR hRd A
    hco hAR hAq hppos κ (by rw [s0_n]; exact hκp) N₀ (fun N hN => by rw [s0_n]; exact hN₀ N hN) hX0' hbig hRd16 shift hsh'
  have huX : u.X0 = X1 / (4 * L) := by
    rw [hu.hX0]
    unfold Stage.autoX
    rw [lay0.prod_b, lay0.hS, lay0.hP, s0_h, s0_n, hX1, Nat.div_div_eq_div_mul]
    congr 1
    rw [hDdef]; ring
  -- the new steps
  set Y := X0 * 2 ^ W / (2 * L) with hY
  have hYN : N₀ ≤ Y := by
    rw [hY, Nat.le_div_iff_mul_le (by omega)]
    calc N₀ * (2 * L) = 2 * L * N₀ := by ring
      _ ≤ X0 := by omega
      _ ≤ X0 * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
  have haY : X1 / (4 * L) ≤ Y := by
    rw [hY]
    calc X1 / (4 * L) ≤ (2 * (X0 * 2 ^ W)) / (4 * L) := Nat.div_le_div_right hX1up
      _ = (X0 * 2 ^ W) / (2 * L) := by
        rw [show 4 * L = 2 * (2 * L) by ring]
        exact Nat.mul_div_mul_left _ _ (by norm_num)
  obtain ⟨hstep, hinj⟩ := stepFun_spec (hN₀ Y hYN)
  have hun : u.n = n := by rw [hu.hn, s0_n]
  have hAqu : u.Aq = 4 ^ (h + W) / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1 := by
    rw [hu.hAq, s0_h, lay0.hU]
  have hr1 : ∀ i < u.n, u.X0 ≤ stepFun n Y i := by
    intro i hi
    rw [hun] at hi
    rw [huX]
    exact le_trans haY (hstep i hi).2.1.le
  have hr2 : ∀ i < u.n, ∀ j < u.n, i ≠ j → Nat.Coprime (stepFun n Y i) (stepFun n Y j) := by
    rw [hun]
    exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
      (fun e => hij (hinj i hi j hj e))
  have hshX : ∀ i w, shift i w ≤ (X1 / (4 * L)) * (X1 / (4 * L)) := by
    intro i w
    have := hshift i w
    rw [sq] at this
    have e : 2 ^ (h + W) / (D * (4 * L)) = X1 / (4 * L) := by
      rw [hX1, Nat.div_div_eq_div_mul]
    rw [e] at this
    exact this
  have hr3 : ∀ i < u.n, ∀ w, ∀ x < u.X0,
      2 * (stepFun n Y i * x + shift i w) < u.Aq := by
    intro i hi w x hx
    rw [hun] at hi
    rw [huX] at hx
    rw [hAqu]
    set a := X1 / (4 * L) with ha
    have haB : a * (4 * L) ≤ X1 := Nat.div_mul_le_self _ _
    have hYA : Y * (2 * L) ≤ X1 := le_trans (Nat.div_mul_le_self _ _) hmul
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    have e1 : stepFun n Y i * x ≤ 4 * Y * a :=
      Nat.mul_le_mul (le_trans (hstep i hi).2.2 le_rfl) hx.le
    have e2 : (4 * Y * a) * (8 * L * L) ≤ 4 * (X1 * X1) := by
      calc (4 * Y * a) * (8 * L * L) = 4 * ((Y * (2 * L)) * (a * (4 * L))) := by ring
        _ ≤ 4 * (X1 * X1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hYA haB)
    have e3 : a * a * (8 * L * L) ≤ X1 * X1 := by
      calc a * a * (8 * L * L) ≤ a * a * (16 * L * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = (a * (4 * L)) * (a * (4 * L)) := by ring
        _ ≤ X1 * X1 := Nat.mul_le_mul haB haB
    have e4 : (stepFun n Y i * x + shift i w) * (8 * L * L) ≤ 5 * (X1 * X1) := by
      have : shift i w ≤ a * a := hshX i w
      calc (stepFun n Y i * x + shift i w) * (8 * L * L)
          ≤ (4 * Y * a + a * a) * (8 * L * L) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add e1 this)
        _ = (4 * Y * a) * (8 * L * L) + a * a * (8 * L * L) := by ring
        _ ≤ 5 * (X1 * X1) := by omega
    calc 2 * (stepFun n Y i * x + shift i w) * (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) *
          Rd)
        = ((stepFun n Y i * x + shift i w) * (8 * L * L)) * U := by rw [hUdef]; ring
      _ ≤ (5 * (X1 * X1)) * U := Nat.mul_le_mul_right _ e4
      _ ≤ 64 * U * (X1 * X1) := by
        calc (5 * (X1 * X1)) * U = 5 * (U * (X1 * X1)) := by ring
          _ ≤ 64 * (U * (X1 * X1)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = _ := by ring
      _ ≤ _ := hsq1
  refine ⟨u.restep (stepFun n Y) shift hr1 hr2 hr3, ?_, ?_, ?_, ?_, ?_,
    (Stage.TwoLineOptLayout.of_optData lay0 hu).restep _ _ hr1 hr2 hr3, ?_, rfl, rfl, ?_, ?_, ?_,
    ?_, ?_⟩
  · show u.h = h + W
    rw [hu.hh, s0_h]
  · show u.W = W
    rw [hu.hW, s0_W]
  · show u.n = n
    exact hun
  · show u.Z = Z
    rw [hu.hZ, s0_Z]
  · show u.ε = ε
    have e : u.ε = s0.ε := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e, -⟩ := hu
      exact e
    rw [e, s0_ε]
  · show u.X0 = _
    rw [huX, hX1, Nat.div_div_eq_div_mul]
  · show u.Cv = _
    exact hu.hCv
  · show u.frac = _
    rw [hu.hfrac, s0_frac, s0_n]
  · exact hAqu
  · refine hu.offTo ?_
    intro i hi σ hσ j hj1 hj2 w x z
    obtain rfl := Nat.lt_one_iff.1 hσ
    exact off1 i hi j hj1 hj2 w x z
  · refine hu.offFrom ?_
    intro i hi σ hσ j hj1 hj2 w x z
    obtain rfl := Nat.lt_one_iff.1 hσ
    have := off2 i hi (j - c) (by omega) w x z
    rwa [Nat.add_sub_cancel' hj1] at this


end CillerueloQuasiSidon
