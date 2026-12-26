import Conjectures.CillerueloQuasiSidon.StageLineReadyOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneBoundaryOpt
import Mathlib.Tactic

/-!
# Facts for the change of plane with options positions

The older stage of a change of plane is a `Stage.restep` of the `Stage.optify` of a stage with a
line position (`ExtraLayout.switchOldOpt`, `SwitchOldOpt.restep`); the options decode at the
boundary (`hdecD_opt`).
-/

open Finset

namespace CillerueloQuasiSidon

/-- The options of the two stages of a change of plane decode from the sum of the option
digits. -/
lemma hdecD_opt {s t : Stage} {q Rc k : ℕ} [Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0)
    (hk : 0 < k) (A1 A2 : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, Nat.Coprime (A1 r) (A2 r'))
    (hAR1 : ∀ r < k, Rc ≤ A1 r) (hAR2 : ∀ r < k, Rc ≤ A2 r)
    (hAq : ∀ r < k, ∀ r' < k, (A1 r + A2 r') * Rc < q) (hs2 : 2 < s.T) (ht2 : 2 < t.T)
    (hbs : ∀ μ : s.Mk, s.Valid μ → μ.2.2.2.2 ⟨2, hs2⟩ < Rc)
    (hbt : ∀ ν : t.Mk, t.Valid ν → ν.2.2.2.2 ⟨2, ht2⟩ < Rc) :
    ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      optDigit q lam (A1 (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, hs2⟩) +
        optDigit q lam (A2 (ν.1.1 % k)) (ν.2.2.2.2 ⟨2, ht2⟩) =
      optDigit q lam (A1 (μ'.1.1 % k)) (μ'.2.2.2.2 ⟨2, hs2⟩) +
        optDigit q lam (A2 (ν'.1.1 % k)) (ν'.2.2.2.2 ⟨2, ht2⟩) →
      optDigit q lam (A1 (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, hs2⟩) =
        optDigit q lam (A1 (μ'.1.1 % k)) (μ'.2.2.2.2 ⟨2, hs2⟩) ∧
      optDigit q lam (A2 (ν.1.1 % k)) (ν.2.2.2.2 ⟨2, ht2⟩) =
        optDigit q lam (A2 (ν'.1.1 % k)) (ν'.2.2.2.2 ⟨2, ht2⟩) := by
  intro μ μ' ν ν' hc hc' e1 e2 hsum
  obtain ⟨hμ, hν⟩ := Stage.crs_valid hc
  obtain ⟨hμ', hν'⟩ := Stage.crs_valid hc'
  rw [← e1, ← e2] at hsum
  have hmk := Nat.mod_lt μ.1.1 hk
  have hnk := Nat.mod_lt ν.1.1 hk
  obtain ⟨o1, o2⟩ := option_pair_decode_coprime q hlam (hco _ hmk _ hnk) (hAR1 _ hmk)
    (hAR2 _ hnk) (hAq _ hmk _ hnk) (hbs μ hμ) (hbs μ' hμ') (hbt ν hν) (hbt ν' hν') hsum
  rw [← e1, ← e2, o1, o2]
  exact ⟨rfl, rfl⟩

/-- `SwitchOldOpt` is unchanged by other steps and shifts. -/
lemma SwitchOldOpt.restep {p P' c : ℕ} [Fact P'.Prime] {d d' : ℕ → ℤ × ℤ} {rad : ℕ → ℕ}
    {u : Stage} {sB dO : u.Mk → ℕ} (h : SwitchOldOpt p P' d d' c rad u sB dO) (st : ℕ → ℕ)
    (sh : ℕ → ℕ → ℕ) (h1 h2 h3) : SwitchOldOpt p P' d d' c rad (u.restep st sh h1 h2 h3) sB dO :=
  { hS := h.hS
    hdir := h.hdir
    hρ := h.hρ
    hsB := h.hsB
    hdO := h.hdO
    hlower := h.hlower
    hmk := h.hmk }

/-- A stage with a line position and an options position is the older stage of a change of
plane. -/
lemma ExtraLayout.switchOldOpt {p P M c L : ℕ} [Fact p.Prime] [Fact L.Prime]
    {d d' : ℕ → ℤ × ℤ} {v u : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {Rc k : ℕ}
    {A : ℕ → ℕ} {cA : ℕ} {shift : ℕ → ℕ → ℕ}
    (hv : ExtraLayout p P M d c L (Stage.planeDigit L d') v)
    (hu : Stage.OptData v q Rd lam Rc k A cA shift u) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : Rc ≤ q) (h3T : 3 < u.T) (h2T : 2 < u.T) :
    SwitchOldOpt p L d d' c (switchRadOpt p u.P L Rd) u (fun μ => μ.2.2.2.2 ⟨3, h3T⟩)
      (fun μ => optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩)) := by
  have hb3 : v.b 3 = L := by rw [hv.hb]; simp
  refine SwitchOldOpt.of_optify hu hv.hT hv.hjL hv.hjA hv.hS (hv.hdir) hv.hlab hv.hsec
    ?_ ?_ hb3 ?_ ?_ hlam hk hAc hRq h3T h2T
  · rw [hv.hρ, hv.hM]
  · intro kk hkk
    rw [hv.hrad, hv.hP]
    interval_cases kk <;> simp [lineRad, simpleRad, switchRad]
  · intro kk hkk
    rw [hv.hb]
    simp [hkk]
  · intro i x
    rw [hv.hdg 3 i x]

/-- `OptLineLayout` is unchanged by other steps and shifts. -/
lemma OptLineLayout.restep {p P M c L q Rd k R : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ}
    [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {u : Stage}
    (h : OptLineLayout p P M d c L dig q Rd lam k R A u) (st : ℕ → ℕ) (sh : ℕ → ℕ → ℕ) (h1 h2 h3) :
    OptLineLayout p P M d c L dig q Rd lam k R A (u.restep st sh h1 h2 h3) :=
  { hP := h.hP
    hM := h.hM
    hS := h.hS
    hT := h.hT
    hU := h.hU
    hrad := h.hrad
    hdir := h.hdir
    hlab := h.hlab
    hjL := h.hjL
    hjA := h.hjA
    hjS := h.hjS
    hsec := h.hsec
    hb2 := h.hb2
    hb3 := h.hb3
    hb := h.hb
    hdg2 := h.hdg2
    hdg3 := h.hdg3
    hinj := h.hinj
    hρ := h.hρ
    hRd := h.hRd }

/-- **A `LineClassOpt` stage** from the `Stage.OptData` of a stage with a line position, for
the canonical steps. -/
lemma LineClassOpt.of_data {p a R M Z L : ℕ} [Fact L.Prime] {d dL : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {n K j q Rd Rc k : ℕ} [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {v u : Stage} {H : ℕ}
    {shift : ℕ → ℕ → ℕ}
    (hv : ExtraLayout p R M d (cls n j) L (Stage.planeDigit L dL) v)
    (hu : Stage.OptData v q Rd lam Rc k A (128 * a) shift u) (vh : v.h = H) (vW : v.W = W)
    (vn : v.n = n) (vZ : v.Z = Z) (vfrac : v.frac = 1 / n + 1 / n + 2 * ε)
    (hprimes : n ≤ ((Ioc (2 ^ H / (128 * a * n * R * L * Rc))
      (4 * (2 ^ H / (128 * a * n * R * L * Rc)))).filter Nat.Prime).card)
    (hsh : ∀ i w, shift i w ≤ (2 ^ H / (128 * a * n * R * L * Rc)) ^ 2)
    (younger : ∀ i < n, ∀ l, cls n (j + 2) ≤ l → l < cls n (j + 2) + n → ∀ w x (z : Fin u.Z),
      Near (((crd (dirZ u.P d l) (u.dir i) (u.off i 0 w x z)).1.val : ℝ) / u.P) u.ρ ∧
      Near (((crd (dirZ u.P d l) (u.dir i) (u.off i 0 w x z)).2.val : ℝ) / u.P -
        ((z.val : ℕ) : ℝ) / u.M) u.ρ) :
    LineClassOpt p a R M Z L d dL W ε n K j q Rd Rc k lam A v u := by
  have hu0 := hu
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU', hX0, hstep, hshf, hCv,
    hfr, hAq, hrad, hbb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have huh : u.h = H := hh.trans vh
  have hX : u.X0 = 2 ^ H / (128 * a * n * R * L * Rc) := by
    rw [hX0]
    unfold Stage.autoX
    rw [hv.prod_b, hv.hS, hv.hP, vn, vh]
    congr 1
    ring
  obtain ⟨hst, -⟩ := stepFun_spec hprimes
  refine
    { lay := hv
      opt := ⟨shift, hu0⟩
      hW := hW.trans vW
      hn := hn.trans vn
      hCv := hCv
      hfrac := by rw [hfr, vfrac, vn]
      hZ := hZ.trans vZ
      hX := by rw [huh]; exact hX
      hstep := by rw [hstep, hX0, vn]
      hstepP := fun i hi => by
        have hsteq : u.step = stepFun n u.X0 := by rw [hstep, hX0, vn]
        rw [hsteq, hX]
        exact hst i hi
      hshift := fun i hi w => by
        rw [hshf, hX]
        exact hsh i w
      hAq := by rw [hAq, hv.hU, hh]
      younger := younger }

/-- The first index of the optified stage with a line position. -/
lemma Stage.OptData.X0_line {p a P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {v u : Stage}
    {q Rd : ℕ} {lam : ZMod q} {Rc k : ℕ} {A : ℕ → ℕ} {shift : ℕ → ℕ → ℕ}
    (hv : ExtraLayout p P M d c L dig v) (hu : Stage.OptData v q Rd lam Rc k A (128 * a) shift u) :
    u.X0 = 2 ^ v.h / (128 * a * v.n * P * L * Rc) := by
  rw [hu.hX0]
  unfold Stage.autoX
  rw [hv.prod_b, hv.hS, hv.hP]
  congr 1
  ring

/-- The choice at position `2` of a valid mark of an exchanged stage is below `R`. -/
lemma Stage.swapPlane5_choice2_lt {p P M c L q Rd k R : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ}
    [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {u : Stage}
    (hu : OptLineLayout p P M d c L dig q Rd lam k R A u)
    {ν : (u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS).Mk}
    (hν : (u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS).Valid ν)
    (h2 : 2 < (u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS).T) : ν.2.2.2.2 ⟨2, h2⟩ < R := by
  obtain ⟨a, -, hm⟩ := hν
  have := ((u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS).mem_marks.1 hm).2.2.2.2.2 ⟨2, h2⟩
  have hb : (u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS).b 2 = u.b (Equiv.swap 1 3 2) := rfl
  rw [hb, Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num), hu.hb2] at this
  exact this

/-- A stage after a change of plane with an options position `2`, which can be continued: the
exchange of a `LineReadyOpt` stage. -/
def LineStartOpt (p a R M Z L : ℕ) [Fact L.Prime] (d dL : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n K j q Rd Rc k : ℕ) [Fact q.Prime] (lam : ZMod q) (A : ℕ → ℕ) (t : Stage) : Prop :=
  ∃ (v u : Stage) (hT : u.T = 5) (hL : u.jL = 0) (hA : u.jA = 1) (hS : u.jS = 4),
    t = u.swapPlane5 hT hL hA hS ∧ LineReadyOpt p a R M Z L d dL W ε n K j q Rd Rc k lam A v u

end CillerueloQuasiSidon
