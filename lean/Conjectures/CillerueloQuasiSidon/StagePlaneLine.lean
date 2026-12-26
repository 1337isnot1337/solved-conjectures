import Conjectures.CillerueloQuasiSidon.StageSwitch
import Conjectures.CillerueloQuasiSidon.StageLine
import Mathlib.Tactic

/-!
# The two stages of a change of the active plane

`Stage.addPlaneLine` appends to a stage of the layout of `exists_stage` a fourth position which is
an inactive line position of a plane `𝔽_{P'}^2`: a mark of label `i` carries `x · d'_{c+i}`,
`x < P'`. `Stage.swapPlane` exchanges the positions `1` and `3`, so that the active plane sits at
position `3`.

* `SwitchOld.addPlaneLine`: the stage with a line of the new plane satisfies `SwitchOld`;
* `SwitchNew.swapPlane`: a stage of the new plane, with a line of the old plane appended and the two
  positions exchanged, satisfies `SwitchNew`.

So the two hypotheses on the stages of `Stage.crs_inj_switch` are satisfied by these builders. The
steps, shifts and boundary data are not chosen here, and no instance of the whole change of plane
is constructed.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The lower radices at a change of plane: label, old plane, radix `1`, new plane. -/
def switchRad (p P P' : ℕ) : ℕ → ℕ := fun k =>
  if k = 0 then 4 * p ^ 2 else if k = 1 then 4 * P ^ 2 else if k = 2 then 1 else 4 * P' ^ 2

namespace Stage

/-- The packed lower part of a stage with four positions, from its digits. -/
lemma lower_eq_four (s : Stage) (hT : s.T = 4) (rad : ℕ → ℕ) (hr : ∀ k < 4, rad k = s.rad k)
    (p Q : ℕ) (x : ZMod p) (pt : ZMod Q × ZMod Q) (other : ℕ → ℕ) (m : s.Mk)
    (hd : ∀ k < 4, s.digit m k = lowerDigits p Q x pt other k) :
    s.lower m = lowerOf rad 4 p Q x pt other := by
  unfold lower lowerOf
  refine Eq.trans (congrArg (pack s.rad (s.digit m)) hT) ?_
  simp [pack, Finset.prod_range_succ, hd, hr]

/-- A mark of a stage with one secondary label is determined by its label, code input, word, index,
travel and the choice in the only position with more than one choice. -/
lemma mk_ext_at {s : Stage} (hS : s.S = 1) (k₀ : ℕ) (hb : ∀ k, k ≠ k₀ → s.b k = 1) {a a' : ℕ}
    {μ μ' : s.Mk} (hμ : μ ∈ s.marks a) (hμ' : μ' ∈ s.marks a') (h1 : μ.1.1 = μ'.1.1)
    (hz : μ.1.2.2.val = μ'.1.2.2.val) (hw : μ.2.1 = μ'.2.1) (hx : μ.2.2.1 = μ'.2.2.1)
    (hr : μ.2.2.2.1 = μ'.2.2.2.1)
    (hc : ∀ h : k₀ < s.T, μ.2.2.2.2 ⟨k₀, h⟩ = μ'.2.2.2.2 ⟨k₀, h⟩) : μ = μ' := by
  rw [s.mem_marks] at hμ hμ'
  have hσ : μ.1.2.1 = μ'.1.2.1 := by have := hμ.2.1; have := hμ'.2.1; omega
  have hch : μ.2.2.2.2 = μ'.2.2.2.2 := by
    funext k
    by_cases hk : k.val = k₀
    · have e : k = ⟨k₀, hk ▸ k.isLt⟩ := Fin.ext hk
      rw [e]
      exact hc _
    · have q1 := hμ.2.2.2.2.2 k
      have q2 := hμ'.2.2.2.2.2 k
      rw [hb _ hk] at q1 q2
      omega
  exact Prod.ext (Prod.ext h1 (Prod.ext hσ (Fin.ext hz))) (Prod.ext hw (Prod.ext hx
    (Prod.ext hr hch)))

/-- The digit of choice `x` of the line of direction `d_l` of `𝔽_P^2`. -/
def planeDigit (P : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ) (l x : ℕ) : ℕ :=
  ptPack P (smul2 (x : ZMod P) (dirZ P d l))

section Line

variable {P : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {p : ℕ}
  (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)

include hdet

/-- Two lines of different directions: the sum of the two digits determines both choices. -/
lemma planeDigit_add_decode {i j x y x' y' : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j)
    (hx : x < P) (hy : y < P) (hx' : x' < P) (hy' : y' < P)
    (h : planeDigit P d i x + planeDigit P d j y = planeDigit P d i x' + planeDigit P d j y') :
    x = x' ∧ y = y' := by
  have : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  have hd := hdet i hi j hj hij
  have hsum := ptPack_add_decode (p := P) (a := smul2 (x : ZMod P) (dirZ P d i))
    (b := smul2 (y : ZMod P) (dirZ P d j)) (a' := smul2 (x' : ZMod P) (dirZ P d i))
    (b' := smul2 (y' : ZMod P) (dirZ P d j)) h
  have e := congrArg (crd (dirZ P d i) (dirZ P d j)) hsum
  simp only [crd_add, crd_smul_left hd, crd_smul_right hd] at e
  have e1 := congrArg ZMod.val (congrArg Prod.fst e)
  have e2 := congrArg ZMod.val (congrArg Prod.snd e)
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add] at e1 e2
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hx'] at e1
  rw [ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt hy'] at e2
  exact ⟨e1, e2⟩

/-- A line digit determines its choice. -/
lemma planeDigit_inj {i j x x' : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) (hx : x < P)
    (hx' : x' < P) (h : planeDigit P d i x = planeDigit P d i x') : x = x' :=
  (planeDigit_add_decode hdet hi hj hij hx (Fact.out : P.Prime).pos hx'
    (Fact.out : P.Prime).pos (by rw [h])).1

end Line

/-- **Appending a line position of the plane `𝔽_{P'}^2`** (size `(2P')^2`, `P'` choices). -/
noncomputable def addPlaneLine (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS = 2) (p c P' : ℕ) [Fact P'.Prime] (d' : ℕ → ℤ × ℤ) (hcp : c + s.n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (4 * P' ^ 2) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * P' ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * P'))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * P' ≤ Cv * 2 ^ s.h) : Stage :=
  addPos s hT hL hA hS P' (Fact.out : P'.Prime).pos (fun i x => planeDigit P' d' (c + i) x)
    (fun i _ x _ => by
      have : NeZero P' := ⟨(Fact.out : P'.Prime).ne_zero⟩
      exact ptPack_double_lt _)
    (fun i hi x hx y hy h => by
      have hn := s.hn
      obtain ⟨j, hj, hij⟩ : ∃ j < s.n, i ≠ j := by
        by_cases h0 : i = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, h0⟩
      exact planeDigit_inj hdet (i := c + i) (j := c + j) (by omega) (by omega) (by omega) hx hy h)
    (fun i hi j hj hij x hx y hy x' hx' y' hy' h => by
      obtain ⟨e1, e2⟩ := planeDigit_add_decode hdet (i := c + i) (j := c + j) (by omega)
        (by omega) (by omega) hx hy hx' hy' h
      rw [e1, e2]
      exact ⟨rfl, rfl⟩)
    X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le

/-- **Exchanging the positions `1` and `3`** of a stage with four positions: the active plane moves
to position `3`. -/
def swapPlane (s : Stage) (hT : s.T = 4) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2) :
    Stage :=
  let σ : ℕ → ℕ := Equiv.swap 1 3
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : σ 1 = 3 := Equiv.swap_apply_left _ _
  have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : σ 3 = 1 := Equiv.swap_apply_right _ _
  have hprod : ∀ f : ℕ → ℝ, ∏ k ∈ range s.T, f (σ k) = ∏ k ∈ range s.T, f k := by
    intro f
    rw [hT]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, hσ2, hσ3]
    ring
  have hother : ∀ k < s.T, k ≠ s.jL → k ≠ 3 → k ≠ s.jS → k = 1 := by omega
  { s with
    jA := 3
    rad := fun k => s.rad (σ k)
    b := fun k => s.b (σ k)
    dg := fun k => s.dg (σ k)
    hjA := by omega
    hLA := by omega
    hAS := by omega
    hU := by
      rw [s.hU, hT]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, hσ0, hσ1, hσ2, hσ3]
      ring
    hlab := fun i hi => by
      show 2 * s.labDig i < s.rad (σ s.jL)
      rw [show σ s.jL = s.jL by rw [hL, hσ0]]
      exact s.hlab i hi
    hsec := fun i hi => by
      show 2 * s.secDig i < s.rad (σ s.jS)
      rw [show σ s.jS = s.jS by rw [hS, hσ2]]
      exact s.hsec i hi
    hradA := by
      show s.rad (σ 3) = 4 * s.P ^ 2
      have := s.hradA
      rw [hA] at this
      rwa [hσ3]
    hb := fun k => s.hb _
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · show s.b (σ s.jL) = 1
        rw [show σ s.jL = s.jL by rw [hL, hσ0]]
        exact s.hb_spec.1
      · show s.b (σ 3) = 1
        have := s.hb_spec.2.1
        rw [hA] at this
        rwa [hσ3]
      · show s.b (σ s.jS) = 1
        rw [show σ s.jS = s.jS by rw [hS, hσ2]]
        exact s.hb_spec.2.2
    hdg := fun k hk h1 h2 h3 i hi c hc => by
      obtain rfl := hother k hk h1 h2 h3
      simp only [hσ1] at hc ⊢
      exact s.hdg 3 (by omega) (by omega) (by omega) (by omega) i hi c hc
    hdg_inj := fun k hk h1 h2 h3 i hi c hc c' hc' h => by
      obtain rfl := hother k hk h1 h2 h3
      simp only [hσ1] at hc hc' h
      exact s.hdg_inj 3 (by omega) (by omega) (by omega) (by omega) i hi c hc c' hc' h
    hincompat := fun i hi => by
      refine le_trans (le_of_eq ?_) (s.hincompat i hi)
      refine congrArg (fun q : ℕ → Prop => (Nat.card {j : ℕ // j < s.n ∧ q j} : ℝ)) ?_
      funext j
      refine congrArg Not (propext ⟨fun h k hk h1 h2 h3 => ?_, fun h k hk h1 h2 h3 => ?_⟩)
      · obtain rfl : k = 3 := by omega
        have := h 1 (by omega) (by omega) (by omega) (by omega)
        simp only [hσ1] at this
        exact this
      · obtain rfl := hother k hk h1 h2 h3
        simp only [hσ1]
        exact h 3 (by omega) (by omega) (by omega) (by omega)
    hvol_ge := by
      rw [hprod fun k => (s.b k : ℝ)]
      exact s.hvol_ge
    hvol_le := by
      rw [hprod fun k => (s.b k : ℝ)]
      exact s.hvol_le }

end Stage

/-- **The older stage of a change of plane exists:** a stage of the layout of `exists_stage` with a
line of the new plane. -/
lemma SwitchOld.addPlaneLine {p c P' M : ℕ} [Fact P'.Prime] {d d' : ℕ → ℤ × ℤ} {s : Stage}
    (h : LayoutCore p s.P M d c s) (hcp : c + s.n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (4 * P' ^ 2) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * P' ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * P'))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * P' ≤ Cv * 2 ^ s.h) :
    let u := s.addPlaneLine h.hT h.hjL h.hjA h.hjS p c P' d' hcp hdet X0 step shift Cv hCv hX0
      hX0le hXstep hcop hU hup hvol_ge hvol_le
    ∃ sB : u.Mk → ℕ, SwitchOld p P' d d' c (switchRad p s.P P') u sB := by
  intro u
  have h3T : (3 : ℕ) < u.T := by show 3 < 4; omega
  refine ⟨fun μ => μ.2.2.2.2 ⟨3, h3T⟩, ?_⟩
  have hchoice : ∀ μ : u.Mk, u.Valid μ → μ.2.2.2.2 ⟨3, h3T⟩ < P' := by
    rintro μ ⟨a, -, hm⟩
    exact (u.mem_marks.1 hm).2.2.2.2.2 ⟨3, h3T⟩
  have hjL : u.jL = 0 := h.hjL
  have hjA : u.jA = 1 := h.hjA
  have hjS : u.jS = 2 := h.hjS
  refine
    { hS := h.hS
      hdir := h.hdir
      hρ := by
        show s.ρ = stageDelta / (2 * s.M * 2 ^ s.W)
        rw [h.hM]
        exact h.hρ
      hsB := hchoice
      hlower := fun μ _ => ?_
      hmk := fun a a' μ μ' _ _ hμ hμ' e1 e2 e3 e4 e5 e6 => ?_ }
  · have hrad : ∀ k < 4, switchRad p s.P P' k = u.rad k := by
      intro k hk
      show _ = if k = 3 then 4 * P' ^ 2 else s.rad k
      rw [h.hrad]
      interval_cases k <;> simp [switchRad, simpleRad]
    refine u.lower_eq_four rfl _ hrad p s.P _ _ _ μ fun k hk => ?_
    have h0 : u.digit μ 0 = ptPack p (labelPt (((c + μ.1.1 : ℕ)) : ZMod p)) := by
      have := u.digit_jL μ
      rw [hjL] at this
      rw [this]
      exact h.hlab _
    have h1 : u.digit μ 1 = ptPack s.P (u.pt μ) := by
      have := u.digit_jA μ
      rwa [hjA] at this
    have h2 : u.digit μ 2 = 0 := by
      have := u.digit_jS μ
      rw [hjS] at this
      rw [this]
      exact h.hsec _
    have h3 : u.digit μ 3 = Stage.planeDigit P' d' (c + μ.1.1) (μ.2.2.2.2 ⟨3, h3T⟩) :=
      u.digit_other μ h3T (by omega) (by omega) (by omega)
    interval_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · have hb : ∀ k, k ≠ 3 → u.b k = 1 := fun k hk => ite_eq_right hk
    exact Stage.mk_ext_at (s := u) h.hS 3 hb hμ hμ' e1 e2 e3 e4 e5 fun _ => e6

/-- **The younger stage of a change of plane exists:** a stage of the layout of `exists_stage` in the
new plane, with a line of the old plane appended and the positions `1` and `3` exchanged. -/
lemma SwitchNew.swapPlane {p c P M : ℕ} [Fact P.Prime] {d d' : ℕ → ℤ × ℤ} {t : Stage}
    (h : LayoutCore p t.P M d' c t) (hcp : c + t.n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ t.X0) (hXstep : ∀ i < t.n, X0 ≤ step i)
    (hcop : ∀ i < t.n, ∀ j < t.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : t.U₂ * (4 * P ^ 2) ≤ 4 ^ t.h)
    (hup : ∀ i < t.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ t.h / (t.U₂ * (4 * P ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ t.h ≤ Cv * ((t.n : ℝ) * t.S * X0 * t.P * P))
    (hvol_le : (t.n : ℝ) * t.S * X0 * t.P * P ≤ Cv * 2 ^ t.h) :
    let u := (t.addPlaneLine h.hT h.hjL h.hjA h.hjS p c P d hcp hdet X0 step shift Cv hCv hX0
      hX0le hXstep hcop hU hup hvol_ge hvol_le).swapPlane rfl h.hjL h.hjA h.hjS
    ∃ sA : u.Mk → ℕ, SwitchNew p P d d' c (switchRad p P t.P) u sA := by
  intro u
  have h1T : (1 : ℕ) < u.T := by show 1 < 4; omega
  have hσ0 : Equiv.swap (1 : ℕ) 3 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ1 : Equiv.swap (1 : ℕ) 3 1 = 3 := Equiv.swap_apply_left _ _
  have hσ2 : Equiv.swap (1 : ℕ) 3 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : Equiv.swap (1 : ℕ) 3 3 = 1 := Equiv.swap_apply_right _ _
  have hjL : u.jL = 0 := h.hjL
  have hjA : u.jA = 3 := rfl
  have hjS : u.jS = 2 := h.hjS
  have hb : ∀ k, k ≠ 1 → u.b k = 1 := by
    intro k hk
    refine ite_eq_right fun e => hk ?_
    have := congrArg (Equiv.swap (1 : ℕ) 3) e
    rwa [Equiv.swap_apply_self, hσ3] at this
  have hchoice : ∀ ν : u.Mk, u.Valid ν → ν.2.2.2.2 ⟨1, h1T⟩ < P := by
    rintro ν ⟨a, -, hm⟩
    have h1 : ν.2.2.2.2 ⟨1, h1T⟩ < if Equiv.swap (1 : ℕ) 3 1 = 3 then P else 1 :=
      (u.mem_marks.1 hm).2.2.2.2.2 ⟨1, h1T⟩
    rwa [ite_eq_left hσ1] at h1
  refine ⟨fun ν => ν.2.2.2.2 ⟨1, h1T⟩, ?_⟩
  refine
    { hS := h.hS
      hdir := h.hdir
      hρ := by
        show t.ρ = stageDelta / (2 * t.M * 2 ^ t.W)
        rw [h.hM]
        exact h.hρ
      hsA := hchoice
      hlower := fun ν _ => ?_
      hmk := fun a a' ν ν' _ _ hν hν' e1 e2 e3 e4 e5 e6 =>
        Stage.mk_ext_at (s := u) h.hS 1 hb hν hν' e1 e2 e3 e4 e5 fun _ => e6 }
  have hrad : ∀ k < 4, switchRad p P t.P k = u.rad k := by
    intro k hk
    show _ = if Equiv.swap (1 : ℕ) 3 k = 3 then 4 * P ^ 2 else t.rad (Equiv.swap (1 : ℕ) 3 k)
    rw [h.hrad]
    interval_cases k <;> simp [switchRad, simpleRad, hσ0, hσ1, hσ2, hσ3]
  refine u.lower_eq_four rfl _ hrad p P _ _ _ ν fun k hk => ?_
  have h0 : u.digit ν 0 = ptPack p (labelPt (((c + ν.1.1 : ℕ)) : ZMod p)) := by
    have := u.digit_jL ν
    rw [hjL] at this
    rw [this]
    exact h.hlab _
  have h1 : u.digit ν 1 = Stage.planeDigit P d (c + ν.1.1) (ν.2.2.2.2 ⟨1, h1T⟩) := by
    rw [u.digit_other ν h1T (by omega) (by omega) (by omega)]
    show (fun i x => Stage.planeDigit P d (c + i) x) ν.1.1 _ = _
    rfl
  have h2 : u.digit ν 2 = 0 := by
    have := u.digit_jS ν
    rw [hjS] at this
    rw [this]
    exact h.hsec _
  have h3 : u.digit ν 3 = ptPack t.P (u.pt ν) := by
    have := u.digit_jA ν
    rwa [hjA] at this
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end CillerueloQuasiSidon
