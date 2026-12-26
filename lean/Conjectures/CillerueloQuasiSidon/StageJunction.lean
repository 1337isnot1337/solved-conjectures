import Conjectures.CillerueloQuasiSidon.StageConsolidationInj
import Conjectures.CillerueloQuasiSidon.StageLeavePer
import Conjectures.CillerueloQuasiSidon.StageOlderOpt
import Conjectures.CillerueloQuasiSidon.StageSwap02Layout
import Conjectures.CillerueloQuasiSidon.StageBoundaryFuns
import Conjectures.CillerueloQuasiSidon.ConsolidationNumerics
import Conjectures.CillerueloQuasiSidon.PackedLayout
import Mathlib.Tactic

/-!
# The junction between two generations

`ReadyStageOpt.facts`: the layout of a ready options stage `w` of the next generation.
`junction_step0`: the boundary `Stage.Step0 e v.swap02 w.swap02` from the last stage `v`
(`LeaveLayoutPer`) of a generation, in the mirror layout, to the exchange `w.swap02` of the ready
stage of the next generation (the consolidated stage), via `Stage.consolidation_inj`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- A packed triple of an option digit, a plane digit and a line digit lies in `packTriple`. -/
theorem triple_mem_packTriple_opt (q p Q : ℕ) [NeZero p] [Fact Q.Prime] (lam : ZMod q)
    (a x R₁ : ℕ) (hx : x < R₁) (i c : ℕ) (hc : c < p) (v : ZMod Q × ZMod Q) (y : ℕ) (hy : y < Q)
    (m₁ m₂ : ℕ) :
    ((optDigit q lam a x + m₁ * ptPack Q (smul2 (y : ZMod Q) v) +
        m₁ * m₂ * Stage.lineDigit p i c : ℕ) : ℤ) ∈
      packTriple (m₁ : ℤ) (m₂ : ℤ) ((range R₁).image fun x => (optDigit q lam a x : ℤ))
        (planeSet Q v) (lineSet p (i : ZMod p)) := by
  unfold packTriple
  refine mem_image.2 ⟨⟨⟨(optDigit q lam a x : ℤ), (ptPack Q (smul2 (y : ZMod Q) v) : ℤ)⟩,
    (Stage.lineDigit p i c : ℤ)⟩, ?_, ?_⟩
  · simp only [mem_product]
    exact ⟨⟨mem_image.2 ⟨x, mem_range.2 hx, rfl⟩, mem_image.2 ⟨y, mem_range.2 hy, rfl⟩⟩,
      lineDigit_mem_lineSet hc⟩
  · push_cast
    ring

/-- The facts about a ready options stage used at a junction. -/
theorem ReadyStageOpt.facts {L a P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {m jj q Rd R k : ℕ} [Fact q.Prime] {lam : ZMod q} {A : ℕ → ℕ} {b w : Stage}
    (hw : ReadyStageOpt L a P M Z d W ε m jj q Rd R k lam A b w) :
    w.T = 4 ∧ w.jL = 0 ∧ w.jA = 1 ∧ w.jS = 3 ∧ w.rad 0 = 4 * L ^ 2 ∧ w.rad 1 = 4 * P ^ 2 ∧
      w.rad 2 = Rd ∧ w.rad 3 = 1 ∧ w.U₂ = 16 * L ^ 2 * P ^ 2 * Rd ∧ w.P = P ∧ w.M = M ∧
      w.n = m ∧ w.W = W ∧
      (∀ i, w.labDig i = ptPack L (labelPt (((cls m jj + i : ℕ)) : ZMod L))) ∧
      (∀ i, w.dir i = dirZ w.P d (cls m jj + i)) ∧
      (∀ i c, w.dg 2 i c = optDigit q lam (A (i % k)) c) ∧ w.b 2 = R ∧ (∀ k', k' ≠ 2 → w.b k' = 1) ∧
      w.ρ = stageDelta / (2 * M * 2 ^ W) ∧ w.S = 1 := by
  have hradw : w.rad = optRad L P Rd := hw.rad_opt
  obtain ⟨shift, ho⟩ := hw.opt
  have hl := hw.lay
  obtain ⟨hT, hjL, hjA, hjS, hh, hW, hn, hS, hP, hM, hZ, hε, hρ, hU, hX0, hstep, hsh, hCv, hfrac,
    hAq, hrad, hb, hdgo, hdg2, hlab, hsec, -, -, hdir, -⟩ := ho
  have hU2 : w.U₂ = 16 * L ^ 2 * P ^ 2 * Rd := by
    rw [hU, hl.hU]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hU2, ?_, ?_, hw.hn, hw.hW, ?_, ?_, hdg2, ?_, ?_, ?_, ?_⟩
  · rw [hT, hl.hT]
  · rw [hjL, hl.hjL]
  · rw [hjA, hl.hjA]
  · rw [hjS, hl.hT]
  · rw [hradw]; simp [optRad, simpleRad]
  · rw [hradw]; simp [optRad, simpleRad]
  · rw [hradw]; simp [optRad]
  · rw [hradw]; simp [optRad]
  · rw [hP, hl.hP]
  · rw [hM, hl.hM]
  · intro i; rw [hlab, hl.hlab]
  · intro i
    exact hdir d (fun i => cls m jj + i) i (hl.hdir i)
  · rw [hb 2]; simp
  · intro k' hk'
    rw [hb k']
    simp only [hk', ite_false]
    split_ifs <;> first | rfl | exact hl.hb k'
  · rw [hρ, hl.hρ, ← hW, hw.hW]
  · rw [hS, hl.hS]

set_option maxHeartbeats 8000000 in
/-- **The junction between two generations.** The last stage `v` of a generation, in the mirror
layout `v.swap02`, to the exchange `w.swap02` of a ready options stage of the next generation.
The next generation has the label prime `L` of the last stage of `v`, its labels are the class
`[2m, 3m)` and the labels of `v` are the block `[cs, cs + n) ⊆ [m, 2m)`. -/
theorem junction_step0 (e : ℕ) {p P M Q L m0 cs : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact p.Prime]
    [Fact P.Prime] [Fact Q.Prime] [Fact L.Prime] {q Rd R0 : ℕ} [Fact q.Prime] {lam : ZMod q}
    {Al F : ℕ → ℕ} {v : Stage} (hv : LeaveLayoutPer p P M d m0 cs Q L dQ q Rd lam R0 Al F v)
    {a Zw m jj q' Rd' R1 k W : ℕ} {ε : ℝ} [Fact q'.Prime] {lam' : ZMod q'} {A' : ℕ → ℕ}
    {bw w : Stage} (hw : ReadyStageOpt L a P M Zw d W ε m jj q' Rd' R1 k lam' A' bw w)
    (hWv : W = v.W) (hh : w.h = v.h + v.W) (hRd' : Rd' = Rd * (4 * Q ^ 2) * (4 * p ^ 2))
    (hjj : jj % 3 = 2) (hcs1 : m ≤ cs) (hcs2 : cs + v.n ≤ 2 * m) (hL3 : 3 ≤ L) (hk : 0 < k)
    (h3m : 3 * m ≤ L) (Nd : ℕ) (hNd : 3 * m ≤ Nd)
    (hdetN : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (f : ℕ → ℕ) (hF : ∀ i, F i = f (i % k)) (Bt : ℕ → Finset ℤ)
    (hBt : ∀ t, Bt t = packTriple (Rd : ℤ) ((4 * Q ^ 2 : ℕ) : ℤ)
      ((range R0).image fun x => (optDigit q lam (Al t) x : ℤ))
      (planeSet Q (dirZ Q dQ (cs + t))) (lineSet p ((m0 + t : ℕ) : ZMod p)))
    (hdec : ∀ i < k, ∀ j < k, ∀ x < R1, ∀ x' < R1, ∀ b ∈ Bt (f i), ∀ b' ∈ Bt (f i),
      (optDigit q' lam' (A' j) x : ℤ) + b = optDigit q' lam' (A' j) x' + b' → x = x' ∧ b = b')
    (hap : 46 * L ≤ a * m) (hRd512 : Rd' ≤ 512 * R1 ^ 2)
    (hvstep : v.step = stepFun v.n v.X0)
    (hcnv : v.n ≤ ((Ioc v.X0 (4 * v.X0)).filter Nat.Prime).card) (hgap0 : 4 * v.X0 < w.X0)
    (shiftD : ℕ → ℕ → ℕ) (mm : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (ordOf : ℕ → ℕ → ℕ)
    (hbd : BoundaryData v.W v.n m v.X0 v.X0 w.X0 v.Aq shiftD mm wordE idxE levE τ ordOf)
    (hvshift : ∀ i < v.n, v.shift i = shiftD i)
    (hOff : OffTo d cs (2 * m) m v.n 1 (fun g j k => τ (g - cs) (j - 2 * m) k) ordOf v) :
    Stage.Step0 e v.swap02 w.swap02 := by
  classical
  obtain ⟨wT, wjL, wjA, wjS, wr0, wr1, wr2, wr3, wU, wP, wM, wn, wW, wlab, wdir, wdg, wb2, wb,
    wρ, wS⟩ := hw.facts
  have hcn : cls m jj = 2 * m := by simp [cls, hjj]
  rw [hcn] at wlab wdir
  have hPv : v.P = P := hv.hP
  have hMv : v.M = M := hv.hM
  have hUv : v.U₂ = w.U₂ := by
    rw [hv.hU, wU, hRd']; ring
  have hWw : w.W = v.W := by rw [wW, hWv]
  refine Stage.step0_of_crs e (by show w.h = v.h + v.W; exact hh) ?_
  intro μ μ' ν ν' hc hc' hsum
  have hnp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpos : 0 < 16 * L ^ 2 * P ^ 2 * Rd' := by
    have h1 : 0 < L := (Fact.out : L.Prime).pos
    have h2 : 0 < P := (Fact.out : P.Prime).pos
    have h3 : 0 < Rd' := by
      have := hw.toCoreClassOpt.opt
      obtain ⟨sh, ho⟩ := this
      have := ho.hRd
      have hq := (Fact.out : q'.Prime).pos
      omega
    positivity
  refine Stage.consolidation_inj (s := v.swap02) (u := w.swap02) (L := L) (n := v.n) (m := m)
    (cs := cs) (cn := 2 * m) (Nd := Nd) (k := k) (q' := q') (R' := R1) (r₀ := Rd)
    (r₁ := 4 * Q ^ 2) (r₂ := 4 * p ^ 2) (d := d) (hL3 := hL3) (hk := hk) (hcs := hcs2)
    (hcn := by omega) (hNd := by omega) (lam' := lam') (o' := A') (Bs := fun i => Bt (f i))
    (hdec := hdec) (sn := rfl) (un := wn) (sS := hv.hS) (uS := wS) (hPeq := ?hPeq)
    (hMeq := ?hMeq) (hUeq := ?hUeq) (sT := hv.hT) (uT := wT) (sjL := ?sjL) (sjA := ?sjA)
    (sjS := ?sjS) (ujL := ?ujL) (ujA := ?ujA) (ujS := ?ujS) (slab := hv.hlab) (ulab := wlab)
    (srad0 := ?srad0) (srad1 := ?srad1) (srad2 := ?srad2) (srad3 := ?srad3) (srad4 := ?srad4)
    (srad5 := ?srad5) (urad0 := ?urad0) (urad1 := ?urad1) (urad2 := ?urad2) (urad3 := ?urad3)
    (sb := ?sb) (ub := ?ub) (ub0 := wb2) (hmem := ?hmem) (udg := ?udg) (sρ := ?sρ)
    (hρu := ?hρu) (sdir := hv.hdir) (udir := ?udir) (hdet := ?hdet) (D := 32 * a * m * P * R1)
    (X1 := w.X0) (hDD := ?hDD) (hBq := ?hBq) (hX1 := ?hX1) (hgap := ?hgap) (huX := le_rfl)
    (hstepa := ?hstepa) (hstepb := ?hstepb) (hsh := ?hsh) (hsh' := ?hsh') (mm := mm)
    (wordE := wordE) (idxE := idxE) (levE := levE) (τ := τ) (ordOf := ordOf) (hordk := hbd.hord)
    (hlev := hbd.hlev) (hidx := hbd.hidx) (hdist := hbd.hdist) (hcomp := hbd.hcomp)
    (hτr := fun i hi j hj k hk => hbd.hτr i hi j hj k hk) (hτsep := ?hτsep) (hoffs := ?hoffs)
    (hoffu := ?hoffu) hc hc' hsum
  case hPeq => show w.P = v.P; rw [wP, hPv]
  case hMeq => show w.M = v.M; rw [wM, hMv]
  case hUeq => exact hUv.symm
  case sjL => show Stage.sw v.jL = 4; rw [hv.hjL]; exact Stage.sw_ge (by norm_num)
  case sjA => show Stage.sw v.jA = 3; rw [hv.hjA]; exact Stage.sw_three
  case sjS => show Stage.sw v.jS = 5; rw [hv.hjS]; exact Stage.sw_ge (by norm_num)
  case ujL => show Stage.sw w.jL = 2; rw [wjL]; exact Stage.sw_zero
  case ujA => show Stage.sw w.jA = 1; rw [wjA]; exact Stage.sw_one
  case ujS => show Stage.sw w.jS = 3; rw [wjS]; exact Stage.sw_three
  case srad0 =>
    show v.rad (Stage.sw 0) = Rd
    rw [Stage.sw_zero, hv.hrad]; simp [optSwapRad]
  case srad1 =>
    show v.rad (Stage.sw 1) = 4 * Q ^ 2
    rw [Stage.sw_one, hv.hrad]; simp [optSwapRad, swapRad, twoLineRad]
  case srad2 =>
    show v.rad (Stage.sw 2) = 4 * p ^ 2
    rw [Stage.sw_two, hv.hrad]; simp [optSwapRad, swapRad, twoLineRad, simpleRad, Equiv.swap_apply_def]
  case srad3 =>
    show v.rad (Stage.sw 3) = 4 * v.P ^ 2
    rw [Stage.sw_three, hv.hrad, hPv]; simp [optSwapRad, swapRad, twoLineRad, simpleRad]
  case srad4 =>
    show v.rad (Stage.sw 4) = 4 * L ^ 2
    rw [Stage.sw_ge (by norm_num), hv.hrad]; simp [optSwapRad, swapRad, twoLineRad, Equiv.swap_apply_def]
  case srad5 =>
    show v.rad (Stage.sw 5) = 1
    rw [Stage.sw_ge (by norm_num), hv.hrad]; simp [optSwapRad, swapRad, twoLineRad, simpleRad, Equiv.swap_apply_def]
  case urad0 =>
    show w.rad (Stage.sw 0) = Rd * (4 * Q ^ 2) * (4 * p ^ 2)
    rw [Stage.sw_zero, wr2, hRd']
  case urad1 =>
    show w.rad (Stage.sw 1) = 4 * v.P ^ 2
    rw [Stage.sw_one, wr1, hPv]
  case urad2 =>
    show w.rad (Stage.sw 2) = 4 * L ^ 2
    rw [Stage.sw_two, wr0]
  case urad3 =>
    show w.rad (Stage.sw 3) = 1
    rw [Stage.sw_three, wr3]
  case sb =>
    intro k h0 h1 h2
    show v.b (Stage.sw k) = 1
    rw [Stage.sw_ge (by omega)]
    exact hv.hb k h0 h1 h2
  case ub =>
    intro k h0
    show w.b (Stage.sw k) = 1
    refine wb _ fun h => h0 ?_
    have := Stage.sw_eq_iff.1 h
    rw [this, Stage.sw_two]
  case udg =>
    intro i c
    show w.dg (Stage.sw 0) i c = _
    rw [Stage.sw_zero]; exact wdg i c
  case sρ =>
    show v.ρ = stageDelta / (2 * (v.M : ℝ) * 2 ^ v.W)
    rw [hv.hρ, hMv]
  case hρu =>
    show w.ρ = v.ρ
    rw [wρ, hv.hρ, hWv]
  case udir => intro j; exact wdir j
  case hdet =>
    intro i hi j hj hij
    have := hdetN i (by omega) j (by omega) hij
    show det2 (dirZ v.P d i) (dirZ v.P d j) ≠ 0
    subst hPv
    exact this
  case hmem =>
    intro i hi c₀ hc₀ c₁ hc₁ c₂ hc₂
    have hb0 : c₀ < R0 := by
      have : v.swap02.b 0 = R0 := by
        show v.b (Stage.sw 0) = R0
        rw [Stage.sw_zero]; exact hv.hbD
      omega
    have hb1 : c₁ < Q := by
      have : v.swap02.b 1 = Q := by
        show v.b (Stage.sw 1) = Q
        rw [Stage.sw_one]; exact hv.hb3
      omega
    have hb2 : c₂ < p := by
      have : v.swap02.b 2 = p := by
        show v.b (Stage.sw 2) = p
        rw [Stage.sw_two]; exact hv.hb0
      omega
    have e0 : v.swap02.dg 0 i c₀ = optDigit q lam (Al (F i)) c₀ := by
      show v.dg (Stage.sw 0) i c₀ = _
      rw [Stage.sw_zero]; exact hv.hdgD i c₀
    have e1 : v.swap02.dg 1 i c₁ = ptPack Q (smul2 (c₁ : ZMod Q) (dirZ Q dQ (cs + F i))) := by
      show v.dg (Stage.sw 1) i c₁ = _
      rw [Stage.sw_one]; exact hv.hdg3 i c₁
    have e2 : v.swap02.dg 2 i c₂ = Stage.lineDigit p (m0 + F i) c₂ := by
      show v.dg (Stage.sw 2) i c₂ = _
      rw [Stage.sw_two]; exact hv.hdg0 i c₂
    rw [e0, e1, e2]
    show _ ∈ Bt (f (i % k))
    rw [← hF i, hBt]
    exact triple_mem_packTriple_opt q p Q lam (Al (F i)) c₀ R0 hb0 (m0 + F i) c₂ hb2
      (dirZ Q dQ (cs + F i)) c₁ hb1 Rd (4 * Q ^ 2)
  case hDD =>
    have h1 : L ^ 2 * Rd' ≤ (a * m * R1) ^ 2 := by
      calc L ^ 2 * Rd' ≤ L ^ 2 * (512 * R1 ^ 2) := Nat.mul_le_mul_left _ hRd512
        _ ≤ (46 * L) ^ 2 * R1 ^ 2 := by nlinarith [Nat.zero_le (L ^ 2 * R1 ^ 2)]
        _ ≤ (a * m) ^ 2 * R1 ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hap 2)
        _ = (a * m * R1) ^ 2 := by ring
    show 64 * v.U₂ ≤ (32 * a * m * P * R1) * (32 * a * m * P * R1)
    rw [hUv, wU]
    calc 64 * (16 * L ^ 2 * P ^ 2 * Rd') = 1024 * P ^ 2 * (L ^ 2 * Rd') := by ring
      _ ≤ 1024 * P ^ 2 * (a * m * R1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  case hBq =>
    show 4 ^ (v.h + v.W) ≤ v.U₂ * w.Aq
    rw [← hh, hUv, wU, hw.hAq]
    exact (Nat.lt_mul_div_succ _ hpos).le
  case hX1 =>
    show w.X0 * (32 * a * m * P * R1) ≤ 2 ^ (v.h + v.W)
    rw [← hh, hw.hX]
    exact Nat.div_mul_le_self _ _
  case hgap => exact hgap0
  case hstepa =>
    intro i hi
    have := (stepFun_spec hcnv).1 i hi
    show (v.step i).Prime ∧ v.step i ≤ 4 * v.X0
    rw [hvstep]
    exact ⟨this.1, this.2.2⟩
  case hstepb =>
    intro j hj
    exact hw.hstepP j hj
  case hsh =>
    intro i hi w'
    show v.shift i w' ≤ v.X0 ^ 2
    rw [hvshift i hi]
    exact hbd.hsh i hi w'
  case hsh' =>
    intro j hj w'
    exact hw.hshift j hj w'
  case hτsep =>
    intro i hi j hj k₁ hk₁ k₂ hk₂ hne hobs
    refine hbd.hτsep i hi j hj k₁ hk₁ k₂ hk₂ hne ?_
    have e1 : w.step = stepFun m w.X0 := hw.hstep
    have e2 := hvshift i hi
    have e3 : v.swap02.step = stepFun v.n v.X0 := hvstep
    have e4 : w.swap02.step = stepFun m w.X0 := e1
    have e5 : v.swap02.shift i = shiftD i := e2
    have e6 : v.swap02.Aq = v.Aq := rfl
    rw [e4, e3, e5, e6] at hobs
    exact hobs
  case hoffs =>
    intro i hi j hj k₁ hk₁ z
    have := hOff i hi 0 one_pos (2 * m + j) (by omega) (by omega) (wordE k₁) (idxE k₁) z
    rw [hbd.hord k₁ hk₁] at this
    simp only [Nat.add_sub_cancel_left] at this
    exact this
  case hoffu =>
    intro j hj i hi w' x z
    have hc2 : cls m (jj + 2) = m := by
      have : (jj + 2) % 3 = 1 := by omega
      simp [cls, this]
    have := hw.younger j hj (cs + i) (by rw [hc2]; omega) (by rw [hc2]; omega) w' x z
    exact this

end CillerueloQuasiSidon
