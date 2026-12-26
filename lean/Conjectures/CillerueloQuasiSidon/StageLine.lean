import Conjectures.CillerueloQuasiSidon.StageInj
import Conjectures.CillerueloQuasiSidon.Options
import Mathlib.Tactic

/-!
# Insertion of a line position (positions.md, step 1 of a change of generation)

`Stage.addLine s L …` appends to a stage `s` of the layout of `exists_stage` a fourth lower position
of size `(2L)^2`, `L` a prime at least `n`, which is an inactive line position: a mark of label `i`
carries a point `(c, i c)`, `c < L`, of the line of slope `i` of `𝔽_L^2`. The new stage has lower
modulus `U₂ · 4 L²`, new word scale, its own number of indices, steps, shifts and volume constant;
the offsets, directions and codes are those of `s`. Two labels have different slopes, so the only
incompatible label of `i` is `i` itself (`η = 1 / n`).

`YoungerStage.addLine`: the new stage is the younger stage of a change of stage with factor
`F₂ = 4 L²`, the inserted digit being the line point; `addLine_digit_mem` places it in
`lineSet L i`. So `Stage.crs_inj_of` applies to the insertion boundary, once the steps, shifts and
`τ` of `exists_shifts_tau` with `S i = lineSet L i` are supplied.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The point `(c, i c)` of the line of slope `i`, packed. -/
def lineDigit (L i c : ℕ) : ℕ := ptPack L ((c : ZMod L), (i : ZMod L) * (c : ZMod L))

lemma lineDigit_inj {L : ℕ} [NeZero L] {i c c' : ℕ} (hc : c < L) (hc' : c' < L)
    (h : lineDigit L i c = lineDigit L i c') : c = c' := by
  have h2 := ptPack_add_decode (p := L) (a := ((c : ZMod L), (i : ZMod L) * (c : ZMod L)))
    (b := 0) (a' := ((c' : ZMod L), (i : ZMod L) * (c' : ZMod L))) (b' := 0)
    (by unfold lineDigit at h; rw [h])
  have h3 := congrArg ZMod.val (congrArg Prod.fst h2)
  simp only [add_zero] at h3
  rwa [ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt hc'] at h3

/-- Two lines of different slopes: the sum of the packed points determines both. -/
lemma lineDigit_add_decode {L : ℕ} [Fact L.Prime] {i j c₁ c₂ c₁' c₂' : ℕ} (hi : i < L)
    (hj : j < L) (hij : i ≠ j) (h1 : c₁ < L) (h2 : c₂ < L) (h1' : c₁' < L) (h2' : c₂' < L)
    (h : lineDigit L i c₁ + lineDigit L j c₂ = lineDigit L i c₁' + lineDigit L j c₂') :
    c₁ = c₁' ∧ c₂ = c₂' := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  have hd := ptPack_add_decode h
  have e1 := congrArg Prod.fst hd
  have e2 := congrArg Prod.snd hd
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  have hm : (i : ZMod L) ≠ (j : ZMod L) := by
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
    exact hij this
  obtain ⟨u1, u2⟩ := two_lines_decode hm e1 e2
  have v1 := congrArg ZMod.val u1
  have v2 := congrArg ZMod.val u2
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h1'] at v1
  rw [ZMod.val_natCast_of_lt h2, ZMod.val_natCast_of_lt h2'] at v2
  exact ⟨v1, v2⟩

/-- **Appending a position with `L` choices** of size `(2L)^2`: `dg i c'` is the digit of choice
`c'` for label `i`, small (`hdg`), determining the choice (`hinj`), and determined by the sum of the
digits of two different labels (`hdec`). -/
noncomputable def addPos (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)
    (L : ℕ) (hLpos : 0 < L)
    (dg : ℕ → ℕ → ℕ) (hdg : ∀ i < s.n, ∀ c' < L, 2 * dg i c' < 4 * L ^ 2)
    (hinj : ∀ i < s.n, ∀ c₁ < L, ∀ c₂ < L, dg i c₁ = dg i c₂ → c₁ = c₂)
    (hdec : ∀ i < s.n, ∀ j < s.n, i ≠ j → ∀ c₁ < L, ∀ c₂ < L, ∀ c₁' < L, ∀ c₂' < L,
      dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' → dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂')
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (4 * L ^ 2) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * L ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * L))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * L ≤ Cv * 2 ^ s.h) : Stage :=
  have hUpos : 0 < s.U₂ * (4 * L ^ 2) := by
    have h0 : 0 < s.U₂ := by
      rcases Nat.eq_zero_or_pos s.U₂ with h | h
      · have := s.hAq_ge
        rw [h, zero_mul] at this
        exact absurd this (not_le.2 (by positivity))
      · exact h
    positivity
  have hrad : ∀ k < 3, (if k = 3 then 4 * L ^ 2 else s.rad k) = s.rad k := by
    intro k hk
    rw [ite_eq_right (by omega)]
  have hprod : (∏ k ∈ range 4, (if k = 3 then 4 * L ^ 2 else s.rad k)) =
      s.U₂ * (4 * L ^ 2) := by
    rw [Finset.prod_range_succ, s.hU, hT]
    congr 1
  have hb4 : (∏ k ∈ range 4, ((if k = 3 then L else 1 : ℕ) : ℝ)) = L := by
    simp
  { s with
    T := 4
    U₂ := s.U₂ * (4 * L ^ 2)
    Aq := 4 ^ s.h / (s.U₂ * (4 * L ^ 2)) + 1
    X0 := X0
    rad := fun k => if k = 3 then 4 * L ^ 2 else s.rad k
    step := step
    shift := shift
    b := fun k => if k = 3 then L else 1
    dg := fun _ => dg
    η := 1 / s.n
    Cv := Cv
    hη := by positivity
    hCv := hCv
    hjL := by omega
    hjA := by omega
    hjS := by omega
    hU := hprod.symm
    hAq_ge := by
      have h1 := Nat.div_add_mod (4 ^ s.h) (s.U₂ * (4 * L ^ 2))
      have h2 := Nat.mod_lt (4 ^ s.h) hUpos
      rw [Nat.mul_add, mul_one]
      omega
    hAq_le := by
      have h1 := Nat.mul_div_le (4 ^ s.h) (s.U₂ * (4 * L ^ 2))
      rw [Nat.mul_add, mul_one]
      omega
    hX0 := hX0
    hXstep := hXstep
    hcop := hcop
    hup := hup
    hlab := fun i hi => by
      simp only [ite_eq_right (show s.jL ≠ 3 by omega)]
      exact s.hlab i hi
    hsec := fun i hi => by
      simp only [ite_eq_right (show s.jS ≠ 3 by omega)]
      exact s.hsec i hi
    hradA := by
      simp only [ite_eq_right (show s.jA ≠ 3 by omega)]
      exact s.hradA
    hb := fun k => by
      split_ifs
      · exact hLpos
      · exact one_pos
    hb_spec := by
      refine ⟨?_, ?_, ?_⟩
      · exact ite_eq_right (by omega)
      · exact ite_eq_right (by omega)
      · exact ite_eq_right (by omega)
    hdg := fun k hk h1 h2 h3 i hi c' hc => by
      have hk3 : k = 3 := by omega
      simp only [ite_eq_left hk3] at hc ⊢
      exact hdg i hi c' hc
    hdg_inj := fun k hk h1 h2 h3 i hi c₁ hc₁ c₂ hc₂ h => by
      have hk3 : k = 3 := by omega
      simp only [ite_eq_left hk3] at hc₁ hc₂
      exact hinj i hi c₁ hc₁ c₂ hc₂ h
    hincompat := fun i hi => by
      have hsub : Nat.card {j : ℕ // j < s.n ∧ ¬ ∀ k < 4, k ≠ s.jL → k ≠ s.jA → k ≠ s.jS →
          ∀ c₁ < (if k = 3 then L else 1), ∀ c₂ < (if k = 3 then L else 1),
          ∀ c₁' < (if k = 3 then L else 1), ∀ c₂' < (if k = 3 then L else 1),
          dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' →
            dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂'} ≤ 1 := by
        have : ∀ Q : ℕ → Prop, Finite {j : ℕ // j < s.n ∧ Q j} := fun Q =>
          Finite.of_injective (fun a => (⟨a.1, a.2.1⟩ : Fin s.n)) fun a b h =>
            Subtype.ext (by simpa using congrArg Fin.val h)
        refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => ?_⟩
        have key : ∀ j, (j < s.n ∧ ¬ ∀ k < 4, k ≠ s.jL → k ≠ s.jA → k ≠ s.jS →
            ∀ c₁ < (if k = 3 then L else 1), ∀ c₂ < (if k = 3 then L else 1),
            ∀ c₁' < (if k = 3 then L else 1), ∀ c₂' < (if k = 3 then L else 1),
            dg i c₁ + dg j c₂ = dg i c₁' + dg j c₂' →
              dg i c₁ = dg i c₁' ∧ dg j c₂ = dg j c₂') →
            j = i := by
          rintro j ⟨hj, hbad⟩
          by_contra hne
          refine hbad fun k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h => ?_
          have hk3 : k = 3 := by omega
          rw [ite_eq_left hk3] at hc₁ hc₂ hc₁' hc₂'
          exact hdec i hi j hj (Ne.symm hne) c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
        exact Subtype.ext ((key a.1 a.2).trans (key b.1 b.2).symm)
      have hn0 : (s.n : ℝ) ≠ 0 := by
        have := s.hn
        positivity
      rw [one_div, inv_mul_cancel₀ hn0]
      exact_mod_cast hsub
    hoffX := fun i hi j hj hij σ hσ a w hw x hx z =>
      s.hoffX i hi j hj hij σ hσ a w hw x (lt_of_lt_of_le hx hX0le) z
    hoffY := fun i hi j hj hij σ τ hσ hτ a w hw x hx z =>
      s.hoffY i hi j hj hij σ τ hσ hτ a w hw x (lt_of_lt_of_le hx hX0le) z
    hvol_ge := by rw [hb4]; exact hvol_ge
    hvol_le := by rw [hb4]; exact hvol_le }

/-- **Appending a line position.** See the module docstring. -/
noncomputable def addLine (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)
    (c : ℕ) (L : ℕ) [Fact L.Prime] (hnL : c + s.n ≤ L) (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (4 * L ^ 2) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * L ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * L))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * L ≤ Cv * 2 ^ s.h) : Stage :=
  addPos s hT hL hA hS L (Fact.out : L.Prime).pos (fun i c' => lineDigit L (c + i) c')
    (fun i _ c' _ => by
      have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
      exact ptPack_double_lt _)
    (fun i _ c₁ h₁ c₂ h₂ h => by
      have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
      exact lineDigit_inj h₁ h₂ h)
    (fun i hi j hj hij c₁ h₁ c₂ h₂ c₁' h₁' c₂' h₂' h => by
      obtain ⟨e1, e2⟩ := lineDigit_add_decode (L := L) (i := c + i) (j := c + j) (by omega)
        (by omega) (by omega) h₁ h₂ h₁' h₂' h
      rw [e1, e2]
      exact ⟨rfl, rfl⟩)
    X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup hvol_ge hvol_le

section addLine

variable (s : Stage) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS : s.jS = 2)
  (c : ℕ) (L : ℕ) [Fact L.Prime] (hnL : c + s.n ≤ L) (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
  (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
  (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
  (hU : s.U₂ * (4 * L ^ 2) ≤ 4 ^ s.h)
  (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
    2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * L ^ 2)) + 1)
  (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * L))
  (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * L ≤ Cv * 2 ^ s.h)

local notation "t" => addLine s hT hL hA hS c L hnL X0 step shift Cv hCv hX0 hX0le hXstep hcop hU hup
  hvol_ge hvol_le

/-- The inserted digit of a mark is the line point of its label, in `lineSet L i`. -/
lemma addLine_digit_mem {ν : (t).Mk} (hν : (t).Valid ν) :
    (((t).digit ν 3 : ℕ) : ℤ) ∈ lineSet L ((c + ν.1.1 : ℕ) : ZMod L) ∧ (t).digit ν 3 < 4 * L ^ 2 := by
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  obtain ⟨a, -, hm⟩ := hν
  rw [(t).mem_marks] at hm
  have h3 : (3 : ℕ) < (t).T := by show 3 < 4; omega
  have hc : ν.2.2.2.2 ⟨3, h3⟩ < L := by
    have := hm.2.2.2.2.2 ⟨3, h3⟩
    exact this
  have hd : (t).digit ν 3 = lineDigit L (c + ν.1.1) (ν.2.2.2.2 ⟨3, h3⟩) :=
    (t).digit_other ν h3 (show 3 ≠ s.jL by omega) (show 3 ≠ s.jA by omega)
      (show 3 ≠ s.jS by omega)
  rw [hd]
  refine ⟨?_, ?_⟩
  · refine Finset.mem_image.2 ⟨ν.2.2.2.2 ⟨3, h3⟩, Finset.mem_range.2 hc, ?_⟩
    simp only [lineDigit, ptPack, ZMod.val_natCast_of_lt hc]
    push_cast
    ring
  · have := ptPack_double_lt (p := L) (((ν.2.2.2.2 ⟨3, h3⟩ : ℕ) : ZMod L),
      ((c + ν.1.1 : ℕ) : ZMod L) * ((ν.2.2.2.2 ⟨3, h3⟩ : ℕ) : ZMod L))
    unfold lineDigit
    omega

/-- **The stage with the appended line is a younger stage with factor `F₂ = 4 L²`.** -/
lemma _root_.CillerueloQuasiSidon.YoungerStage.addLine {p P M : ℕ} {d : ℕ → ℤ × ℤ}
    (h : LayoutCore p P M d c s) :
    YoungerStage p P M d c (4 * L ^ 2) s.U₂ (simpleRad p P) 2 (t) (fun ν => (t).digit ν 3)
      (fun _ _ => 0) where
  hP := h.hP
  hM := h.hM
  hsec _ _ hν hν' _ _ := by
    have h1 : s.S = 1 := h.hS
    exact Stage.sec_eq_of_one (show (t).S = 1 from h1) hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := by
    rw [h.hU]
    simp [simpleRad, Finset.prod_range_succ]; ring
  hoth _ k h1 h2 := by omega
  hval ν _ := by
    have h0 : (t).digit ν 0 = ptPack p (labelPt (((c + ν.1.1 : ℕ)) : ZMod p)) := by
      have := (t).digit_jL ν
      rw [show (t).jL = 0 from hL] at this
      rw [this]
      exact h.hlab _
    have h1 : (t).digit ν 1 = ptPack (t).P ((t).pt ν) := by
      have := (t).digit_jA ν
      rwa [show (t).jA = 1 from hA] at this
    have h2 : (t).digit ν 2 = 0 := by
      have := (t).digit_jS ν
      rw [show (t).jS = 2 from hS] at this
      rw [this]
      exact h.hsec _
    have hP : (t).P = P := h.hP
    have hr : ∀ k < 3, (t).rad k = simpleRad p P k := by
      intro k hk
      show (if k = 3 then 4 * L ^ 2 else s.rad k) = _
      rw [ite_eq_right (by omega), h.hrad]
    have h3 : (t).lower ν = lowerOf (simpleRad p P) 2 p (t).P
        (((c + ν.1.1 : ℕ)) : ZMod p) ((t).pt ν) (fun _ => 0) + s.U₂ * (t).digit ν 3 := by
      have e : (t).lower ν = pack (t).rad ((t).digit ν) 3 +
          (∏ j ∈ range 3, (t).rad j) * (t).digit ν 3 := rfl
      have e3 : (∏ j ∈ range 3, (t).rad j) = s.U₂ := by
        rw [s.hU, hT]
        exact Finset.prod_congr rfl fun k hk => by
          rw [hr k (Finset.mem_range.1 hk), h.hrad]
      rw [e, e3]
      congr 1
      unfold lowerOf
      simp [pack, h0, h1, h2, lowerDigits, Finset.prod_range_succ, hr]
    show (t).U₂ * ((t).Aq * ν.2.1 + step ν.1.1 * ν.2.2.1 + shift ν.1.1 ν.2.1) + (t).lower ν =
      newVal s.U₂ (4 * L ^ 2) (t).Aq (fun g => step (g - c)) (fun g w => shift (g - c) w)
        (c + ν.1.1) ν.2.1 ν.2.2.1 ((t).digit ν 3)
        (lowerOf (simpleRad p P) 2 p (t).P (((c + ν.1.1 : ℕ)) : ZMod p) ((t).pt ν) (fun _ => 0))
    rw [h3, show (t).U₂ = s.U₂ * (4 * L ^ 2) from rfl]
    simp only [newVal, Nat.add_sub_cancel_left]
    ring
  hmk a a' ν ν' _ _ hν hν' e1 e2 e3 e4 e5 e6 _ := by
    have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
    rw [(t).mem_marks] at hν hν'
    have h3 : (3 : ℕ) < (t).T := by show 3 < 4; omega
    have hdig : ∀ μ : (t).Mk, (t).digit μ 3 = lineDigit L (c + μ.1.1) (μ.2.2.2.2 ⟨3, h3⟩) := fun μ =>
      (t).digit_other μ h3 (show 3 ≠ s.jL by omega) (show 3 ≠ s.jA by omega)
        (show 3 ≠ s.jS by omega)
    have hch : ν.2.2.2.2 = ν'.2.2.2.2 := by
      funext k
      have q1 : ν.2.2.2.2 k < (if k.val = 3 then L else 1) := hν.2.2.2.2.2 k
      have q2 : ν'.2.2.2.2 k < (if k.val = 3 then L else 1) := hν'.2.2.2.2.2 k
      by_cases hk : k.val = 3
      · have ek : k = ⟨3, h3⟩ := Fin.ext hk
        rw [ite_eq_left hk] at q1 q2
        rw [ek] at q1 q2 ⊢
        refine lineDigit_inj q1 q2 (i := c + ν.1.1) ?_
        calc lineDigit L (c + ν.1.1) (ν.2.2.2.2 ⟨3, h3⟩) = (t).digit ν 3 := (hdig ν).symm
          _ = (t).digit ν' 3 := e6
          _ = lineDigit L (c + ν.1.1) (ν'.2.2.2.2 ⟨3, h3⟩) := by rw [hdig ν', e1]
      · rw [ite_eq_right hk] at q1 q2
        omega
    have hσ : ν.1.2.1 = ν'.1.2.1 := by
      have q1 : ν.1.2.1 < s.S := hν.2.1
      have q2 : ν'.1.2.1 < s.S := hν'.2.1
      rw [h.hS] at q1 q2
      omega
    exact Prod.ext (Prod.ext e1 (Prod.ext hσ (Fin.ext e2))) (Prod.ext e3 (Prod.ext e4
      (Prod.ext e5 hch)))

end addLine

end Stage

end CillerueloQuasiSidon
