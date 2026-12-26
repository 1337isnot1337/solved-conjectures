import Conjectures.CillerueloQuasiSidon.StageSwapFive
import Conjectures.CillerueloQuasiSidon.StagePlaneLineOpt
import Mathlib.Tactic

/-!
# The younger stage of a change of plane with an options position `2`, after the exchange

`SwitchNewOpt.of_swapPlane5`: the exchange (`Stage.swapPlane5`) of a stage `u` with an
`OptLineLayout` in the new plane `𝔽_{P'}^2` (the line is a line of the old plane `𝔽_P^2`) satisfies
`SwitchNewOpt` for the radices `switchRadOpt`: the choice at position `1` is the point on the line
of the old plane and the option digit is that at position `2`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **The younger stage of a change of plane with an options position `2`.** -/
lemma SwitchNewOpt.of_swapPlane5 {p P c k R q Rd : ℕ} [Fact p.Prime] [Fact P.Prime] [Fact q.Prime]
    {d d' : ℕ → ℤ × ℤ} {lam : ZMod q} {A : ℕ → ℕ} {u : Stage}
    (hu : OptLineLayout p u.P u.M d' c P (Stage.planeDigit P d) q Rd lam k R A u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) :
    SwitchNewOpt p P d d' c (switchRadOpt p P u.P Rd)
      (u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS)
      (fun ν => ν.2.2.2.2 ⟨1, by have := hu.hT; show _ < u.T; omega⟩)
      (fun ν => optDigit q lam (A (ν.1.1 % k)) (ν.2.2.2.2 ⟨2, by have := hu.hT; show _ < u.T; omega⟩)) := by
  set t := u.swapPlane5 hu.hT hu.hjL hu.hjA hu.hjS with ht
  have hσ1 : Equiv.swap (1 : ℕ) 3 1 = 3 := Equiv.swap_apply_left _ _
  have hσ2 : Equiv.swap (1 : ℕ) 3 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ3 : Equiv.swap (1 : ℕ) 3 3 = 1 := Equiv.swap_apply_right _ _
  have hσ0 : Equiv.swap (1 : ℕ) 3 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hσ4 : Equiv.swap (1 : ℕ) 3 4 = 4 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have hTt : t.T = 5 := hu.hT
  have h1T : (1 : ℕ) < t.T := by omega
  have h2T : (2 : ℕ) < t.T := by omega
  have hjLt : t.jL = 0 := hu.hjL
  have hjAt : t.jA = 3 := rfl
  have hjSt : t.jS = 4 := hu.hjS
  have hq0 : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hbt : ∀ kk, t.b kk = u.b (Equiv.swap 1 3 kk) := fun _ => rfl
  have hradt : ∀ kk, t.rad kk = u.rad (Equiv.swap 1 3 kk) := fun _ => rfl
  have hbt1 : t.b 1 = P := by rw [hbt, hσ1, hu.hb3]
  have hbt2 : t.b 2 = R := by rw [hbt, hσ2, hu.hb2]
  have hbtk : ∀ kk, kk ≠ 1 → kk ≠ 2 → t.b kk = 1 := by
    intro kk h1 h2
    rw [hbt]
    refine hu.hb _ ?_ ?_
    · intro e
      have : kk = 2 := by
        have := congrArg (Equiv.swap (1 : ℕ) 3) e
        simpa [hσ2] using this
      exact h2 this
    · intro e
      have : kk = 1 := by
        have := congrArg (Equiv.swap (1 : ℕ) 3) e
        simpa [hσ3] using this
      exact h1 this
  have hchoice : ∀ ν : t.Mk, t.Valid ν → ν.2.2.2.2 ⟨1, h1T⟩ < P := by
    rintro ν ⟨a, -, hm⟩
    have := (t.mem_marks.1 hm).2.2.2.2.2 ⟨1, h1T⟩
    rwa [show t.b 1 = P from hbt1] at this
  have hradu : ∀ kk < 5, switchRadOpt p P u.P Rd kk = t.rad kk := by
    intro kk hkk
    rw [hradt, hu.hrad]
    interval_cases kk <;> simp [switchRadOpt, switchRad, lineOptRad, simpleRad, hσ0, hσ1, hσ2, hσ3, hσ4]
  have hdg1 : ∀ ν : t.Mk, t.digit ν 1 =
      Stage.planeDigit P d (c + ν.1.1) (ν.2.2.2.2 ⟨1, h1T⟩) := by
    intro ν
    rw [t.digit_other ν h1T (by omega) (by omega) (by omega)]
    show u.dg (Equiv.swap 1 3 1) ν.1.1 (ν.2.2.2.2 ⟨1, h1T⟩) = _
    rw [hσ1, hu.hdg3]
  have hdg2 : ∀ ν : t.Mk, t.digit ν 2 =
      optDigit q lam (A (ν.1.1 % k)) (ν.2.2.2.2 ⟨2, h2T⟩) := by
    intro ν
    rw [t.digit_other ν h2T (by omega) (by omega) (by omega)]
    show u.dg (Equiv.swap 1 3 2) ν.1.1 (ν.2.2.2.2 ⟨2, h2T⟩) = _
    rw [hσ2, hu.hdg2]
  refine
    { hS := hu.hS
      hdir := hu.hdir
      hρ := hu.hρ
      hsA := hchoice
      hdN := fun ν => by
        have : optDigit q lam (A (ν.1.1 % k)) (ν.2.2.2.2 ⟨2, h2T⟩) < q := ZMod.val_lt _
        have h2 : switchRadOpt p P u.P Rd 2 = Rd := by simp [switchRadOpt]
        have := hu.hRd
        rw [h2]
        omega
      hlower := fun ν _ => ?_
      hmk := fun a a' ν ν' _ _ hν hν' e1 e2 e3 e4 e5 e6 e7 => ?_ }
  · have h0 : t.digit ν 0 = ptPack p (labelPt (((c + ν.1.1 : ℕ)) : ZMod p)) := by
      have := t.digit_jL ν
      rw [hjLt] at this
      rw [this]
      exact hu.hlab _
    have h3 : t.digit ν 3 = ptPack t.P (t.pt ν) := by
      have := t.digit_jA ν
      rwa [hjAt] at this
    have h4 : t.digit ν 4 = 0 := by
      have := t.digit_jS ν
      rw [hjSt] at this
      rw [this]
      exact hu.hsec _
    refine t.lower_eq_five' hTt _ hradu p P _ _ _ ν fun kk hkk => ?_
    interval_cases kk
    · simpa [lowerDigits] using h0
    · simpa [lowerDigits, Stage.planeDigit] using hdg1 ν
    · simpa [lowerDigits] using hdg2 ν
    · simpa [lowerDigits] using h3
    · simpa [lowerDigits] using h4
  · have hc2 : ν.2.2.2.2 ⟨2, h2T⟩ = ν'.2.2.2.2 ⟨2, h2T⟩ := by
      have hi : ν.1.1 < u.n := (t.mem_marks.1 hν).1
      have hx : ν.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (t.mem_marks.1 hν).2.2.2.2.2 ⟨2, h2T⟩
        rwa [show t.b 2 = R from hbt2] at this
      have hx' : ν'.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (t.mem_marks.1 hν').2.2.2.2.2 ⟨2, h2T⟩
        rwa [show t.b 2 = R from hbt2] at this
      have hA := hAc _ (Nat.mod_lt ν.1.1 hk)
      refine Stage.optDigit_inj hlam hA.1 hA.2 (by omega) (by omega) ?_
      have e1' : ν.1.1 = ν'.1.1 := e1
      rw [← e1'] at e7
      exact e7
    exact Stage.mk_ext_triple 2 1 1 (fun kk h1 h2 h3 => hbtk kk h3 h1) hν hν'
      e1 (by have := (t.mem_marks.1 hν).2.1; have := (t.mem_marks.1 hν').2.1;
             rw [show t.S = 1 from hu.hS] at *; omega)
      e2 e3 e4 e5 (fun _ => hc2) (fun _ => e6) (fun _ => e6)

end CillerueloQuasiSidon
