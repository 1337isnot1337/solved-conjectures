import Conjectures.PostageNormalize

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Row h E → ℤ} {d : ℕ} {Z : Row h E → ℤ}

def width (h : ℕ) (E : Type) [Fintype E] (D H : ℕ) :=
  charge h E D + Fintype.card (Row h E)*H

theorem Prepared.adjusted (hl : Prepared G o L D H) (he : Fits G a e)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hx : ∀ i, x i < q)
    (hz : Bounded M z) (hv : (M.volume:ℤ) ∣ (n:ℤ) - M.pack z)
    (hslot : ∀ j, net G o q e x (port a j) = if j = o then z (port a o) else 0)
    (hi : Inverts (stack L o a e) U d) :
    ∃ t : Col h E → ℤ,
      let y := start M U d (z - net G o q e x) + re t
      y none = 0 ∧ (∀ j, Margin p (charge h E D) (y j)) ∧
      (∑ j, y (first E j)) = (n:ℝ)/M.volume - h - ⌊remainder M z n a o⌋ -
        ∑ j, M.frac (net G o q e x) j := by
  obtain ⟨b,hb⟩ := hv
  let r := net G o q e x
  have h0 : (z-r) (port a o) = 0 := by simp [r,hslot]
  obtain ⟨t,ht,hu,hf,hw⟩ := shift hl.toLayout he hi h0 M (b-h-⌊remainder M z n a o⌋)
  rw [normalized (r:=r) hb] at hu
  refine ⟨t,ht,in_margin hz hm hs hx ht hu ?_ hw,hu⟩
  intro j hj
  rw [hf j hj]
  simp [Moduli.frac,r,hslot,hj]

omit [DecidableEq E] in
theorem span_drift (U : Col h E → Row h E → ℤ) (W : Row h E → Col h E → ℤ) :
    drift U W (span h E D) = Fintype.card (Row h E)*drift U W D := by
  unfold drift span
  ring

theorem Layout.pin (hl : Layout G o L) (he : Fits G a e)
    {X : Col h E → ℤ} {y : Col h E → ℝ} (hy : y none = 0)
    (hv : M.frac (act (stack L o a e) X) = ran (stack L o a e) y) :
    X none = 0 := by
  have ht := congrFun hv (port a o)
  simp only [hl.port_stack he,ite_true,hy] at ht
  have hh := M.cancel (act (stack L o a e) X) (port a o)
  rw [ht,mul_zero,← ran_int,hl.port_stack he] at hh
  simpa [re] using hh.symm

end
end Postage.Lift
