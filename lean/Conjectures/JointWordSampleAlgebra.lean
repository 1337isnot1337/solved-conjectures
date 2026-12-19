import Conjectures.JointWordSampleSeparation

/-! Products of sample observations are still finite observations.
The two probe blocks are disjoint as positions, while their sampled
slots may overlap. Both blocks see the original marks. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

def restrictReading (f : Fin k → Fin n) (w : Reading (Fin n) m) : Reading (Fin k) m :=
  (fun i j => w.1 (f i) (f j),w.2 ∘ f)

def pairReading (H : Reading (Fin k) m → ℝ) (G : Reading (Fin n) m → ℝ)
    (w : Reading (Fin (k+n)) m) :=
  H (restrictReading (Fin.castAdd n) w) * G (restrictReading (Fin.natAdd k) w)

variable {H : Reading (Fin k) m → ℝ} {G : Reading (Fin n) m → ℝ} {L : ℝ}

theorem pair_bound (hH : ∀ w, |H w| ≤ M) (hG : ∀ w, |G w| ≤ L) (w) :
    |pairReading H G w| ≤ M * L := by
  rw [pairReading,abs_mul]
  exact mul_le_mul (hH _) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hH (restrictReading (Fin.castAdd n) w)))

theorem draw_product (hH : ∀ w, |H w| ≤ M) (hG : ∀ w, |G w| ≤ L)
    {z : SlotState ℕ (ZMod m)} (hz : GoodMass z.1) :
    draw (pairReading H G) z = draw H z * draw G z := by
  let e := Fin.appendEquiv (α := ℕ) k n
  have hs := (draw_sum (pair_bound hH hG) z hz).summable
  rw [draw,← e.tsum_eq]
  refine (e.summable_iff.mpr hs).tsum_prod.trans ?_
  unfold draw
  rw [← tsum_mul_right]
  refine tsum_congr fun r => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun s => ?_
  change contribution (pairReading H G) z (Fin.append r s) = _
  simp only [contribution,pairReading,restrictReading,recordDraw,Function.comp_def,
    chance,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  ring

theorem Represented.mul {F G : SlotTest ℕ (ZMod m)}
    (h : Represented k M F) (g : Represented n L G) :
    Represented (k+n) (M*L) (fun z => F z * G z) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := g
  exact ⟨pairReading U V,pair_bound hU hV,fun z hz => by
    change F z * G z = _
    rw [hu z hz,hv z hz,draw_product hU hV hz]⟩

end
end FerayNonpower.Joint
