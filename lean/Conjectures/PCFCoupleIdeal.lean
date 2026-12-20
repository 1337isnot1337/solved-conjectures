import Conjectures.PCFCoupleBefore
import Conjectures.PCFCoupleEvents
import Conjectures.PCFRoundValid

/-! Actual and ideal proposals read the same permutation. The
two lists compared at a vertex are fixed by earlier coordinates. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

def Chronology.actual (_L : Chronology σ) (N : V → Finset V) (A : V → Finset C)
    (f : V → Option C) (x : V) (ω : Tape V C) :=
  liftSet V (spare N A (stage N A f σ ω (σ x).val) x)

def Chronology.pool (L : Chronology σ) (M : System V (C ⊕ V)) (x : V) (ω : Tape V C) :=
  M.remaining (M.ideal (L.prior x) ω) x

def Chronology.conflict (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) : Forecast L.rank (Equiv.Perm (C ⊕ V)) where
  event x u w := pick (L.actual N A f x u) w ≠ pick (L.pool M x u) w
  earlier x u v h := by
    have old : stage N A f σ u (σ x).val = stage N A f σ v (σ x).val :=
      stage_read u v (fun y hy => h y (L.earlier (mem_filter.mp hy).2.2))
    have prev := M.ideal_read (L.prior x) u v (fun y hy => h y (L.mem_prior.mp hy))
    simp only [actual,pool,old,prev]

theorem Chronology.matches (L : Chronology σ) {S : Finset V} (hx : x ∈ S)
    (ok : x ∉ (L.conflict M N A f).hits S ω) :
    M.ideal L.order ω x =
    (select (spare N A (stage N A f σ ω (σ x).val) x) (ω x)).map Sum.inl := by
  rw [← pick_lift,L.ideal_at]
  exact (not_ne_iff.mp (fun ne => ok (mem_filter.mpr ⟨hx,ne⟩))).symm

end
end PCF
