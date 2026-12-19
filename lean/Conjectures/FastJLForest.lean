import Conjectures.FastJLDemand

/-!
A distribution on two circuits tested after arbitrary fixed input
rotations. At the next phase the tests may start either at the original
inputs or at the two new midpoints.
-/
namespace FastJL
open Real
open scoped Classical
noncomputable section

structure Ensemble (I : Type) [Fintype I] where
  Ω : Type
  finite : Fintype Ω
  pop : Nonempty Ω
  left : Ω → Rotation I
  right : Ω → Rotation I

attribute [instance] Ensemble.finite Ensemble.pop

variable {I : Type} [Fintype I] {b p l r m : ℕ} {ρ : ℝ}

theorem Rotation.assoc (P Q R : Rotation I) :
    (P.seq Q).seq R = P.seq (Q.seq R) := by
  simp only [Rotation.seq,add_assoc]

theorem risk.join {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P Q R : A → B → Prop) (H : A × B → Prop) {δ τ : ℝ}
    (h₁ : ∀ b, risk (fun a => P a b) ≤ δ) (h₂ : ∀ a, risk (Q a) ≤ τ)
    (h₃ : ∀ a, risk (R a) ≤ τ)
    (h : ∀ a b, P a b → Q a b → R a b → H (a,b)) : risk H ≤ δ+(τ+τ) :=
  slant (both (prod' P h₁) (both (prod Q h₂) (prod R h₃)))
    (fun ⟨a,b⟩ hh => h a b hh.1 hh.2.1 hh.2.2)

namespace Ensemble

def idle (I : Type) [Fintype I] : Ensemble I :=
  ⟨Unit,inferInstance,inferInstance,fun _ => Rotation.ident I,fun _ => Rotation.ident I⟩

def attach (L : Layer I r ρ) (m : ℕ) (F : Ensemble I) : Ensemble I :=
  ⟨PairDice I m × F.Ω,inferInstance,inferInstance,
    fun w => (L.chain (m+m) w.1.1).seq (F.left w.2),
    fun w => (L.chain (m+m) w.1.2).seq (F.right w.2)⟩

def fits (F : Ensemble I) (T : ℝ) := ∀ w, (F.left w).cost ≤ T ∧ (F.right w).cost ≤ T

def meets (F : Ensemble I) (b p l : ℕ) :=
  ∀ P Q : Rotation I,
    risk (fun a => Demand b p l (P.seq (F.left a)) (Q.seq (F.right a))) ≤ damping b l

theorem idle_meets (hb : 1 < b) (hl : p < l) : (idle I).meets b p l := by
  intro P Q
  exact avg_le fun _ => (hit_false (not_not.mpr (Demand.idle hl _ _))).le.trans
    (damp_pos hb l).le

theorem fits.attach {F : Ensemble I} {T t : ℝ} {L : Layer I r ρ}
    (h : F.fits T) (hc : ∀ w, (L.chain (m+m) w).cost ≤ t) :
    (attach L m F).fits (t+T) := by
  intro w
  exact ⟨add_le_add (hc w.1.1) (h w.2).1,add_le_add (hc w.1.2) (h w.2).2⟩

theorem fits.mono {F : Ensemble I} {T t : ℝ} (h : F.fits T) (ht : T ≤ t) :
    F.fits t := fun w => ⟨(h w).1.trans ht,(h w).2.trans ht⟩

end Ensemble
end
end FastJL
