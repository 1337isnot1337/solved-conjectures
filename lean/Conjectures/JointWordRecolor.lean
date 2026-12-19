import Conjectures.JointWordFocusBound

/-! Give one fresh mark to each distinct sampled slot. If a label
is repeated, all its occurrences see the same new mark. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} [NeZero m] {M : ℝ} {H : Reading (Fin k) m → ℝ}

def leader (R : Fin k → Fin k → Prop) (i : Fin k) :=
  if h : ∃ j, R i j then Classical.choose h else i

def recolor (H : Reading (Fin k) m → ℝ) (w : Reading (Fin k) m) :=
  uniformMean fun a : Fin k → ZMod m => H (w.1,a ∘ leader w.1)

def contrast (H : Reading (Fin k) m → ℝ) (w : Reading (Fin k) m) :=
  H w - recolor H w

theorem recolor_bound (hH : ∀ w, |H w| ≤ M) (w) : |recolor H w| ≤ M :=
  mean_bound fun _ => hH _

theorem contrast_bound (hH : ∀ w, |H w| ≤ M) (w) : |contrast H w| ≤ 2 * M :=
  (abs_sub _ _).trans ((add_le_add (hH _) (recolor_bound hH _)).trans_eq (two_mul _).symm)

variable {P Ω : Type} [Fintype Ω] [Nonempty Ω] {X : Ω → P → ZMod m} {S : Finset P}

def relationOf (r : Fin k → P) := fun i j => r i = r j

theorem leader_section (r : Fin k → P) :
    ∃ e : Set.range r ↪ Fin k, ∀ i, e (Set.rangeFactorization r i) = leader (relationOf r) i := by
  let f := fun t : Set.range r => Classical.choose t.property
  have hf (t : Set.range r) : r (f t) = t.val := Classical.choose_spec t.property
  have hin : Function.Injective f := fun t u h =>
    Subtype.ext ((hf t).symm.trans ((congrArg r h).trans (hf u)))
  refine ⟨⟨f,hin⟩,?_⟩
  intro i
  have he : ∃ j, relationOf r i j := ⟨i,rfl⟩
  rw [leader,dite_eq_left he]
  change Classical.choose _ = _
  congr 1
  exact funext fun j => propext eq_comm

theorem free_sample (hc : Cluster X S) {r : Fin k → P} (hr : ∀ i, r i ∈ S)
    (hs : ∃ j ∈ S, j ∉ Set.range r) (H : Reading (Fin k) m → ℝ) :
    uniformMean (fun v => contrast H (relationOf r,X v ∘ r)) = 0 := by
  obtain ⟨j,hj,hout⟩ := hs
  let e : Set.range r ↪ P := ⟨Subtype.val,Subtype.val_injective⟩
  let f := fun a : Set.range r → ZMod m => H (relationOf r,a ∘ Set.rangeFactorization r)
  have hv (t : Set.range r) : ∃ i ∉ Set.range e, Shares X (e t) i := by
    have ht : e t ∈ S := by
      obtain ⟨i,hi⟩ := t.property
      change t.val ∈ S
      rw [← hi]
      exact hr i
    exact ⟨j,fun ⟨v,hv⟩ => hout (hv ▸ v.property),hc _ ht _ hj⟩
  obtain ⟨a,ha⟩ := leader_section r
  have he : a ∘ Set.rangeFactorization r = leader (relationOf r) := funext ha
  simp only [contrast,recolor,← he,mean_sub,mean_const]
  have hmean := mean_restrict a f
  have heq : (fun p q : Fin k => Classical.propDecidable (p = q)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  rw [heq] at hmean
  exact sub_eq_zero.mpr ((uniform_slots e hv f).trans hmean.symm)


end
end FerayNonpower.Joint
