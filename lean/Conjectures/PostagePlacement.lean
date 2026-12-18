import Conjectures.PostageAim

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

omit [Fintype T] in
theorem tag_ne_aux (hi : kind P a i = .tag) (hj : kind P a j = .assist A) :
    aim P o a i ≠ aim P o a j := by
  have ha := (assist_iff.mp hj).2.1.2
  simp only [aim,hi,hj,tagRow,auxRow,posRow]
  by_cases ht : A = labels a
  · subst A
    simp [ha,prime,side,low]
    split <;> simp
  simp only [ht,ite_false]
  split <;> simp [side,prime,low]

omit [Fintype T] in
theorem aim_inj (hi : kind P a i ≠ .plain) (hj : kind P a j ≠ .plain)
    (he : aim P o a i = aim P o a j) : i = j := by
  cases h₁ : kind P a i with
  | plain => exact (hi h₁).elim
  | tag =>
    cases h₂ : kind P a j with
    | plain => exact (hj h₂).elim
    | tag =>
      by_cases hb : P.both (labels a)
      · apply tag_same h₁ h₂
        have hu := (tag_iff.mp h₁).2
        have hv := (tag_iff.mp h₂).2
        simp only [aim,h₁,h₂,tagRow,hb,true_and] at he
        unfold Pair.special at hu hv
        split at he <;> split at he <;> simp [low,prime] at he <;> grind
      exact solo h₁ h₂ hb
    | assist _ => exact (tag_ne_aux h₁ h₂ he).elim
  | assist A =>
    cases h₂ : kind P a j with
    | plain => exact (hj h₂).elim
    | tag => exact (tag_ne_aux h₂ h₁ he.symm).elim
    | assist B =>
      simp only [aim,h₁,h₂] at he
      exact aux_same h₁ h₂ he

omit [Fintype T] in
theorem gone_fixed (hg : gone P a i) : kind P a i ≠ .plain := by
  intro hi
  simp [gone,hi] at hg

omit [Fintype T] in
theorem bury_iff (hi : kind P a i ≠ .plain) :
    buried P o a (aim P o a i) ↔ gone P a i := by
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,he⟩
  exact aim_inj (gone_fixed hj) hi he ▸ hj

theorem extend (P : Pair T) (o : Fin h) (a : Fin h ↪ T) :
    ∃ σ : Equiv.Perm (Cell h T), ∀ i, kind P a i ≠ .plain → σ i = aim P o a i := by
  let S := {i : Cell h T // kind P a i ≠ .plain}
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : S => i.val) (fun i : S => aim P o a i.val)
    Subtype.val_injective (fun i j h => Subtype.ext (aim_inj i.property j.property h))
  exact ⟨σ,fun i hi => hσ ⟨i,hi⟩⟩

end
end Postage.Signed
