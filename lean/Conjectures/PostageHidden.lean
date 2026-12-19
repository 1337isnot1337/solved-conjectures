import Conjectures.PostagePlacement

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

omit [Fintype T] in
theorem has_tag (hv : v ∈ labels a) (ht : P.special v) :
    ∃ j : Cell h T, kind P a j = .tag ∧ a j.1 = v := by
  obtain ⟨i,rfl⟩ := mem_labels.mp hv
  exact ⟨(i,none),tag_iff.mpr ⟨rfl,ht⟩,rfl⟩

omit [Fintype T] in
theorem has_aux (hv : v ∈ labels a) (hb : ¬P.both (labels a)) :
    ∃ j : Cell h T, kind P a j = .assist (labels a) ∧ a j.1 = v := by
  obtain ⟨i,rfl⟩ := mem_labels.mp hv
  exact ⟨(i,aux (labels a)),assist_iff.mpr ⟨rfl,⟨size_labels a,hb⟩,inside _ _⟩,rfl⟩

omit [Fintype T] in
theorem hide_pos (o : Fin h) (hv : v ∈ labels a) (hb : ¬P.both (labels a)) :
    buried P o a (posRow P o (labels a) v) := by
  obtain ⟨j,hj,rfl⟩ := has_aux hv hb
  exact ⟨j,by simp [gone,hj],by simp [aim,hj,auxRow]⟩

omit [Fintype T] in
theorem hide_low (P : Pair T) (o : Fin h) (a : Fin h ↪ T) :
    buried P o a (low o) := by
  by_cases hb : P.both (labels a)
  · obtain ⟨j,hj,he⟩ := has_tag hb.1 (P:=P) (Or.inl rfl)
    exact ⟨j,by simp [gone,hj,hb],by simp [aim,hj,tagRow,hb,he]⟩
  simpa [posRow] using hide_pos o (P.pivot_mem (inside a o)) hb

omit [Fintype T] in
theorem hide_prime (o : Fin h) (hb : P.both (labels a)) :
    buried P o a (prime o) := by
  obtain ⟨j,hj,he⟩ := has_tag hb.2 (P:=P) (Or.inr rfl)
  exact ⟨j,by simp [gone,hj,hb],by simp [aim,hj,tagRow,he,P.ne.symm]⟩

omit [Fintype T] in
theorem other_side (hA : A ≠ labels a) (P : Pair T) (o : Fin h) (v : T) :
    ¬ buried P o a (side o A v) := by
  rintro ⟨j,hg,he⟩
  cases h : kind P a j with
  | plain => exact gone_fixed hg h
  | tag =>
    simp only [aim,h,tagRow] at he
    split at he <;> simp [low,prime,side] at he
  | assist B =>
    have hb : B = labels a := by simpa [gone,h] using hg
    simp only [aim,h,auxRow,hb,ite_true,posRow] at he
    split at he <;> simp [side,low,hA.symm] at he

end
end Postage.Signed
