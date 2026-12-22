import Conjectures.PostagePattern

namespace Postage.Place
open Finset
noncomputable section


variable {h : ℕ} {B : Type} [DecidableEq B] {s : Finset (Finset B)} {a : Finset B}

theorem pulses (hp : Joint.Pattern h s) (ha : a ∈ s) (D : Type) [AddCommMonoid D] :
    ∃ τ : (↥(s.erase a) → D) → B → D, ∀ z,
      (∀ v, v ∉ Joint.pool s → τ z v = 0) ∧
      (∑ v ∈ a, τ z v) = 0 ∧
      ∀ b : ↥(s.erase a), (∑ v ∈ b.val, τ z v) = z b := by
  let I := ↥(s.erase a)
  have hm (b : I) : b.val ∈ s := (mem_erase.mp b.property).2
  have hx (b : I) := hp.present _ (hm b)
  choose p h using hx
  have hi : Function.Injective p := by
    intro b c he
    exact Subtype.ext (hp.unique (hm b) (hm c) (h b) (he.symm ▸ h c))
  refine ⟨fun z => Function.extend p z 0,?_⟩
  intro z
  have hz (v : B) (hv : ¬∃ b, p b = v) : Function.extend p z 0 v = 0 :=
    Function.extend_apply' z (0 : B → D) v hv
  refine ⟨?_,?_,?_⟩
  · intro v hv
    apply hz
    rintro ⟨b,rfl⟩
    exact hv (Joint.member (hm b) (h b))
  · apply sum_eq_zero
    intro v hv
    apply hz
    rintro ⟨b,rfl⟩
    exact (mem_erase.mp b.property).1 (hp.unique (hm b) ha (h b) hv)
  intro b
  rw [sum_eq_single_of_mem _ (h b)]
  · exact hi.extend_apply _ _ _
  intro v hv he
  apply hz
  rintro ⟨c,rfl⟩
  have hc : c = b := Subtype.ext (hp.unique (hm c) (hm b) (h c) hv)
  exact he (congrArg p hc)

end
end Postage.Place
