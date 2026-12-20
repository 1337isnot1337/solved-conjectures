import Conjectures.YanPengSymDegree
import Conjectures.YanPengSymClasses
import Conjectures.YanPengSymMax

/-! Lexicographic improvement by a single change, on any chosen subset
of vertices that still contains an uncovered pair of distinct labels. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


private theorem replace_label (adm : Admissible U p) (sub : W ⊆ U)
    (hx : x ∈ W) (hy : y ∈ W) (diff : p x ≠ p y) (off : ¬ Covered G (p x) (p y))
    (cmp : degree (BL r U G p) x ≤ degree (BL r U G p) y ∧
      (degree (BL r U G p) x = degree (BL r U G p) y → labelSize U p x ≤ labelSize U p y)) :
    ∃ z ∈ W, ∃ p', Admissible U p' ∧ Improves r U G p p' ∧ ∀ u, u ≠ z → p' u = p u := by
  let p' := Function.update p x (p y)
  have move : p' x = p y := Function.update_self _ _ _
  have eq : ∀ z, z ≠ x → p' z = p z := fun _ ne => Function.update_of_ne ne _ _
  refine ⟨x,hx,p',?_,?_,eq⟩
  · intro z hz
    by_cases h : z = x
    · rw [h,move]
      exact adm _ (sub hy)
    rw [eq _ h]
    exact adm _ hz
  have gain := BL_gain r (sub hx) off move eq
  obtain ⟨le,tie⟩ := cmp
  refine ⟨by omega,fun same => ?_⟩
  exact concentration_increases (sub hx) diff (tie (by omega)) move eq

theorem BL_improve (_ug : IsUniform r G) (adm : Admissible U p) (sub : W ⊆ U) :
    Saturated G W p ∨
    ∃ x ∈ W, ∃ p', Admissible U p' ∧ Improves r U G p p' ∧ ∀ z, z ≠ x → p' z = p z := by
  by_cases sat : Saturated G W p
  · exact Or.inl sat
  right
  unfold Saturated at sat
  push Not at sat
  obtain ⟨x,hx,y,hy,diff,off⟩ := sat
  by_cases cmp : degree (BL r U G p) x ≤ degree (BL r U G p) y ∧
      (degree (BL r U G p) x = degree (BL r U G p) y → labelSize U p x ≤ labelSize U p y)
  · exact replace_label adm sub hx hy diff off cmp
  refine replace_label adm sub hy hx diff.symm ?_ (by omega)
  rintro ⟨e,he,b,a⟩
  exact off ⟨e,he,a,b⟩

end
end YanPengSparsePerfection.Turan
