import Conjectures.CliqueFreePackingSharpForbidden
import Conjectures.CliqueFreePackingSharpSequence

/-! Turn a partition of the cover into proper colorings. Every local
color occurs exactly once at its vertex. For lists the forbidden
pairs are equal colors on adjacent vertices. -/

namespace CliqueFreePacking.Sharp
open Finset Drift Sampling
noncomputable section

variable {B : Type} [Fintype B] {k : ℕ} {d : ℝ} {G : SimpleGraph B}
    {M : B → Fin k → B → Fin k → Prop}

theorem correspondence (h : PackingAt 3 d k) (tri : NoClique G 3)
    (degree : Degree G d) (hm : Forbidden G M) :
    ∃ color : Fin k → B → Fin k, (∀ b, Function.Bijective fun i => color i b) ∧
      ∀ i b c, ¬ M b (color i b) c (color i c) := by
  obtain ⟨P,covers,one,indep⟩ :=
    h hm.graph (Forbidden.part k) (hm.free tri) Forbidden.parts Forbidden.size
      (hm.degree degree) hm.matching
  have exists_color (i : Fin k) (b : B) : ∃ j, (b,j) ∈ P i := by
    obtain ⟨⟨c,j⟩,⟨hj,hc⟩,_⟩ := one i b
    have e : c = b := Forbidden.mem_part.mp hc
    exact ⟨j,e ▸ hj⟩
  choose color hc using exists_color
  refine ⟨color,fun b => ⟨?_,?_⟩,?_⟩
  · intro i j e
    change color i b = color j b at e
    exact (covers (b,color j b)).unique (by rw [← e]; exact hc i b) (hc j b)
  · intro j
    obtain ⟨i,hi,_⟩ := covers (b,j)
    exact ⟨i,congrArg Prod.snd ((one i b).unique
      ⟨hc i b,Forbidden.mem_part.mpr rfl⟩ ⟨hi,Forbidden.mem_part.mpr rfl⟩)⟩
  intro i b c e
  have he : hm.graph.Adj (b,color i b) (c,color i c) := e
  exact indep i (hc i b) (hc i c) he.ne he

theorem list_packing {A : Type*} (h : PackingAt 3 d k) (tri : NoClique G 3)
    (degree : Degree G d) (L : B → Finset A) (size : ∀ b, (L b).card = k) :
    ∃ color : Fin k → B → A, (∀ i b, color i b ∈ L b) ∧
      (∀ b, ∀ x ∈ L b, ∃! i, color i b = x) ∧
      ∀ i b c, G.Adj b c → color i b ≠ color i c := by
  let e (b : B) := (Finset.equivFinOfCardEq (size b)).symm
  let M (b : B) (i : Fin k) (c : B) (j : Fin k) :=
    G.Adj b c ∧ (e b i).val = (e c j).val
  have hm : Forbidden G M := by
    refine ⟨fun _ _ _ _ t => t.1,fun _ _ _ _ t => ⟨t.1.symm,t.2.symm⟩,?_⟩
    exact fun _ _ c _ _ u v => (e c).injective (Subtype.ext (u.2.symm.trans v.2))
  obtain ⟨z,hz,ok⟩ := correspondence h tri degree hm
  refine ⟨fun i b => (e b (z i b)).val,fun i b => (e b (z i b)).property,?_,
    fun i b c edge eq => ok i b c ⟨edge,eq⟩⟩
  intro b x hx
  have hb : Function.Bijective (fun i => e b (z i b)) := (e b).bijective.comp (hz b)
  obtain ⟨i,hi⟩ := hb.2 ⟨x,hx⟩
  have he : (e b (z i b)).val = x := congrArg Subtype.val hi
  exact ⟨i,he,fun j hj => hb.1 (Subtype.ext (hj.trans he.symm))⟩

end
end CliqueFreePacking.Sharp
