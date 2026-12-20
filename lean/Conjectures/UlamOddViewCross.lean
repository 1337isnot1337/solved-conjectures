import Conjectures.UlamOddPackStop
import Conjectures.UlamOddAlignCut

namespace Ulam.Odd.Low
open Finset Function Real
open scoped Classical
noncomputable section

variable {d b n z : ℕ} {A R : System (Fin n)} {W : Finset (Fin n)}

/-- Choose the first d+1 points on each edge before cutting the vertices in two. -/
theorem view_cross (a : Uniform (arity d) A) :
    ∃ W : Finset (Fin n), ∃ B ⊆ A, A.card ≤ 2^(arity d)*B.card ∧
      ∀ e ∈ B, ∃ u ∈ W.powersetCard (d+1), ∃ v ∈ outside A W u, e = u ∪ v := by
  have pick (e) (he : e ∈ A) : ∃ u ⊆ e, u.card = d+1 :=
    exists_subset_card_eq (by rw [a _ he]; unfold arity; omega)
  choose! U sub card using pick
  let V (e) := e \ U e
  have eq (e) (he : e ∈ A) : U e ∪ V e = e := union_sdiff_of_subset (sub e he)
  obtain ⟨w,c⟩ := Align.cut A U V (fun _ _ => sdiff_disjoint.symm) (q := arity d)
    (fun e h => by rw [eq _ h,a _ h])
  let W := univ.filter fun x => w x = true
  refine ⟨W,A.filter (fun e => Align.colors w (U e) (V e)),filter_subset _ _,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),mul_comm] at c
    exact_mod_cast c
  intro e he
  obtain ⟨g,h,k⟩ := mem_filter.mp he
  refine ⟨U e,mem_powersetCard.mpr ⟨?_,card e g⟩,V e,out_mem.mpr ⟨⟨sdiff_disjoint,?_⟩,?_⟩,
    (eq _ g).symm⟩
  · exact fun x m => mem_filter.mpr ⟨mem_univ _,h x m⟩
  · rwa [union_comm,eq _ g]
  exact disjoint_left.mpr fun x hx j => Bool.noConfusion
    ((mem_filter.mp j).2.symm.trans (k x hx))

end
end Ulam.Odd.Low
