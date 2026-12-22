import Conjectures.FastJLEmbeddings

/-! Parallel identical circuits allow an order between adjacent grid points.
There are at most a fixed number of copies. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {s k : ℕ} {r : ℝ}

omit [Fintype I] [Fintype J] in
theorem Sparse.move {x : V I} (h : Sparse k x) {f : J → I}
    (hf : Function.Injective f) : Sparse k (fun j => x (f j)) := by
  obtain ⟨S,hS,hs⟩ := h
  let t := S.preimage f hf.injOn
  have ht : t.card ≤ S.card := by
    rw [← card_image_of_injective t hf]
    exact card_le_card fun j hj => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_preimage.mp hi
  exact ⟨t,ht.trans hS,fun i hi => hs _ (mt mem_preimage.mpr hi)⟩

theorem Ball.move {x : V I} (h : Ball k x) (e : J ≃ I) :
    Ball k (fun j => x (e j)) :=
  ⟨h.1.move e.injective,by unfold len; rw [en_relabel]; exact h.2⟩

theorem Ball.slice {x : V (J × K)} (h : Ball k x) (j : J) :
    Ball (min k (Fintype.card K)) (fun i => x (j,i)) := by
  obtain ⟨s,hs,ho⟩ := h.1.move (f:=fun i => (j,i)) (fun _ _ he => (Prod.mk.inj he).2)
  refine ⟨⟨s,le_min hs (card_le_univ _),ho⟩,en_unit ?_⟩
  have ht := unit_en h.2
  rw [en_prod] at ht
  exact (single_le_sum (f:=fun a => en (fun i => x (a,i)))
    (fun _ _ => en_nn _) (mem_univ j)).trans ht

theorem Mix.copies {Q : Rotation K} (h : Mix s Q r) (hs : min k (Fintype.card K) ≤ s)
    (e : I ≃ J × K) {x y : V I} (hx : Ball k x) (hy : Ball k y) :
    |ip (((Q.copies J).rename e).act x) y| ≤ Fintype.card J * r := by
  let a := fun u => x (e.symm u)
  let b := fun u => y (e.symm u)
  change |ip (fun i => (Q.copies J).act a (e i)) y| ≤ _
  rw [ip_relabel',ip_prod]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (j : J) :
      |ip (Q.act (fun i => a (j,i))) (fun i => b (j,i))| ≤ r :=
    h.pair (((hx.move e.symm).slice j).mono hs) (((hy.move e.symm).slice j).mono hs)
  exact (sum_le_sum (s:=univ) (fun j _ => hh j)).trans_eq (by simp)

end
end FastJL
