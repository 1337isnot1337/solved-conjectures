import Conjectures.UlamEmbedCut
import Conjectures.UlamPairPartite

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Many
open PCF UnavoidableBranching UnavoidablePartite
variable [DecidableEq V] [Fintype V] {A : System V}

theorem roles (tr : Triple A) (P : (Fin 3 → V) → Prop)
    (get : ∀ e ∈ A, ∃ x, edge x = e ∧ P x) :
    ∃ S : Finset (Fin 3 → V), A.card ≤ 27*S.card ∧ Partite S ∧
      ∀ x ∈ S, edge x ∈ A ∧ P x := by
  choose t ht using fun e : A => get e.val e.property
  let C (w : V → Fin 3) (e : A) := w (t e 0) = 0 ∧ w (t e 1) = 1 ∧ w (t e 2) = 2
  have prob1 (i : Fin 3) : prob (fun j => j = i) = 1/3 := by
    norm_num [prob,avg_eq]
    rw [sum_eq_single i]
    · exact ite_eq_left rfl
    · exact fun j _ ne => ite_eq_right ne
    · simp
  have hit (e : A) : prob (fun w => C w e) = 1/27 := by
    have inj : Injective (t e) := by
      have a : (univ.image (t e)).card = (univ : Finset (Fin 3)).card := by
        rw [← show edge (t e) = univ.image (t e) from by ext; simp [edge],(ht e).1,tr e e.property,
          card_univ,Fintype.card_fin]
      exact fun i j he => card_image_iff.mp a (mem_univ i) (mem_univ j) he
    unfold C
    rw [Embed.prob_three _ _ _ (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (fun j => j = 0) (fun j => j = 1) (fun j => j = 2),prob1,prob1,prob1]
    norm_num
  obtain ⟨w,h⟩ := Embed.at_least (fun w => ((univ.filter (C w)).card:ℝ))
  rw [avg_filter _ C,sum_congr rfl (fun e _ => hit e),sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_coe] at h
  let D := univ.filter (C w)
  have good (e) (he : e ∈ D) (i : Fin 3) : w (t e i) = i := by
    obtain ⟨a,b,c⟩ := (mem_filter.mp he).2
    fin_cases i
    · exact a
    · exact b
    · exact c
  refine ⟨D.image t,?_,?_,?_⟩
  · have inj : Injective t := fun e f eq =>
      Subtype.ext (((ht e).1.symm.trans (congrArg edge eq)).trans (ht f).1)
    rw [card_image_of_injective _ inj]
    exact_mod_cast (show (A.card:ℝ) ≤ 27*D.card by unfold D; linarith)
  · intro x hx y hy i j eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    exact (good e he i).symm.trans ((congrArg w eq).trans (good f hf j))
  intro x hx
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  exact ⟨by rw [(ht e).1]; exact e.property,(ht e).2⟩

end Many

end
end Ulam
