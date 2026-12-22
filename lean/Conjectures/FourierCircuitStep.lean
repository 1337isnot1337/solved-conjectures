import Conjectures.FourierCircuitRank
import Conjectures.FourierCircuitWitness

namespace FourierDim
open Finset
open scoped Classical
noncomputable section

namespace Circuits
open ABSS Module Real
variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
variable {H : Finset G} {D : Submodule (ZMod 2) G} {p a : ℝ}

omit [Fintype G] [DecidableEq G] in
theorem contains {T U : Finset G} {v : G}
    (old : D ≤ Submodule.span (ZMod 2) (T : Set G)) (m : U ⊆ T)
    (eq : D.mkQ (∑ x ∈ U, x) = D.mkQ v) :
    D ⊔ Submodule.span (ZMod 2) {v} ≤ Submodule.span (ZMod 2) (T : Set G) := by
  refine sup_le old (Submodule.span_le.mpr ?_)
  intro x m'
  have eq' : x = v := m'
  subst x
  have diff : v - (∑ x ∈ U, x) ∈ D := by
    rw [← Submodule.Quotient.mk_eq_zero,← D.mkQ_apply,map_sub,eq,sub_self]
  have z : (∑ x ∈ U, x) ∈ Submodule.span (ZMod 2) (T : Set G) :=
    Submodule.sum_mem _ fun x hx => Submodule.subset_span (m hx)
  change v ∈ Submodule.span (ZMod 2) (T : Set G)
  simpa only [sub_add_cancel] using (Submodule.span (ZMod 2) (T : Set G)).add_mem (old diff) z

theorem safe_step (h : Safe H p a D) (lp : 0 ≤ p) (up : p ≤ 1) (pa : 0 < a)
    (bad : ¬Rare ((H.image D.mkQ).erase 0) a) :
    ∃ E : Submodule (ZMod 2) G, Safe H p a E ∧ finrank (ZMod 2) D < finrank (ZMod 2) E := by
  unfold Rare at bad
  push Not at bad
  obtain ⟨b,n,F,short,dis,many⟩ := bad
  obtain ⟨W,card,apart,reps⟩ := lift_family D H b F short dis
  rw [← card] at many
  obtain ⟨v,hv⟩ := D.mkQ_surjective b
  let E := D ⊔ Submodule.span (ZMod 2) {v}
  have le : D < E := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro t
    have m : v ∈ D := t (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    exact n (hv.symm.trans ((Submodule.Quotient.mk_eq_zero D).mpr m))
  have gain := Submodule.finrank_lt_finrank_of_lt le
  refine ⟨E,⟨?_,?_⟩,gain⟩
  · have w : 0 < (W.card:ℝ) := pa.trans_le many
    obtain ⟨U,u⟩ := card_pos.mp (show 0 < W.card by exact_mod_cast w)
    exact contains h.inside (reps _ u).1 ((reps _ u).2.2.trans hv.symm)
  have cover (ω : G → Bool) (fail : fails H E ω) : fails H D ω ∨ missed W ω := by
    refine or_iff_not_imp_left.mpr ?_
    intro yes U u hit
    have sub : U ⊆ sample H ω := fun x hx => mem_filter.mpr ⟨(reps _ u).1 hx,hit x hx⟩
    exact fail (contains (not_not.mp yes) sub ((reps _ u).2.2.trans hv.symm))
  apply (chance_mono (draw_nn lp up) cover).trans
  apply (chance_or (draw_nn lp up) (fails H D) (missed W)).trans
  apply (add_le_add h.failure (miss_bound lp up W apart many (fun _ u => (reps _ u).2.1))).trans
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast gain : (finrank (ZMod 2) D:ℝ)+1 ≤
    finrank (ZMod 2) E) (exp_pos _).le

theorem sparse_image (H : Finset G) (lp : 0 ≤ p) (up : p ≤ 1) (pa : 0 < a)
    (small : H.card*exp (-(a*p^7)) ≤ 1/2) :
    ∃ D : Submodule (ZMod 2) G, (finrank (ZMod 2) D:ℝ) ≤ 2*(H.card*p) ∧
      Rare ((H.image D.mkQ).erase 0) a := by
  obtain ⟨D,h,max⟩ := safe_max H p a
  refine ⟨D,h.cost lp up small,?_⟩
  by_contra bad
  obtain ⟨E,e,r⟩ := safe_step h lp up pa bad
  exact r.not_ge (max E e)


end Circuits
end
end FourierDim
