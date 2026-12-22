import Conjectures.SquareBracketStrong

/-! Todorčević's square-bracket coloring on the first uncountable ordinal,
with a pair of ordinals as the prescribed instruction. -/

namespace ZhangRainbow
open Cardinal Set
noncomputable section

abbrev OmegaOne := Set.Iio (Cardinal.ord (Cardinal.aleph.{0} 1))
abbrev X := (Cardinal.aleph.{0} 1).ord.ToType

def e : OmegaOne ≃o X := Ordinal.ToType.mk

lemma size (s : Set OmegaOne) (hs : ¬s.Countable) : #(e '' s) = #X := by
  refine le_antisymm (mk_set_le _) ?_
  conv_lhs => rw [mk_ord_toType, ← succ_aleph0]
  rw [Order.succ_le_iff]
  by_contra! h
  have hc : (e '' s).Countable := mk_le_aleph0_iff.mp h
  apply hs
  apply (hc.image e.symm).mono
  intro x hx
  exact ⟨e x,mem_image_of_mem e hx,e.symm_apply_apply x⟩

lemma pair_size : #(X × X) = #X := by
  rw [mk_prod,lift_id,mul_eq_self (by rw [mk_ord_toType,← succ_aleph0];exact Order.le_succ _)]

def code : OmegaOne × OmegaOne ≃ OmegaOne :=
  (Equiv.prodCongr e.toEquiv e.toEquiv).trans ((Cardinal.eq.mp pair_size).some.trans e.symm.toEquiv)

lemma pair_instructions : ∃ c : OmegaOne → OmegaOne → OmegaOne × OmegaOne,
    ∀ S : Set OmegaOne, ¬S.Countable → ∀ i,
      ∃ x ∈ S, ∃ y ∈ S, x < y ∧ c x y = i := by
  have h := SquareBracket.successor_regular _ (Cardinal.isRegular_aleph0.{0})
  rw [succ_aleph0] at h
  obtain ⟨c,hc⟩ := h
  refine ⟨fun a b => code.symm (e.symm (c (e a) (e b))),fun S hs i => ?_⟩
  obtain ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,hab,he⟩ := hc _ (size S hs) (e (code i))
  exact ⟨a,ha,b,hb,e.lt_iff_lt.mp hab,by simp [he]⟩

lemma bounded_countable (b : OmegaOne) : (Set.Iic b).Countable := by
  have h : #(Iic (e b)) < #X := mk_Iic_lt _ (by simp [X]) (by
    rw [mk_ord_toType, ← succ_aleph0]
    exact Order.le_succ _)
  conv_rhs at h => rw [mk_ord_toType, ← succ_aleph0]
  rw [Order.lt_succ_iff] at h
  have hc : (Iic (e b)).Countable := mk_le_aleph0_iff.mp h
  apply (hc.image e.symm).mono
  intro x hx
  exact ⟨e x,e.monotone hx,e.symm_apply_apply x⟩

lemma tail {S : Set OmegaOne} (hs : ¬S.Countable) (b : OmegaOne) :
    ¬(S ∩ Ioi b).Countable := by
  intro h
  apply hs
  exact ((bounded_countable b).union h).mono (fun x hx =>
    (le_or_gt x b).imp id (fun ht => ⟨hx,ht⟩))

end
end ZhangRainbow
