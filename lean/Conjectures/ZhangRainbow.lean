import Conjectures.ZhangRainbowPairs

/-! Zhang, Question 5.5. The larger two vertices supply an instruction
for collapsing at most two triples onto one label. -/

namespace ZhangRainbow
open Set
open scoped Classical
noncomputable section

abbrev Triple := {p : OmegaOne × OmegaOne × OmegaOne // p.1 < p.2.1 ∧ p.2.1 < p.2.2}
abbrev Instructions := OmegaOne → OmegaOne → OmegaOne × OmegaOne

def tag (c : Instructions) (p : Triple) : Bool :=
  decide (p.val.1 = (c p.val.2.1 p.val.2.2).2)

def color (c : Instructions) (p : Triple) : OmegaOne :=
  code (code p.val.2, if tag c p then (c p.val.2.1 p.val.2.2).1 else p.val.1)

theorem two_bounded (c : Instructions) (γ : OmegaOne) :
    {p : Triple | color c p = γ}.encard ≤ 2 := by
  have hinj : Set.InjOn (tag c) {p : Triple | color c p = γ} := by
    rintro ⟨⟨i,x,y⟩,hi⟩ (hp : color _ _ = _) ⟨⟨j,u,v⟩,hj⟩ (hq : color _ _ = _) ht
    obtain ⟨he,he'⟩ := Prod.mk.inj (code.injective (hp.trans hq.symm))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (code.injective he)
    simp only [tag,decide_eq_true_eq] at he' ht
    by_cases h : i = (c x y).2
    · have h' : j = (c x y).2 := by
        simpa [h] using ht.symm
      exact Subtype.ext (Prod.ext (h.trans h'.symm) rfl)
    · have h' : j ≠ (c x y).2 := by simpa [h] using ht.symm
      have e : i = j := by simpa [h,h'] using he'
      subst j
      rfl
  exact (Set.encard_le_encard_of_injOn (t := Set.univ) (fun _ _ => mem_univ _) hinj).trans
    (by rw [Set.encard_univ,ENat.card_eq_coe_fintype_card]; simp)

def Prescribed (f : Triple → OmegaOne) : Prop :=
  ∀ (u v : OmegaOne) (huv : u < v), ∀ X : Set OmegaOne, ¬X.Countable →
    ∀ (hTail : ∀ x ∈ X, v < x), ∃ a b, ∃ ha : a ∈ X, ∃ _hb : b ∈ X, ∃ hab : a < b,
      f ⟨(u,a,b),lt_trans huv (hTail a ha),hab⟩ =
      f ⟨(v,a,b),hTail a ha,hab⟩

theorem prescribed_pair_collision :
    ∃ f : Triple → OmegaOne, (∀ γ, {p | f p = γ}.encard ≤ 2) ∧ Prescribed f := by
  obtain ⟨c,hc⟩ := pair_instructions
  refine ⟨color c,two_bounded c,?_⟩
  intro u v huv X hx ht
  obtain ⟨a,ha,b,hb,hab,he⟩ := hc X hx (u,v)
  exact ⟨a,b,ha,hb,hab,by simp [color,tag,he,huv.ne]⟩

def Inside (Y : Set OmegaOne) : Set Triple :=
  {p | p.val.1 ∈ Y ∧ p.val.2.1 ∈ Y ∧ p.val.2.2 ∈ Y}

theorem no_uncountable_rainbow :
    ∃ f : Triple → OmegaOne, (∀ γ, {p | f p = γ}.encard ≤ 2) ∧
      ∀ Y : Set OmegaOne, ¬Y.Countable → ¬Set.InjOn f (Inside Y) := by
  obtain ⟨f,hf,h⟩ := prescribed_pair_collision
  refine ⟨f,hf,fun Y hY hinj => ?_⟩
  have hs : Y.Nonempty := nonempty_iff_ne_empty.mpr (fun e => hY (by rw [e];simp))
  obtain ⟨u,hu⟩ := hs
  have ht : (Y ∩ Ioi u).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun e => tail hY u (by rw [e];simp))
  obtain ⟨v,hv,huv⟩ := ht
  obtain ⟨a,b,ha,hb,hab,he⟩ := h u v huv _ (tail hY v) fun _ hx => hx.2
  have hh := hinj ⟨hu,ha.1,hb.1⟩ ⟨hv,ha.1,hb.1⟩ he
  exact (show u < v from huv).ne (congrArg (fun p : Triple => p.val.1) hh)

end
end ZhangRainbow
