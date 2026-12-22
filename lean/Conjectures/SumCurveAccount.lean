import Conjectures.SumCurveOutput

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

def Realization (n t Q x R H : ℕ) :=
  ∃ A : Finset ℤ, ∃ l : ℕ, Inside ((n+6)*x^2) A ∧
    Q*t*l ≤ (Q+2)*x ∧ A.card ≤ R*l ∧
    2*n*x^2 ≤ (sums A).card + H*l^2 + errors Q*x^2

variable {T : Type} [Fintype T] (f : T → ℕ)

theorem tally (hf : ∀ a, f a < n) (ht : 0 < t)
    (hc : 2*n*(4*Fintype.card (Tag T (2*n) t)) ≤ t^2)
    (h : Chart (scheme f ht hc) t Q x) :
    Realization n t Q x (Fintype.card T) (shortage f (2*n) (t^2)) := by
  obtain ⟨Y,fY,F,B,hl,hb,ha,hr⟩ := h
  let g := fun j : ℕ => (j:ℤ)+2
  refine ⟨outcome F,Fintype.card Y,?_,hl,outcome_card F,?_⟩
  · intro z hz
    obtain ⟨⟨a,y⟩,_,rfl⟩ := mem_image.mp hz
    have hm : (scheme f ht hc).mark (.inl a) < n := by
      change (f a:ℤ) < (n:ℤ)
      exact_mod_cast hf a
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] using ha _ hm y
  have hg : Function.Injective g := by intro i j he;unfold g at he;omega
  have hp : (range (2*n*x^2)).image g ⊆
      (sums (outcome F) ∪ voidSums f F) ∪ B.image g := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    by_cases hm : j ∈ B
    · exact mem_union_right _ (mem_image_of_mem _ hm)
    obtain ⟨p,d,he⟩ := hr j (mem_range.mp hj) hm
    have hw := split_sum f F p d
    apply mem_union_left
    unfold g
    rw [← he]
    exact hw
  have hu := card_le_card hp
  rw [card_image_of_injective _ hg,card_range] at hu
  exact hu.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl (void_card f F))) (card_image_le.trans hb)))

theorem realize_seq (hd : Dirichlet) (hn : 0 < n) (hq : 0 < Q)
    (hf : ∀ a, f a < n) (ht : 0 < t)
    (hs : 0 < s) (he : (Q+1)*s = Q*t)
    (hc : 2*n*(4*Fintype.card (Tag T (2*n) t)) ≤ t^2) :
    ∃ D d, 0 < D ∧ 0 < d ∧ ∀ᶠ v in atTop,
      Realization n t Q (scale D d v) (Fintype.card T) (shortage f (2*n) (t^2)) := by
  obtain ⟨m,X,fX,G,hp,hT,h₁,h₂⟩ :=
    Stage.supply hd (by decide) (scheme f ht hc)
  have hst : s ≤ t := by nlinarith
  obtain ⟨D,d,hD,hδ,hu⟩ := chart_seq G hn hT h₁ h₂ (by rw [hp];rfl)
    (by rw [hp];exact fewer_slots (by decide) hst he) hs he.ge
  rw [hp] at hu
  exact ⟨D,d,hD,hδ,hu.mono fun _ hh => tally f hf ht hc hh⟩

end
end SumCurve
