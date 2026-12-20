import Conjectures.EightCycleQuadRows

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {R : A → B → Prop} {h k : ℕ} {c : Bool} {w : A × B → Bool}

omit [DecidableEq B] in
theorem good_bound (u : GraphBounds R h) (hg : ¬badGrid R k c w)
    (hr : ¬badRows R h k c w) : Bound (keep R c w) h k := by
  intro S sub g x hx
  by_cases hfar : k ≤ (farSet S x).card
  · obtain ⟨T,ht,nt⟩ := exists_subset_card_eq hx
    obtain ⟨U,hu,nu⟩ := exists_subset_card_eq hfar
    exact False.elim (hg ⟨U,mem_powersetCard.mpr ⟨subset_univ _,nu⟩,
      T,mem_powersetCard.mpr ⟨subset_univ _,nt⟩,
      g.hits u sub hu ht (by rw [nt,nu,sq])⟩)
  by_contra! large
  have pos : 0 < (farSet S x).card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at large
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  have allR : ∀ ⦃a b⦄, S a b → R a b := fun _ _ h' => (sub h').1
  exact hr ⟨x,mem_univ _,z,mem_erase.mpr ⟨(far_iff.mp hz).2.1,mem_univ _⟩,
    (farSet S x).card,mem_range.mpr (by omega),farSet S x,
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,links S x,
    mem_powerset.mpr (g.candidates u allR hz),
    g.hits u sub (Subset.refl _) (Subset.refl _) large.le⟩

theorem prob_fail (u : GraphBounds R h) (c : Bool) (hk : 4 ≤ k)
    (hs : Fintype.card A + Fintype.card B ≤ 2^(k/8)) :
    prob (fun w : A × B → Bool => ¬Bound (keep R c w) h k) ≤ 1/8 := by
  refine (prob_mono ?_).trans ((prob_or (badGrid R k c) (badRows R h k c)).trans ?_)
  · intro w hw
    by_contra! bad
    exact hw (good_bound u bad.1 bad.2)
  · linarith only [prob_grid R c hk hs,prob_rows u c hk hs]

end
end EightCycle.Quad
