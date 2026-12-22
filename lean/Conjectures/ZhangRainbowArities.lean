import Conjectures.ZhangRainbow

/-! Higher arities. Represent the increasing enumeration by its first
three elements and the increasing list of all remaining elements. -/

namespace ZhangRainbow
open Set Cardinal
noncomputable section

abbrev Tuple (k : ℕ) := {p : Triple × List OmegaOne //
  p.2.length = k ∧ p.2.Pairwise (· < ·) ∧ ∀ x ∈ p.2, p.1.val.2.2 < x}

def withinSet {k : ℕ} (Y : Set OmegaOne) : Set (Tuple k) :=
  {p | p.val.1 ∈ Inside Y ∧ ∀ x ∈ p.val.2, x ∈ Y}

theorem record_code : ∃ s : OmegaOne × List OmegaOne → OmegaOne, Function.Injective s := by
  have : Infinite X := aleph0_le_mk_iff.mp (by
    rw [mk_ord_toType, ← succ_aleph0]
    exact Order.le_succ _)
  have he : #(List X) = #X := mk_list_eq_mk X
  let g := (Cardinal.eq.mp he).some
  refine ⟨fun p => code (p.1,e.symm (g (p.2.map e))),?_⟩
  intro a b h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (code.injective h)
  exact Prod.ext h₁ (List.map_injective_iff.mpr e.injective (g.injective (e.symm.injective h₂)))

theorem extend_inside {Y : Set OmegaOne} (hy : ¬Y.Countable) (k : ℕ) (b : OmegaOne) :
    ∃ L : List OmegaOne, L.length = k ∧ L.Pairwise (· < ·) ∧
      (∀ x ∈ L, b < x) ∧ ∀ x ∈ L, x ∈ Y := by
  induction k generalizing b with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    have ht : (Y ∩ Ioi b).Nonempty :=
      nonempty_iff_ne_empty.mpr (fun e => tail hy b (by rw [e];simp))
    obtain ⟨a,ha,hba⟩ := ht
    obtain ⟨L,hL,hp,hg,hm⟩ := ih a
    refine ⟨a::L,by simp [hL],List.pairwise_cons.mpr ⟨hg,hp⟩,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hba
      · exact lt_trans hba (hg x hx)
    · intro x hx
      exact (List.mem_cons.mp hx).elim (fun h => h.symm ▸ ha) (hm x)

/-- Every finite arity 3+k. The tail has length k and is recorded in full. -/
theorem higher_arities (k : ℕ) :
    ∃ g : Tuple k → OmegaOne, (∀ γ, {p | g p = γ}.encard ≤ 2) ∧
      ∀ Y : Set OmegaOne, ¬Y.Countable → ¬Set.InjOn g (withinSet Y) := by
  obtain ⟨f,hf,h⟩ := no_uncountable_rainbow
  obtain ⟨s,hs⟩ := record_code
  let g (p : Tuple k) := s (f p.val.1,p.val.2)
  refine ⟨g,?_,?_⟩
  · intro γ
    by_cases hh : ∃ p, g p = γ
    · obtain ⟨p,rfl⟩ := hh
      refine le_trans ?_ (hf (f p.val.1))
      refine encard_le_encard_of_injOn (f := fun q : Tuple k => q.val.1) ?_ ?_
      · intro q hq
        exact (Prod.mk.inj (hs hq)).1
      · intro x hx y hy he
        have eq := (Prod.mk.inj (hs (show g x = g p from hx))).2
        have eq' := (Prod.mk.inj (hs (show g y = g p from hy))).2
        exact Subtype.ext (Prod.ext he (eq.trans eq'.symm))
    · have hem : {p | g p = γ} = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => hh ⟨p,hp⟩)
      rw [hem]; simp
  · intro Y hy hi
    apply h Y hy
    intro p hp q hq he
    obtain ⟨L,hl,hw,hg,hm⟩ := extend_inside hy k (max p.val.2.2 q.val.2.2)
    let a : Tuple k := ⟨(p,L),hl,hw,fun x hx => (le_max_left _ _).trans_lt (hg x hx)⟩
    let b : Tuple k := ⟨(q,L),hl,hw,fun x hx => (le_max_right _ _).trans_lt (hg x hx)⟩
    have hab : g a = g b := congrArg s (Prod.ext he rfl)
    exact congrArg (fun z : Tuple k => z.val.1) (hi ⟨hp,hm⟩ ⟨hq,hm⟩ hab)

end
end ZhangRainbow
