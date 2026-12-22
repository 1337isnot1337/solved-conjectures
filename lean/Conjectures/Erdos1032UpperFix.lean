import Conjectures.Erdos1032UpperClosure

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}

theorem large_fiber (big : 3*(4*n+2) < I.card) (f : ID n → Paint n) (x : Fin n) :
    ∃ a ∈ palette I f x, 4*n+2 < (fiber I f x a).card := by
  by_contra! h
  have sub : I ⊆ (palette I f x).biUnion (fiber I f x) := fun i m =>
    mem_biUnion.mpr ⟨f i x,avail m f x,mem_filter.mpr ⟨m,rfl⟩⟩
  apply big.not_ge
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (palette_size _ _ _)

/-- A binary region has a proper coloring if enough witnesses survive.
One literal of a chosen vertex has enough witnesses to start propagation. -/
theorem solve_binary (e : Errors G I f) (big : 3*(4*n+2) < I.card)
    (binary : ∀ x ∈ S, (palette I f x).card = 2) : ∃ q, Valid G I f S q := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨fun _ => 0,by simp [h,Valid]⟩
  obtain ⟨a,ha,large⟩ := large_fiber big f x
  let J := fiber I f x a
  let D (K : Finset (ID n)) := K = J
  have c : Compatible I D := by
    refine ⟨?_,?_⟩
    · intro K h
      exact h.symm ▸ (show J ⊆ I from filter_subset _ _)
    intro K h U u
    change K = J at h
    change U = J at u
    rw [h,u,inter_self]
    exact large
  have start : Forced I f D S {x} (fun _ => a) := by
    refine ⟨singleton_subset_iff.mpr hx,fun _ h => (mem_singleton.mp h).symm ▸ ha,?_,
      fun _ h _ => binary _ h⟩
    intro y hy
    rw [mem_singleton] at hy
    subst y
    refine ⟨J,rfl,?_⟩
    have empty : (J.filter fun i => f i x ≠ a) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i m
      exact (mem_filter.mp m).2 (mem_filter.mp (mem_filter.mp m).1).2
    rw [empty,card_empty]
    exact Nat.zero_le _
  obtain ⟨B,mem,q,h⟩ := start.close e c
  have lt : S \ B ⊂ S := ⟨sdiff_subset,fun t =>
    (mem_sdiff.mp (t hx)).2 (mem (mem_singleton_self _))⟩
  obtain ⟨r,v⟩ := ih _ lt (fun y m => binary _ (mem_sdiff.mp m).1)
  exact h.join v

end
end Erdos1032.Upper
