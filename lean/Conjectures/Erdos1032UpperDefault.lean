import Conjectures.Erdos1032UpperFix
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}

/-- For a full list impose a preferred color. A singleton needs no restriction. -/
def Seed (I : Finset (ID n)) (f : ID n → Paint n) (p : Paint n) (J : Finset (ID n)) :=
  J = I ∨ ∃ x, (palette I f x).card = 3 ∧ J = fiber I f x (p x)

theorem Seed.sub (h : Seed I f p J) : J ⊆ I := by
  rcases h with rfl|⟨x,_,rfl⟩
  · exact Subset.refl _
  exact filter_subset _ _

theorem start_default (ok : ∀ x, p x ∈ palette I f x) :
    Forced I f (Seed I f p) univ (univ.filter fun x => (palette I f x).card ≠ 2) p := by
  refine ⟨subset_univ _,fun x _ => ok x,?_,?_⟩
  · intro x hx
    by_cases h : (palette I f x).card = 3
    · refine ⟨fiber I f x (p x),Or.inr ⟨x,h,rfl⟩,?_⟩
      have w : ((fiber I f x (p x)).filter fun i => f i x ≠ p x) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i m
        exact (mem_filter.mp m).2 (mem_filter.mp (mem_filter.mp m).1).2
      rw [w,card_empty]
      exact Nat.zero_le _
    have z := (mem_filter.mp hx).2
    have a : (palette I f x).card ≤ 1 := by have := palette_size I f x; omega
    refine ⟨I,Or.inl rfl,?_⟩
    have w : (I.filter fun i => f i x ≠ p x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i m
      exact (mem_filter.mp m).2 (card_le_one.mp a _ (avail (mem_filter.mp m).1 f x) _ (ok _))
    rw [w,card_empty]
    exact Nat.zero_le _
  intro x hx h
  exact of_not_not (fun a => h (mem_filter.mpr ⟨hx,a⟩))

theorem seed_pair (e : Errors G I f) (big : 3*(4*n+2) < I.card)
    (no : ¬G.Colorable 3) (ok : ∀ x, p x ∈ palette I f x) :
    ∃ J, Seed I f p J ∧ ∃ K, Seed I f p K ∧ (J ∩ K).card ≤ 4*n+2 := by
  by_contra! h
  have c : Compatible I (Seed I f p) := ⟨fun _ j => j.sub,h⟩
  obtain ⟨B,_,q,closed⟩ := (start_default ok).close e c
  obtain ⟨v,w⟩ := solve_binary (S:=univ \ B) e big (fun x m =>
    closed.binary x (mem_sdiff.mp m).1 (mem_sdiff.mp m).2)
  obtain ⟨r,rh⟩ := closed.join w
  exact no ⟨Coloring.mk r (fun {x y} h => rh.2 x (mem_univ _) y (mem_univ _) h)⟩

end
end Erdos1032.Upper
