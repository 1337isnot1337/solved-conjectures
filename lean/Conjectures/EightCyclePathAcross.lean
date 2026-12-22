import Conjectures.EightCyclePathPair
import Conjectures.EightCyclePathEight

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

theorem full_left {i j : X} (eq : L i = L j) (p : full L R a w i u v)
    (n : ¬full L R a w j u v) : tail L R w i u v :=
  p.resolve_left fun e => n (.inl ⟨e.1,e.2.trans eq⟩)

theorem full_right {i j : X} (eq : R i = R j) (p : full L R a w i u v)
    (n : ¬full L R a w j u v) : tail R L a i u v :=
  full_left eq (full_rev p) (fun h => n (full_rev h))

theorem Layer.across [Fintype X] (h : Layer G A B S L R)
    (ha : Tip G A S L a) (hw : Tip G A S R w) (ne : a ≠ w)
    (away : ∀ x ∈ S, ∃ y ∈ S, L x ≠ L y ∧ R x ≠ R y) :
    Prize G ((S.card:ℝ)/2) := by
  refine prize_span (h.paths ha hw) (fun x _ => ⟨L x,.inr (.inl (.inl ⟨rfl,rfl⟩))⟩) ?_
  intro H real
  apply linked_of_pairs
  · intro x hx
    obtain ⟨y,hy,hl,hr⟩ := away _ hx
    exact ⟨y,h.eight ha hw ne real hx hy (hl ∘ congrArg L) hl hr⟩
  intro x hx y hy xy i j z t p q e f
  by_cases l : L x = L y
  · have s := full_left l p e
    have u := full_left l.symm q f
    by_cases r : R x = R y
    · have s' : spoke L R x i j := s.resolve_right fun g =>
        e (.inr (.inr ⟨g.1,g.2.trans r⟩))
      have u' : spoke L R y z t := u.resolve_right fun g =>
        f (.inr (.inr ⟨g.1,g.2.trans r.symm⟩))
      exact (h.four real.full_tail.tail_spoke hx hy xy l r).join (.inl s') (.inr u')
    exact (h.six hw real.full_tail hx hy xy l r).join (.inl s) (.inr u)
  by_cases r : R x = R y
  · exact (h.rev.six ha real.full_rev_tail hx hy xy r l).join
      (.inl (full_right r p e)) (.inr (full_right r.symm q f))
  exact (h.eight ha hw ne real hx hy xy l r).join (.inl p) (.inr q)

end Path
end
end EightCycle
