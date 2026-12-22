import Conjectures.EightCyclePathFour
import Conjectures.EightCyclePathSix
import Conjectures.EightCyclePathOne

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

theorem linked_of_pairs {F : X → X → X → Prop}
    (hit : ∀ x ∈ S, ∃ y, Enclosed H (F x) (F y))
    (pair : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → ∀ ⦃a b c d⦄,
      F x a b → F y c d → ¬ F y a b → ¬ F x c d → Joins H 8 a b c d) :
    Linked H S F := by
  intro x hx y hy a b c d p q
  by_cases first : F y a b
  · obtain ⟨_,h⟩ := hit y hy
    exact h.join (.inl first) (.inl q)
  by_cases last : F x c d
  · obtain ⟨_,h⟩ := hit x hx
    exact h.join (.inl p) (.inl last)
  exact pair hx hy (fun e => first (e ▸ p)) p q first last

def Constant (L : X → X) (S : Finset X) := ∀ x ∈ S, ∀ y ∈ S, L x = L y

theorem nonconstant {F : X → X} (h : ¬ Constant F S) {x} (_hx : x ∈ S) :
    ∃ y ∈ S, F x ≠ F y := by
  by_contra! all
  exact h (fun i hi j hj => (all i hi).symm.trans (all j hj))

theorem Layer.common [Fintype X] (h : Layer G A B S L R)
    (left : Constant L S) (right : Constant R S) :
    Prize G ((S.card:ℝ)/2) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simpa using prize_zero G
  by_cases small : S.card ≤ 1
  · exact (prize_edge (h.arms x hx).1).mono (by
      have : (S.card:ℝ) ≤ 1 := by exact_mod_cast small
      linarith)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
  refine prize_span h.spokes (fun z _ => ⟨L z,.inl ⟨rfl,rfl⟩⟩) ?_
  intro H real
  apply linked_of_pairs
  · intro u hu
    by_cases e : u = i
    · subst u
      exact ⟨j,h.four real hi hj ne (left i hi j hj) (right i hi j hj)⟩
    exact ⟨i,h.four real hu hi e (left u hu i hi) (right u hu i hi)⟩
  intro u hu v hv uv a b c d p q _ _
  exact (h.four real hu hv uv (left u hu v hv) (right u hu v hv)).join (.inl p) (.inr q)

theorem Layer.shared [Fintype X] (h : Layer G A B S L R)
    (left : Constant L S) (hw : Tip G A S R w) :
    Prize G ((S.card:ℝ)/2) := by
  by_cases right : Constant R S
  · exact h.common left right
  refine prize_span (h.tails hw) (fun x _ => ⟨L x,.inl (.inl ⟨rfl,rfl⟩)⟩) ?_
  intro H real
  apply linked_of_pairs
  · intro u hu
    obtain ⟨v,hv,ne⟩ := nonconstant right hu
    exact ⟨v,h.six hw real hu hv (ne ∘ congrArg R) (left u hu v hv) ne⟩
  intro u hu v hv uv a b c d p q e f
  by_cases eq : R u = R v
  · have p' : spoke L R u a b := p.resolve_right fun z =>
      e (.inr ⟨z.1,z.2.trans eq⟩)
    have q' : spoke L R v c d := q.resolve_right fun z =>
      f (.inr ⟨z.1,z.2.trans eq.symm⟩)
    exact (h.four real.tail_spoke hu hv uv (left u hu v hv) eq).join (.inl p') (.inr q')
  exact (h.six hw real hu hv uv (left u hu v hv) eq).join (.inl p) (.inr q)

end Path
end
end EightCycle
