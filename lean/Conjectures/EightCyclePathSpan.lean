import Conjectures.EightCyclePathLayer
import Conjectures.EightCycleDarts

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {F : X → X → X → Prop}

def span (G : SimpleGraph X) (S : Finset X) (F : X → X → X → Prop) : SimpleGraph X where
  Adj u v := G.Adj u v ∧ ((∃ x ∈ S, F x u v) ∨ ∃ x ∈ S, F x v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Realizes (H : SimpleGraph X) (S : Finset X) (F : X → X → X → Prop) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃u v⦄, F x u v → H.Adj u v

theorem span_realizes (h : Realizes G S F) : Realizes (span G S F) S F :=
  fun x hx _ _ f => ⟨h hx f,.inl ⟨x,hx,f⟩⟩

def Linked (H : SimpleGraph X) (S : Finset X) (F : X → X → X → Prop) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b c d⦄, F x a b → F y c d → Joins H 8 a b c d

theorem span_ordinary (h : Linked (span G S F) S F) : Ordinary (span G S F) := by
  intro a b c d ab cd _
  rcases ab.2 with ⟨x,hx,fx⟩|⟨x,hx,fx⟩ <;> rcases cd.2 with ⟨y,hy,fy⟩|⟨y,hy,fy⟩
  · exact h hx hy fx fy
  · exact (h hx hy fx fy).right
  · exact (h hx hy fx fy).left
  · exact (h hx hy fx fy).left.right

theorem prize_span [Fintype X] (actual : Realizes G S F)
    (centers : ∀ x ∈ S, ∃ y, F x x y)
    (route : ∀ H : SimpleGraph X, Realizes H S F → Linked H S F) :
    Prize G ((S.card:ℝ)/2) := by
  let H := span G S F
  have h : Realizes H S F := span_realizes actual
  refine ⟨H,fun _ _ e => e.1,span_ordinary (route H h),?_⟩
  have sub : S ⊆ (darts H).image Prod.fst := by
    intro x hx
    obtain ⟨y,he⟩ := centers x hx
    exact mem_image.mpr ⟨(x,y),mem_darts.mpr (h hx he),rfl⟩
  have le : S.card ≤ (darts H).card := (card_le_card sub).trans card_image_le
  rw [count_darts] at le
  have pr : (S.card:ℝ) ≤ 2 * (H.edgeFinset.card:ℝ) := by exact_mod_cast le
  linarith

end Path
end
end EightCycle
