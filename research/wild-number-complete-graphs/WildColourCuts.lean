import WildThreePartition
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Option

/-!
# The wild number expressed using cuts of the original graph

A set of unordered pairs works if, for every colour, each nontrivial
cut is crossed by a pair of that colour or by a chosen pair.
-/

namespace WildFour
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V]

def WildCuts (col : V → V → C) (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧
  ∀ c : C, ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
    ∃ x ∈ S, ∃ y ∈ Sᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E

def HasWildNumber (col : V → V → C) (n : ℕ) : Prop :=
  (∃ E : Finset (Finset V), E.card = n ∧ WildCuts col E) ∧
  (∀ E : Finset (Finset V), WildCuts col E → n ≤ E.card)

theorem Factorization.FullWinning14.colourCuts {F : Factorization V C}
    (w : F.FullWinning14) :
    ∃ E : Finset (Finset V), E.card = 14 ∧ WildCuts F.colour E := by
  obtain ⟨E,sz,edges,win⟩ := w
  refine ⟨E,sz,edges,?_⟩
  intro c S left right
  obtain ⟨x,hx,y,hy,h⟩ := win c S left right
  exact ⟨x,hx,y,hy,h.imp_left (fun (e : F.mate c x = y) => e ▸ F.mate_colour c x)⟩

/-- Delete the auxiliary root. Each selected edge omits the root,
so pulling back the edges preserves both their size and their number. -/
theorem Factorization.Winning14.colourCuts {F : Factorization (Option V) C}
    {col : V → V → C} (w : F.Winning14 none)
    (same : ∀ x y, F.colour (some x) (some y) = col x y) :
    ∃ E : Finset (Finset V), E.card = 14 ∧ WildCuts col E := by
  obtain ⟨E,sz,edges,win⟩ := w
  have back (e) (he : e ∈ E) : (eraseNone e).image some = e := by
    rw [image_some_eraseNone, erase_eq_of_notMem (edges _ he).2]
  refine ⟨E.image eraseNone,?_,?_,?_⟩
  · rw [← sz]
    apply card_image_iff.mpr
    intro e he q hq eq
    exact (back _ he).symm.trans ((congrArg (Finset.image some) eq).trans (back _ hq))
  · intro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact (card_eraseNone_of_notMem (edges _ hq).2).trans (edges _ hq).1
  intro c S left right
  have out (x : V) (hx : x ∈ Sᶜ) : some x ∈ univ.erase none \ S.image some := by
    simpa using mem_compl.mp hx
  obtain ⟨y,hy⟩ := right
  obtain ⟨u,hu,v,hv,h⟩ := win c (S.image some) (by simp) (left.image some) ⟨_,out _ hy⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  cases v with
  | none => simp at hv
  | some b =>
    refine ⟨a,ha,b,by simpa using hv,?_⟩
    rcases h with hit | wild
    · exact .inl ((same a b).symm.trans (hit ▸ F.mate_colour c _))
    exact .inr (mem_image.mpr ⟨_,wild,by ext x; simp⟩)

end WildFour
