import Conjectures.PostageWide
import Conjectures.PostageGeneric

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

def Selection (s : Finset (Finset T)) (pick : Finset T → T) :=
  ∀ a ∈ s, pick a ∈ a

def adjust (s : Finset (Finset T)) (pick : Finset T → T) (c : ℤ) (f : T → ℤ) (v : T) :=
  f v + ∑ a ∈ s, if pick a = v then c - ∑ w ∈ a, f w else 0

theorem selection (hp : Pattern h s) (L : Finset T) :
    ∃ pick, Selection s pick ∧ ∀ a ∈ s, pick a ∈ L → a ⊆ L := by
  obtain ⟨u,_⟩ := hp.some
  have hh (a : Finset T) : ∃ v, a ∈ s → v ∈ a ∧ (v ∈ L → a ⊆ L) := by
    by_cases ha : a ∈ s
    · by_cases hl : a ⊆ L
      · obtain ⟨v,hv⟩ := hp.present a ha
        exact ⟨v,fun _ => ⟨hv,fun _ => hl⟩⟩
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hl
      exact ⟨v,fun _ => ⟨hv,fun x => (hv' x).elim⟩⟩
    exact ⟨u,fun h => (ha h).elim⟩
  choose g hg using hh
  exact ⟨g,fun a ha => (hg _ ha).1,fun a ha => (hg _ ha).2⟩

theorem adjust_eq (hp : Pattern h s) {pick : Finset T → T} (hs : Selection s pick)
    (c : ℤ) (f : T → ℤ) (ha : a ∈ s) : ∑ v ∈ a, adjust s pick c f v = c := by
  rw [show (∑ v ∈ a, adjust s pick c f v) = (∑ v ∈ a, f v) +
      ∑ v ∈ a, ∑ b ∈ s, if pick b = v then c - ∑ w ∈ b, f w else 0 by
      simp only [adjust,sum_add_distrib],sum_comm (s:=a) (t:=s),sum_eq_single_of_mem a ha]
  · simp [hs _ ha]
  intro b hb hne
  have hn : pick b ∉ a := fun h => hne (hp.unique hb ha (hs _ hb) h)
  simp [hn]

theorem extend_const (hp : Pattern h s) (hm : 3 ≤ s.card)
    {L : Finset T} (hc : L.card = h) (f : T → ℤ) :
    ∃ (c : ℤ) (g : T → ℤ), (∀ a ∈ s, ∑ v ∈ a, g v = c) ∧ ∀ v ∈ L, g v = f v := by
  obtain ⟨c,hc⟩ := hp.constant hm hc f
  obtain ⟨pick,hs,hp'⟩ := selection hp L
  refine ⟨c,adjust s pick c f,fun a ha => adjust_eq hp hs _ _ ha,?_⟩
  intro v hv
  unfold adjust
  rw [add_eq_left]
  apply sum_eq_zero
  intro a ha
  split
  · rename_i he
    exact sub_eq_zero.mpr (hc a ha (hp' a ha (he.symm ▸ hv))).symm
  rfl

end
end Postage.Joint
