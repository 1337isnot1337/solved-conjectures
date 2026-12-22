import Conjectures.PCFFirstMean

/-! Hold the outside proposals fixed and count the candidate lists for
the vertices in S. Every listed color avoids all outside conflicts. -/

namespace PCF.FirstLaw
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {S : Finset V}
  {f g : V → Option C} {c : C} {x : V}

def outside (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (x : V) :=
  A x \ used (A x) f (N x \ S)

theorem outside_card (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (x : V) :
    ((A x).card:ℝ) - (proposers f (N x \ S)).card ≤ (outside N A S f x).card := by
  have h := used_card_le (A x) f (N x \ S)
  have h' : used (A x) f (N x \ S) ⊆ A x := filter_subset _ _
  unfold outside
  rw [card_sdiff_of_subset h',Nat.cast_sub (card_le_card h')]
  exact sub_le_sub_left (by exact_mod_cast h) _

theorem outside_keep (h : ∀ i, i ∉ S → g i = f i)
    (hc : c ∈ outside N A S f x) (hx : g x = some c)
    (hn : ∀ i ∈ fiber g S c, i ∉ N x) : keep N g x = some c := by
  refine keep_some.mpr ⟨hx,fun i hi e => ?_⟩
  by_cases hs : i ∈ S
  · exact hn i (mem_filter.mpr ⟨hs,e⟩) hi
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
    exact hb (mem_filter.mpr ⟨ha,i,mem_sdiff.mpr ⟨hi,hs⟩,(h i hs).symm.trans e⟩)

def one (S : Finset V) (L : V → Finset C) (c : C) :=
  (S.filter fun i => c ∈ L i).image fun i => ({i} : Finset V)

variable {L : V → Finset C}

theorem mem_one {T : Finset V} :
    T ∈ one S L c ↔ ∃ i ∈ S, c ∈ L i ∧ T = {i} := by
  simp [one, and_assoc,eq_comm]

theorem one_good (incl : ∀ i ∈ S, L i ⊆ A i) (c : C) (T : Finset V)
    (h : T ∈ one S L c) :
    T ⊆ S ∧ T.card = 1 ∧ ∀ i ∈ T, c ∈ A i := by
  obtain ⟨i,hi,he,rfl⟩ := mem_one.mp h
  simp [hi,incl i hi he]

theorem one_kept (simple : Simple N) (h : ∀ i, i ∉ S → g i = f i)
    (incl : ∀ i ∈ S, L i ⊆ outside N A S f i)
    (hc : fiber g S c ∈ one S L c) :
    ∃ i ∈ singles (keep N g) S, keep N g i = some c ∧ c ∈ L i := by
  obtain ⟨i,hi,hl,he⟩ := mem_one.mp hc
  have hgi : g i = some c := (mem_filter.mp
    (show i ∈ fiber g S c by rw [he]; simp)).2
  have hki := outside_keep h (incl i hi hl) hgi
    (by rw [he]; simpa using simple.loopless i)
  refine ⟨i,mem_filter.mpr ⟨hi,by simp [hki],?_⟩,hki,hl⟩
  intro j hj eq
  have hj' : j ∈ fiber g S c := mem_filter.mpr ⟨hj,(keep_some.mp (eq.trans hki)).1⟩
  exact mem_singleton.mp (he ▸ hj')

variable [Fintype C]

theorem one_card (S : Finset V) (L : V → Finset C) :
    ∑ c, ((one S L c).card:ℝ) = ∑ i ∈ S, ((L i).card:ℝ) := by
  have he (c : C) : ((one S L c).card:ℝ) = ∑ i ∈ S, if c ∈ L i then (1:ℝ) else 0 := by
    unfold one
    rw [card_image_of_injective _ (by intro i j e; simpa using e),← sum_filter]
    simp
  simp only [he]
  rw [sum_comm]
  simp

theorem score_singles (simple : Simple N) (h : ∀ i, i ∉ S → g i = f i)
    (incl : ∀ i ∈ S, L i ⊆ outside N A S f i) :
    score (one S L) S g ≤ (singles (keep N g) S).card := by
  unfold score
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (s := singles (keep N g) S) (f := keep N g))
  refine card_le_card_of_injOn some ?_ (fun _ _ _ _ e => Option.some.inj e)
  intro c hc
  obtain ⟨i,hi,he,_⟩ := one_kept simple h incl (mem_filter.mp hc).2
  exact mem_image.mpr ⟨i,hi,he⟩

end
end PCF.FirstLaw
