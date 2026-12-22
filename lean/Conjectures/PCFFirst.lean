import Conjectures.PCFFirstDefs

/-! The first simultaneous trial. At each vertex the proposed color
survives exactly when its whole neighborhood avoids that color. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq C]

def proposers (f : V → Option C) (S : Finset V) := S.filter fun x => f x ≠ none

def used (A : Finset C) (f : V → Option C) (S : Finset V) :=
  A.filter fun c => ∃ y ∈ S, f y = some c

def slack (A : Finset C) (f : V → Option C) (S : Finset V) :=
  ((proposers f S).card:ℝ) - (used A f S).card

def keep (N : V → Finset V) (f : V → Option C) (x : V) :=
  if ∀ y ∈ N x, f y ≠ f x then f x else none

def fiber (f : V → Option C) (S : Finset V) (c : C) := S.filter fun y => f y = some c

variable {N : V → Finset V} {A : V → Finset C} {f : V → Option C}
  {S : Finset V} {c : C} {x : V} {L : Finset C}

theorem keep_some : keep N f x = some c ↔ f x = some c ∧ ∀ y ∈ N x, f y ≠ some c := by
  unfold keep
  split
  · next h =>
    exact ⟨fun e => ⟨e,e ▸ h⟩,And.left⟩
  · next h =>
    exact iff_of_false (by simp) fun ⟨e,g⟩ => h (e.symm ▸ g)

theorem keep_proper (valid : ∀ x c, f x = some c → c ∈ A x) :
    Proper N A (keep N f) := by
  refine ⟨fun x c hc => valid x c (keep_some.mp hc).1, ?_⟩
  intro x y c hy hx h
  exact (keep_some.mp hx).2 y hy (keep_some.mp h).1

theorem proposers_keep (N : V → Finset V) (f : V → Option C) (S : Finset V) :
    proposers (keep N f) S ⊆ proposers f S := by
  intro x hx
  obtain ⟨hs,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs, fun e => hp (by simp [keep,e])⟩

theorem used_card_le (L : Finset C) (f : V → Option C) (S : Finset V) :
    (used L f S).card ≤ (proposers f S).card := by
  apply le_trans _ (card_image_le (s := proposers f S) (f := f))
  refine card_le_card_of_injOn some ?_ (fun _ _ _ _ h => Option.some.inj h)
  intro c hc
  obtain ⟨y,hy,e⟩ := (mem_filter.mp hc).2
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by simp [e]⟩,e⟩

theorem slack_nonneg (L : Finset C) (f : V → Option C) (S : Finset V) :
    0 ≤ slack L f S := sub_nonneg.mpr (by exact_mod_cast used_card_le L f S)

theorem mem_used : c ∈ used L f S ↔ c ∈ L ∧ (fiber f S c).Nonempty := by
  simp [used,fiber,Finset.Nonempty]

variable [Fintype C]

theorem sum_fiber (f : V → Option C) (S : Finset V) :
    ∑ c, (fiber f S c).card = (proposers f S).card := by
  have h := sum_card_fiberwise_eq_card_filter S (univ.image (@some C)) f
  rw [sum_image (fun _ _ _ _ e => Option.some.inj e)] at h
  refine h.trans (congrArg card ?_)
  ext x
  cases e : f x <;> simp [proposers,e]

theorem slack_sum (L : Finset C) (f : V → Option C) (S : Finset V) :
    slack L f S = ∑ c, (((fiber f S c).card:ℝ) -
      if c ∈ used L f S then 1 else 0) := by
  rw [sum_sub_distrib,← Nat.cast_sum,sum_fiber,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [slack]

end
end PCF
