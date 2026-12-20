import Conjectures.PCFSlack

/-! Any kept color outside the central list contributes its full
multiplicity to slack. Inside the list one copy is charged for use. -/

namespace PCF.FirstLaw
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {S : Finset V}
  {f g : V → Option C} {L : V → Finset C} {B : Finset C}

def lost (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (B : Finset C) (x : V) := outside N A S f x \ B

theorem lost_card (N : V → Finset V) (A : V → Finset C) (S : Finset V)
    (f : V → Option C) (B : Finset C) (x : V) :
    ((A x \ B).card:ℝ) - (proposers f (N x \ S)).card ≤ (lost N A S f B x).card := by
  have h : A x \ B ⊆ lost N A S f B x ∪ used (A x) f (N x \ S) := by
    intro c hc
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
    by_cases hh : c ∈ used (A x) f (N x \ S)
    · exact mem_union_right _ hh
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,hh⟩,hb⟩)
  rw [sub_le_iff_le_add]
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (used_card_le (A x) f (N x \ S)) _))

variable [Fintype C]

theorem score_slack {R : C → Finset (Finset V)} {p : V → Option C}
    (hit : ∀ c, fiber g S c ∈ R c →
      (c ∉ B ∧ 1 ≤ (fiber p S c).card) ∨ 2 ≤ (fiber p S c).card) :
    score R S g ≤ slack B p S := by
  rw [score_sum,slack_sum]
  apply sum_le_sum
  intro c _
  by_cases hu : c ∈ used B p S
  · rw [ite_eq_left hu]
    obtain ⟨hb,hn⟩ := mem_used.mp hu
    split
    · next h =>
      have ht := (hit c h).resolve_left (fun hh => hh.1 hb)
      have hl : (2:ℝ) ≤ (fiber p S c).card := by exact_mod_cast ht
      linarith
    · exact sub_nonneg.mpr (by exact_mod_cast card_pos.mpr hn)
  · simp only [hu,ite_false,sub_zero]
    split
    · next h =>
      have ht : 1 ≤ (fiber p S c).card := (hit c h).elim And.right
        fun hh => le_trans (by decide) hh
      exact_mod_cast ht
    · positivity

theorem score_lost (simple : Simple N) (h : ∀ i, i ∉ S → g i = f i)
    (B : Finset C) (A : V → Finset C) :
    score (one S (lost N A S f B)) S g ≤ slack B (keep N g) S := by
  apply score_slack
  intro c hc
  obtain ⟨i,hi,he,hl⟩ := one_kept simple h (fun _ _ => sdiff_subset) hc
  exact Or.inl ⟨(mem_sdiff.mp hl).2,card_pos.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,he⟩⟩⟩

end
end PCF.FirstLaw
