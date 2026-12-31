import HookAdvanceStrict
import HookEarly

/-! # The sharp uniform interval from the major-index distribution -/

namespace HookAudit
open Finset Gaps Forms Cells Sporadic Formula Rows

def cutoff (n : ℕ) := if n%2 = 0 then n-4 else n-3

private theorem count_weights (w : List ℕ) (G : Finset ℕ) :
    (w.filter fun h => h ∈ G).length = (univ.filter fun i => w.get i ∈ G).card := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [card_filter,List.length_cons] at ih ⊢
    rw [Fin.sum_univ_succ]
    by_cases h : x ∈ G <;> simp [h] at ih ⊢ <;> omega

theorem early_of_gaps {a : Shape} {k : ℕ} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (u : Unequal a) (seven : 7 ≤ a.sum)
    (low : k ≤ a.sum)
    (test : ∀ G, Closed G → G.Nonempty → (∀ i ∈ G, i ≤ k) → G.card < tally G a) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ k →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  obtain ⟨w,e,hw,_⟩ := remove_hook shape pos u seven
  have c : Cover w.get k := by
    intro G sem low
    rcases G.eq_empty_or_nonempty with rfl|ne
    · simp
    have h := test G sem ne low
    have eq := (e.filter (fun g => decide (g ∈ G))).length_eq
    rw [← count_weights]
    unfold tally at h
    obtain ⟨x,hx⟩ := ne
    simp [contains_one sem hx] at eq
    omega
  obtain ⟨fs,s⟩ := build c
  have eq := (normalized (decreasing shape)).2
  rw [factors_perm e,factors] at eq
  have agree := through_cutoff hw low eq s
  refine ⟨(Forms.first shape).1,(Forms.first shape).2,?_⟩
  intro j lo hi
  have h := nonnegative hw (Ideal.ofList fs) j
  rw [← agree j hi,diff,ite_eq_left lo] at h
  rw [original shape,add_comm (shift a),add_comm (shift a)]
  exact sub_nonneg.mp h

theorem early_sharp {a : Shape} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (u : Unequal a) (seven : 7 ≤ a.sum) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ cutoff a.sum →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  apply early_of_gaps shape pos u seven (by unfold cutoff; split <;> omega)
  intro G sem ne low
  apply sharp_strict shape pos u sem ne seven
  intro j hj
  have := low j hj
  unfold cutoff at this
  split at this <;> omega

end HookAudit
