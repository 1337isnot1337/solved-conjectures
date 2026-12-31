import HookGrid

/-!
# Removing one hook of length one

For any subset of the variables, the degrees up to the cutoff which
that subset cannot make occupy no more places than the omitted variables.
Keep the variables indexed, since equal hook lengths can occur.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

def Cover {ι : Type} [Fintype ι] (w : ι → ℕ) (k : ℕ) :=
  ∀ G : Finset ℕ, Closed G → (∀ g ∈ G, g ≤ k) →
    G.card ≤ (univ.filter fun i => w i ∈ G).card

private theorem filtered (w : List ℕ) (G : Finset ℕ) :
    ((w.filter fun h => h ∈ G).length) = (univ.filter fun i => w.get i ∈ G).card := by
  induction w with
  | nil => simp
  | cons x t ih =>
    simp only [card_filter,List.length_cons] at ih ⊢
    rw [Fin.sum_univ_succ]
    by_cases b : x ∈ G <;> simp [b] at ih ⊢ <;> omega

theorem remove_hook {a : Shape} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (u : Unequal a) (seven : 7 ≤ a.sum) :
    ∃ w : List ℕ, (hooks a).Perm (1::w) ∧ (∀ i, w.get i ≠ 0) ∧ Cover w.get (a.sum/2) := by
  have small : Closed {1} := by
    constructor
    · decide
    simp only [mem_singleton]
    omega
  have existsOne := strict shape pos u small (singleton_nonempty 1)
    seven (by simp; omega)
  have l : 1 ∈ hooks a := by
    by_contra h
    have eq : tally {1} a = 0 := by
      simp [tally,List.filter_eq_nil_iff]
      exact fun x hx he => h (he ▸ hx)
    omega
  let w := (hooks a).erase 1
  have e : (hooks a).Perm (1::w) := List.perm_cons_erase l
  refine ⟨w,e,?_,?_⟩
  · intro i
    exact (hooks_pos a _ (e.mem_iff.mpr (List.mem_cons_of_mem _ (List.get_mem w i)))).ne'
  intro G sem low
  rcases G.eq_empty_or_nonempty with rfl|ne
  · simp
  have h := strict shape pos u sem ne seven (fun g m => by have := low g m; omega)
  have eq := (e.filter (fun g => decide (g ∈ G))).length_eq
  rw [← filtered]
  unfold tally at h
  obtain ⟨x,hx⟩ := ne
  have h1 := contains_one sem hx
  simp [h1] at eq
  omega

end HookAudit.Gaps
