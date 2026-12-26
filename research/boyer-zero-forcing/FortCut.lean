import BoyerForts

/-!
# A cut with three neighbours across it

Maximize the number of crossing edges. Moving one vertex cannot increase
this number, so at least half of its neighbours lie on the other side.
-/

namespace Boyer
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def across (A B : Finset V) : ℕ :=
  ∑ v ∈ A, (G.neighborFinset v ∩ B).card

private theorem across_comm (A B : Finset V) : across G A B = across G B A := by
  have count (v : V) (S : Finset V) :
      (G.neighborFinset v ∩ S).card = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext w
    simp [and_comm]
  unfold across
  simp only [count]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by
    simp only [show G.Adj v w ↔ G.Adj w v from ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩]

private theorem three_across (hd : ∀ v, 5 ≤ G.degree v)
    (A : Finset V) (hmax : ∀ S : Finset V, across G S Sᶜ ≤ across G A Aᶜ)
    (v : V) (hv : v ∈ A) : 3 ≤ (G.neighborFinset v ∩ Aᶜ).card := by
  have h₁ : across G (A.erase v) Aᶜ + (G.neighborFinset v ∩ Aᶜ).card =
      across G A Aᶜ := sum_erase_add A (fun w => (G.neighborFinset w ∩ Aᶜ).card) hv
  have h₂ : across G (A.erase v) (A.erase v)ᶜ =
      across G (A.erase v) Aᶜ + (G.neighborFinset v ∩ A).card := by
    rw [compl_erase, across_comm G _ (insert v Aᶜ), across_comm G _ Aᶜ]
    have hnot : v ∉ Aᶜ := by simp [hv]
    have he : G.neighborFinset v ∩ A.erase v = G.neighborFinset v ∩ A := by
      rw [inter_erase]
      exact erase_eq_of_notMem fun h => G.notMem_neighborFinset_self v (mem_inter.mp h).1
    unfold across
    rw [sum_insert hnot, add_comm, he]
  have hsum := card_sdiff_add_card_inter (G.neighborFinset v) A
  rw [sdiff_eq_inter_compl, G.card_neighborFinset_eq_degree] at hsum
  have hmove := hmax (A.erase v)
  have hdeg := hd v
  omega

/-- Every finite simple graph of minimum degree at least five admits a cut
with at least three neighbours across it at every vertex. -/
theorem exists_cut (hd : ∀ v, 5 ≤ G.degree v) :
    ∃ A : Finset V, A.card ≤ Aᶜ.card ∧
      (∀ v ∈ A, 3 ≤ (G.neighborFinset v ∩ Aᶜ).card) ∧
      ∀ v ∈ Aᶜ, 3 ≤ (G.neighborFinset v ∩ A).card := by
  obtain ⟨S, _, hS⟩ := exists_max_image univ (fun A : Finset V => across G A Aᶜ) univ_nonempty
  have hm : ∃ A : Finset V, A.card ≤ Aᶜ.card ∧
      ∀ T : Finset V, across G T Tᶜ ≤ across G A Aᶜ := by
    rcases le_total S.card Sᶜ.card with h | h
    · exact ⟨S, h, fun T => hS T (mem_univ T)⟩
    · refine ⟨Sᶜ, by simpa using h, ?_⟩
      intro T
      rw [compl_compl, across_comm G Sᶜ]
      exact hS T (mem_univ T)
  obtain ⟨A, hcard, hmax⟩ := hm
  refine ⟨A, hcard, three_across G hd A hmax, ?_⟩
  have hc : ∀ T : Finset V, across G T Tᶜ ≤ across G Aᶜ Aᶜᶜ := by
    rw [compl_compl, across_comm G Aᶜ]
    exact hmax
  simpa only [compl_compl] using three_across G hd Aᶜ hc

end Boyer
