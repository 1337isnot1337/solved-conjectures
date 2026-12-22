import Conjectures.GrekosGrowthUniform

/-! Use the reflection argument of GrekosGroupOrders with a finite
supply of bad elements. One more than m times the list size suffices
to avoid all the chosen representations. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums aeq mem_sums_diff)
open Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem Hyp.reflect {T A : Set G} {m : ℕ} {pool : Finset G}
    (H : Hyp T A m pool) {ι : Type*} (I : Finset ι) (f : ι → G)
    (hf : ∀ i ∈ I, f i ∈ Sums A m) {F : Set G} (hF : F.Finite)
    (size : m*I.card < pool.card) :
    ∃ z ∉ F, ∀ i ∈ I, z - f i ∈ Sums A m := by
  choose! ρ hρ using hf
  have less : (I.biUnion fun i => (ρ i).toFinset).card < pool.card := by
    apply lt_of_le_of_lt _ size
    rw [Nat.mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun i hi =>
      (Multiset.toFinset_card_le _).trans (hρ i hi).1.le)
  obtain ⟨c, hc', hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  have hc := H.bad c hc'
  obtain ⟨X, hX, hXn⟩ := H.base_avoid I f
  obtain ⟨n, hT, hn, hnot⟩ := hc.omit (hX.union (hF.image (fun x => x + c)))
  refine ⟨n - c, fun hmem => hn (Or.inr ⟨n - c, hmem, by abel⟩), fun i hi => ?_⟩
  obtain ⟨hρc, hρA, hρs⟩ := hρ i hi
  obtain ⟨s, hs, hsA, hsum⟩ := hXn n hT (fun h => hn (Or.inl h)) i hi
  by_cases hcs : c ∈ s
  · refine ⟨s.erase c, ?_, fun x hx => hsA x (Multiset.mem_of_mem_erase hx), ?_⟩
    · rw [Multiset.card_erase_of_mem hcs, hs]; rfl
    · have := Multiset.sum_erase hcs
      rw [hsum] at this
      exact aeq this (by abel)
  · exfalso
    apply hnot
    have hcρ : ∀ x ∈ ρ i, x ≠ c := by
      rintro x hx rfl
      exact hcF (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Multiset.mem_toFinset.2 hx⟩))
    have := mem_sums_diff (s := s + ρ i) (k := 2 * m + 1) (A := A) (c := c)
      (by rw [Multiset.card_add, hs, hρc]; ring)
      (fun x hx => (Multiset.mem_add.1 hx).elim (hsA x) (hρA x))
      (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hcs h) (hcρ x))
    rwa [Multiset.sum_add, hsum, hρs, sub_add_cancel] at this

end GrekosOrderGrowth.Uniform
