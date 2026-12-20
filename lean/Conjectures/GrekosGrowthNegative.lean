import Conjectures.GrekosGrowthReflect

/-! Adjoin a negative variable using a second reflection. The list
for that reflection has size at most the first list size times the
number of choices for the new variable. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums aeq mem_sums_diff)
open Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem Hyp.addNeg {T A : Set G} {m : ℕ} {pool : Finset G}
    (H : Hyp T A m pool) {c : G} (hc : Bad T A m c) {ι : Type*}
    (I : Finset ι) (f : ι → G) (h1 : ∀ i ∈ I, f i ∈ Sums (A \ {c}) m)
    (h2 : ∀ i ∈ I, f i + c ∈ Sums (A \ {c}) (m + 1)) (V : Finset G) (hV : ∀ v ∈ V, v ∈ A)
    {F : Set G} (hF : F.Finite)
    (size : m*I.card*V.card < pool.card) : ∃ z ∉ F, ∀ i ∈ I, ∀ v ∈ V, z + f i - v ∈ Sums A m := by
  obtain ⟨X, hX, hXn⟩ := H.base_avoid I f
  obtain ⟨n, hT, hn, hnot⟩ := hc.omit hX
  have key : ∀ i ∈ I, n - (c + c) - f i ∈ Sums A (m - 1) := by
    intro i hi
    obtain ⟨s, hs, hsA, hsum⟩ := hXn n hT hn i hi
    obtain ⟨r1, hr1c, hr1A, hr1s⟩ := h1 i hi
    obtain ⟨r2, hr2c, hr2A, hr2s⟩ := h2 i hi
    have hcount : 2 ≤ Multiset.count c s := by
      by_contra hlt
      apply hnot
      rcases (by omega : Multiset.count c s = 0 ∨ Multiset.count c s = 1) with h0 | h0
      · have hcs : c ∉ s := Multiset.count_eq_zero.1 h0
        have := mem_sums_diff (s := s + r1) (k := 2 * m + 1) (A := A) (c := c)
          (by rw [Multiset.card_add, hs, hr1c]; ring)
          (fun x hx => (Multiset.mem_add.1 hx).elim (hsA x) (fun h => (hr1A x h).1))
          (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hcs h)
            (fun h => (hr1A x h).2))
        rwa [Multiset.sum_add, hsum, hr1s, sub_add_cancel] at this
      · have hcs : c ∈ s := Multiset.count_pos.1 (by omega)
        have hce : c ∉ s.erase c := by
          rw [← Multiset.count_eq_zero, Multiset.count_erase_self]; omega
        have := mem_sums_diff (s := s.erase c + r2) (k := 2 * m + 1) (A := A) (c := c)
          (by rw [Multiset.card_add, Multiset.card_erase_of_mem hcs, hs, hr2c]; simp; ring)
          (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => hsA x (Multiset.mem_of_mem_erase h))
            (fun h => (hr2A x h).1))
          (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hce h)
            (fun h => (hr2A x h).2))
        have he := Multiset.sum_erase hcs
        rw [Multiset.sum_add, hr2s] at this
        rw [hsum] at he
        convert this using 1
        exact aeq he.symm (by abel)
    have hc1 : c ∈ s := Multiset.count_pos.1 (by omega)
    have hc2 : c ∈ s.erase c := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    refine ⟨(s.erase c).erase c, ?_, fun x hx => hsA x
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)), ?_⟩
    · rw [Multiset.card_erase_of_mem hc2, Multiset.card_erase_of_mem hc1, hs]; simp
    · have e1 := Multiset.sum_erase hc1
      have e2 := Multiset.sum_erase hc2
      rw [← e2, hsum] at e1
      exact aeq e1 (by abel)
  have key2 : ∀ p ∈ I ×ˢ V, n - (c + c) - f p.1 + p.2 ∈ Sums A m := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨s, hs, hsA, hsum⟩ := key p.1 hp1
    refine ⟨p.2 ::ₘ s, ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, hs]; have := H.hm; omega
    · intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hV _ hp2
      · exact hsA x hx
    · rw [Multiset.sum_cons, hsum]; abel
  obtain ⟨z, hz, hz'⟩ := H.reflect (I ×ˢ V) _ key2 (hF.image (fun x => x + (n - (c + c))))
    (by rw [Finset.card_product,← Nat.mul_assoc]; exact size)
  refine ⟨z - (n - (c + c)), fun hmem => hz ⟨_, hmem, by abel⟩, fun i hi v hv => ?_⟩
  have := hz' (i, v) (Finset.mem_product.2 ⟨hi, hv⟩)
  convert this using 1
  abel

end GrekosOrderGrowth.Uniform
