import StarBeyondDefs

/-!
# Two missing edges bound the number of cliques

Every clique omits a point of a fixed missing edge. For each possible
omitted point, use a missing edge avoiding it to force a second omission.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V T : Finset A}
    {k r s : ℕ}

/-- Split a family of cliques according to an omitted point of a missing edge.
A clique may be counted several times. -/
private theorem count_by_omission {n : ℕ} (ht : T ∈ missingInside H V s)
    (cl : ∀ F ∈ E, powersetCard s F ⊆ H)
    (bound : ∀ x ∈ T, (E.filter fun F => x ∉ F).card ≤ n) :
    E.card ≤ s * n := by
  obtain ⟨hT, absent⟩ := mem_sdiff.mp ht
  have size := (mem_powersetCard.mp hT).2
  calc
    E.card ≤ (T.biUnion fun x => E.filter fun F => x ∉ F).card := by
      apply card_le_card
      intro F hF
      have notSub : ¬ T ⊆ F := fun h => absent (cl F hF (mem_powersetCard.mpr ⟨h, size⟩))
      obtain ⟨x, hx, out⟩ := not_subset.mp notSub
      exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hF, out⟩⟩
    _ ≤ ∑ x ∈ T, (E.filter fun F => x ∉ F).card := card_biUnion_le
    _ ≤ ∑ _x ∈ T, n := sum_le_sum bound
    _ = s * n := by simp [size]

/-- The two omitted points leave only k−1 available vertices. The numerical
hypothesis makes the resulting upper bound strictly smaller than k choose r. -/
theorem double_hit_bound (sv : V.card = k+1) (fit : r < k)
    (room : s^2 * (k+1-r-1) < k)
    (miss : ∀ x ∈ V, ∃ T ∈ missingInside H V s, x ∉ T)
    (inV : ∀ F ∈ E, F ⊆ V ∧ F.card = r ∧ powersetCard s F ⊆ H) :
    E.card < k.choose r := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨T, ht, _⟩ := miss v hv
  calc
    E.card ≤ s^2 * (k-1).choose r := by
      rw [pow_two, mul_assoc]
      refine count_by_omission ht (fun F hF => (inV F hF).2.2) ?_
      intro x hx
      have xv := (mem_powersetCard.mp (mem_sdiff.mp ht).1).1 hx
      obtain ⟨U, hu, out⟩ := miss x xv
      refine count_by_omission hu (fun F hF => (inV F (mem_filter.mp hF).1).2.2) ?_
      intro y hy
      have yv := (mem_powersetCard.mp (mem_sdiff.mp hu).1).1 hy
      have ne : y ≠ x := fun h => out (h ▸ hy)
      have size : ((V.erase x).erase y).card = k-1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ne, yv⟩), card_erase_of_mem xv, sv]
        omega
      rw [← size, ← card_powersetCard]
      apply card_le_card
      intro F hF
      obtain ⟨hxF, ny⟩ := mem_filter.mp hF
      obtain ⟨hE, nx⟩ := mem_filter.mp hxF
      obtain ⟨sub, hsize, _⟩ := inV F hE
      refine mem_powersetCard.mpr ⟨?_, hsize⟩
      intro z hz
      exact mem_erase.mpr ⟨fun h => ny (h ▸ hz), mem_erase.mpr ⟨fun h => nx (h ▸ hz), sub hz⟩⟩
    _ < k.choose r := by
      have step := Nat.choose_mul_succ_eq (k-1) r
      rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at step
      rw [show k+1-r-1 = k-r by omega] at room
      apply Nat.lt_of_mul_lt_mul_right (a := k)
      calc
        s^2 * (k-1).choose r * k = s^2 * (k-r) * k.choose r := by
          rw [mul_assoc, step]
          ac_rfl
        _ < k * k.choose r := Nat.mul_lt_mul_of_pos_right room (Nat.choose_pos fit.le)
        _ = k.choose r * k := mul_comm _ _

end Stars
