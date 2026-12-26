import GrekosDensityDefs

/-!
# Retaining rows with one common set of labels

There are at most `2 ^ G m` possible label sets. Keeping the largest
class costs at most one density step. New labels may then copy arbitrary
old labels from the common set, including repeated predecessors.
-/

namespace GrekosDensity

open Finset GrekosGroupOrders

private theorem common_labels {α : Type*} {m : ℕ}
    (U : Finset α) (M : α → Finset (Grid m)) :
    ∃ (W : Finset (Grid m)) (V : Finset α), V ⊆ U ∧ U.card ≤ 2 ^ G m * V.card ∧
      ∀ t ∈ V, M t = W := by
  classical
  let sizes (W : Finset (Grid m)) := #(U.filter fun t => M t = W)
  obtain ⟨W, _, hW⟩ := exists_max_image univ sizes univ_nonempty
  refine ⟨W, U.filter fun t => M t = W, filter_subset _ _, ?_, fun _ ht => (mem_filter.mp ht).2⟩
  have h : U.card = ∑ W, sizes W :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hs := sum_le_card_nsmul univ sizes (sizes W) hW
  rw [card_univ, Fintype.card_finset, card_grid, nsmul_eq_mul, Nat.cast_id] at hs
  exact h.trans_le hs

private theorem thin_density {m n j u v : ℕ}
    (hu : N m ^ n ≤ D m j * u) (hv : u ≤ 2 ^ G m * v) :
    N m ^ n ≤ D m (j+1) * v := by
  have hb : 2 ^ G m ≤ B m := Nat.pow_le_pow_right (by decide) (show G m ≤ 4 * G m by omega)
  rw [density_step]
  calc
    _ ≤ D m j * (2 ^ G m * v) := hu.trans (Nat.mul_le_mul_left _ hv)
    _ = 2 ^ G m * D m j * v := by rw [mul_left_comm, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hb (Nat.le_self_pow (by decide) _))

/-- Keep one common set of surviving labels. A single row then witnesses
all its offsets. Any choice of predecessors from this set can supply the
labels of its closed neighborhood if the expansion bound holds. -/
theorem thin {H : Type*} [AddCommGroup H] [DecidableEq H] {m n j : ℕ}
    {q : Quota} {pool : Finset H} {A : Set H} {S : Fin n → Finset H}
    (hm : 2 ≤ m) (f : Row H n → H) (u : Grid m → H)
    (act : Active pool A m S j q (fun t w => f t + u w)) :
    ∃ W : Finset (Grid m), W.Nonempty ∧
      (∃ y, ∀ w ∈ W, y + u w ∈ Sums A m ∧
        y + u w ∉ Sums (↑(guardSet pool S) : Set H) m) ∧
      ∀ τ : Grid m → Grid m, (∀ w ∈ neighbors W, τ w ∈ W) →
        gain m * W.card ≤ P m * (neighbors W).card →
        Active pool A m S (j+1) (enlarge m q) (fun t w => f t + u (τ w)) := by
  obtain ⟨z, U, M, hU, hu, hM, hvalid⟩ := act
  obtain ⟨W, V, hV, hv, hW⟩ := common_labels U M
  have hsize := thin_density hu hv
  have hG : 0 < G m := Nat.pow_pos (by omega)
  have hN : 0 < N m := lt_of_lt_of_le (by positivity) (reflection_capacity hm).2
  have hne : 0 < V.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos hN) hsize)
  obtain ⟨t₀, ht₀⟩ := card_pos.mp hne
  have hw := hM t₀ (hV ht₀)
  rw [hW t₀ ht₀] at hw
  refine ⟨W, hw.1, ⟨z + f t₀, ?_⟩, ?_⟩
  · intro w h
    rw [add_assoc]
    exact hvalid t₀ (hV ht₀) w (by rwa [hW t₀ ht₀])
  intro τ hτ hg
  refine ⟨z, V, fun _ => neighbors W, hV.trans hU, hsize, ?_, ?_⟩
  · intro t ht
    constructor
    · obtain ⟨w, h⟩ := hw.1
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, w, h, Or.inl rfl⟩⟩
    · change gain m * q.1 ≤ P m * q.2 * (neighbors W).card
      calc
        _ ≤ gain m * (q.2 * W.card) := Nat.mul_le_mul_left _ hw.2
        _ = q.2 * (gain m * W.card) := mul_left_comm _ _ _
        _ ≤ q.2 * (P m * (neighbors W).card) := Nat.mul_le_mul_left _ hg
        _ = _ := by rw [mul_left_comm, mul_assoc]
  · intro t ht w h
    exact hvalid t (hV ht) (τ w) (by rw [hW t ht]; exact hτ w h)

end GrekosDensity
