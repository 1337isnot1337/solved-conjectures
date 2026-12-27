import SuffixEntropy
import SuffixSmallerClosed

/-!
# Extending a safe suffix using conditional losses

This refines Stars.suffix_bound from SuffixEntropy. The exact-size selection argument
applies inside any suffix. For a longer remainder we also apply the short initial set
estimate to the conditional loss from SuffixEntropy.
-/

namespace Stars.Smaller
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {H : Finset V → R} {N D B : R} {Ω U : Finset V}

/-- After fixing the complement of U, the loss on a coordinate set is its
free cost minus its conditional entropy. -/
private theorem conditional_block (h : Polymatroid H N) (sub : U ⊆ Ω) (g : ℕ)
    (hg : 0 < g) (hm : 3 * g + 2 ≤ U.card) (hd : D ≤ N) (hb : B ≤ D)
    (safe : Safe H Ω D U)
    (blocked : ∀ T ⊆ U, T.card = U.card - g → ¬ Safe H Ω B T) :
    ((g : R) + 1) * (N - B) + ((U.card : R) - 2 * g - 2) *
      min (N - D) (((N - B) - (N - D)) / g) ≤
      (Ω.card : R) * N - H Ω := by
  let O := Ω \ U
  let w (S : Finset V) := (S.card : R) * N - (H (O ∪ S) - H O)
  have total : w U ≤ (Ω.card : R) * N - H Ω := by
    have bound := h.bound (Ω \ U)
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at bound
    simp only [w, O, sdiff_union_of_subset sub]
    linarith only [bound]
  refine le_trans (closed_lower (U := U) (w := w) ⟨by simp [w], ?_, ?_⟩ hg hm
    (sub_nonneg.mpr hd) (sub_le_sub_left hb N) ?_ ?_) total
  · intro S T st _
    have grow := h.submod (O ∪ S) (T \ S)
    rw [union_assoc, union_sdiff_of_subset st] at grow
    have low := h.mono (empty_subset ((O ∪ S) ∩ (T \ S)))
    rw [h.zero] at low
    have bound := h.bound (T \ S)
    rw [card_sdiff_of_subset st, Nat.cast_sub (card_le_card st)] at bound
    unfold w
    linarith only [grow, low, bound]
  · intro S T P tp _ _ dis
    have left : O ∪ (S ∪ P) ⊆ (O ∪ (S ∪ T)) ∪ (O ∪ P) := by
      intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    have right : O ∪ T ⊆ (O ∪ (S ∪ T)) ∩ (O ∪ P) :=
      subset_inter (union_subset_union (Subset.refl _) subset_union_right)
        (union_subset_union (Subset.refl _) tp)
    have step := (add_le_add (h.mono left) (h.mono right)).trans (h.submod _ _)
    simp only [w, card_union_of_disjoint dis, card_union_of_disjoint (dis.mono_right tp),
      Nat.cast_add]
    linarith only [step]
  · intro x hx
    simp only [w, O, card_singleton, Nat.cast_one, one_mul, union_singleton]
    linarith only [safe x hx]
  · intro Y yu size
    have eq : (U \ Y).card = U.card - g := by rw [card_sdiff_of_subset yu, size]
    obtain ⟨x, hx⟩ := not_forall.mp (blocked (U \ Y) sdiff_subset eq)
    obtain ⟨mem, low⟩ := not_imp.mp hx
    obtain ⟨xu, xy⟩ := mem_sdiff.mp mem
    rw [sdiff_sdiff_eq_sdiff_union (yu.trans sub)] at low
    refine ⟨x, xu, xy, ?_⟩
    simp only [w, O, card_insert_of_notMem xy, Nat.cast_add, Nat.cast_one, union_insert]
    linarith only [not_lt.mp low]

/-- A blocked extension costs at least the stated rate in total loss. -/
theorem suffix_bound (h : Polymatroid H N) (sub : U ⊆ Ω) (g : ℕ)
    (hg : 0 < g) (hm : g < U.card) (hd : D ≤ N) (hb : B ≤ D)
    (safe : Safe H Ω D U)
    (blocked : ∀ T ⊆ U, T.card = U.card - g → ¬ Safe H Ω B T) :
    rate U.card g (N - D) (N - B) ≤ (Ω.card : R) * N - H Ω := by
  have base : (↑(min (g + 1) (U.card - g)) : R) * (N - B) ≤
      (Ω.card : R) * N - H Ω := by
    by_contra! large
    have pieces (P : Finset V) (pu : P ⊆ U) (size : P.card = min (U.card - (U.card - g) + 1)
        (U.card - g)) : ∃ T ⊆ P, T.Nonempty ∧ Safe H Ω B T := by
      apply safe_piece h (pu.trans sub)
      rw [size, Nat.sub_sub_self hm.le]
      linarith only [large]
    obtain ⟨T, tu, size, good⟩ := select_exact U (U.card - g) (Nat.sub_le _ _)
      (Safe H Ω B) (by simp [Safe]) (safe_union h) pieces
    exact blocked T tu size good
  rw [rate]
  split
  · exact conditional_block h sub g hg (by omega) hd hb safe blocked
  · exact base

/-- Small total loss guarantees a smaller suffix safe at the next threshold. -/
theorem suffix_step (h : Polymatroid H N) (sub : U ⊆ Ω) (g : ℕ)
    (hg : 0 < g) (hm : g < U.card) (hd : D ≤ N) (hb : B ≤ D)
    (safe : Safe H Ω D U)
    (large : (Ω.card : R) * N - rate U.card g (N - D) (N - B) < H Ω) :
    ∃ T ⊆ U, T.card = U.card - g ∧ Safe H Ω B T := by
  by_contra fail
  have bound := suffix_bound h sub g hg hm hd hb safe
    (fun T tu size good => fail ⟨T, tu, size, good⟩)
  exact (sub_lt_comm.mp large).not_ge bound

end Stars.Smaller
