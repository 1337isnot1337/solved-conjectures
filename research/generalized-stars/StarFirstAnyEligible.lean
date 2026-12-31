import StarFirstAnyDefs
import StarSplitOrder
import StarExtraOrder

/-!
# Singleton tests inside a set of at least three coordinates

If every point of the set forces a target other than itself in the same set,
the existing forced-set lemma supplies two coordinates that can both
be specified at the given cost. This contradicts the two-cost bound.
-/

namespace Stars.FirstAny
open Finset Stars.Extras Stars.Nested

variable {r n A : ℕ} {R : Finset (Fin r → Fin n)} {Z : Finset (Fin r)}

private theorem no_forces (large : n^(r-2) * A^2 < R.card) (many : 3 ≤ Z.card)
    (force : Forces R 1 A Z ∅) : False := by
  obtain ⟨T, _, size, cheap⟩ := forced_set (g := Z.card-1) (by omega) force
  have two : T.card = 2 := by omega
  obtain ⟨U, sub, ne, safeU⟩ := Nested.safe_piece (R := R) (D := A) (I := T) (by rwa [two])
  obtain ⟨x, hx, cost⟩ := cheap U sub ne
  have know : Z \ U ⊆ Uᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  exact (safeU x hx).not_ge ((peak_mono R know x).trans cost)

/-- At least one point has no distinct target at cost A inside Z. -/
theorem avoid_in_set (large : n^(r-2) * A^2 < R.card) (many : 3 ≤ Z.card) :
    ∃ x ∈ Z, ∀ y ∈ Z, y ≠ x → A < peak R {x} y := by
  by_contra! arrows
  apply no_forces large many
  intro P sub card
  obtain ⟨x, rfl⟩ := card_eq_one.mp card
  obtain ⟨y, yz, yx, cost⟩ := arrows x (sub (mem_singleton_self x))
  exact ⟨y, mem_sdiff.mpr ⟨yz, by simpa using yx⟩, notMem_empty _, cost⟩

variable {b c B : ℕ} {d : ℕ → ℕ}

/-- A path through three distinct points allows two successive costs of A. -/
private theorem no_path (large : n^(r-2) * A^2 < R.card)
    {x y z : Fin r} (yx : y ≠ x) (zy : z ≠ y) (zx : z ≠ x)
    (xy : peak R {x} y ≤ A) (yz : peak R {y} z ≤ A) : False := by
  let T : Finset (Fin r) := {y,z}
  have two : T.card = 2 := by simp [T, Ne.symm zy]
  obtain ⟨U, sub, ne, good⟩ := Nested.safe_piece (R := R) (D := A) (I := T) (by rwa [two])
  have xu : x ∉ U := fun h => (show x ∉ T by simp [T, Ne.symm yx, Ne.symm zx]) (sub h)
  have yu := arrow_out (mem_K.mpr ⟨yx,xy⟩) good xu
  have zu := arrow_out (mem_K.mpr ⟨zy,yz⟩) good yu
  obtain ⟨w, hw⟩ := ne
  rcases mem_insert.mp (sub hw) with rfl | hz
  · exact yu hw
  exact zu ((mem_singleton.mp hz) ▸ hw)

/-- If few points are targets of x, ordinary selection finds a safe
c-set avoiding x and all its targets. -/
private theorem enough_targets (h : Hyp R b c A B) (x : Fin r)
    (hit : ∀ S : Finset (Fin r), S.card = c → x ∉ S → safe R B S →
      ∃ y ∈ S, y ∈ K R (A*B) x) :
    b-c+1 ≤ (K R (A*B) x).card := by
  by_contra! few
  let W := (insert x (K R (A*B) x))ᶜ
  have wsize : W.card = r - ((K R (A*B) x).card + 1) := by
    unfold W
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem (by simp)]
  have rank := h.size
  have cb := h.cb
  have two := h.two
  have want : min (W.card - c + 1) c = c := by omega
  have pieces (P : Finset (Fin r)) (_ : P ⊆ W) (size : P.card = min (W.card - c + 1) c) :
      ∃ T ⊆ P, T.Nonempty ∧ safe R B T := by
    apply Nested.safe_piece
    rw [size, want, show r-c = b by omega]
    exact h.lb
  obtain ⟨S, sub, size, good⟩ := select_exact W c (by omega) (safe R B)
    (by simp [safe]) Nested.safe_union pieces
  have xs : x ∉ S := fun hx => mem_compl.mp (sub hx) (mem_insert_self _ _)
  obtain ⟨y, ys, target⟩ := hit S size xs good
  exact mem_compl.mp (sub ys) (mem_insert_of_mem target)

/-- Safety at AB excludes every target in the suffix, so the first
coordinate would force an A-target in the complement in every order. -/
private theorem no_safe_suffix (h : Hyp R b c (d 1) (d b))
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) (S : Finset (Fin r)) (size : S.card = c) :
    ¬ safe R (d 1 * d b) S := by
  intro good
  have low := h.low
  have pre : Sᶜ.card = b := by rw [card_compl, Fintype.card_fin, size, h.size]; omega
  apply no_forces h.la (show 3 ≤ Sᶜ.card by omega)
  exact forced_costs pos (by omega : 1 < b) active obs pre good (by simp)

/-- D-safe c-sets are impossible. For any eligible x, every B-safe
c-set avoiding x meets K x, which therefore has size at least b-c+1. -/
theorem first_facts (h : Hyp R b c (d 1) (d b))
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) : Facts R b c (d 1) (d b) := by
  have low := h.low
  have hit (x : Fin r) (eligible : Eligible R (d 1) x)
      (S : Finset (Fin r)) (size : S.card = c) (xs : x ∉ S) (good : safe R (d b) S) :
      ∃ y ∈ S, y ∈ K R (d 1 * d b) x := by
    have pre : Sᶜ.card = b := by rw [card_compl, Fintype.card_fin, size, h.size]; omega
    have sub : {x} ⊆ Sᶜ := singleton_subset_iff.mpr (mem_compl.mpr xs)
    rcases two_costs pos (by omega : 1 < b) active obs pre good {x} sub
        (card_singleton x) with ⟨y, hy, cost⟩ | ⟨y, ys, cost⟩
    · exact False.elim ((eligible y (by simpa using (mem_sdiff.mp hy).2)).not_ge cost)
    exact ⟨y, ys, mem_K.mpr ⟨fun eq => xs (eq ▸ ys), cost⟩⟩
  refine ⟨?_, hit, fun x hx => enough_targets h x (hit x hx),
    no_safe_suffix h pos active obs, fun _ _ _ => no_path h.la⟩
  have many : 3 ≤ (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin, h.size]
    omega
  obtain ⟨x, _, avoid⟩ := avoid_in_set h.la many
  exact ⟨x, fun y => avoid y (mem_univ y)⟩

end Stars.FirstAny
