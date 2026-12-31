import StarFirstAnyMixed
import StarExtraOrder

/-!
# Splits at positions one and two in ranks three and four

Above the second-split bound every point has an outgoing arrow.
A set safe at the product threshold that avoids a point must also
avoid the target of its arrow. On at most four points this observation
and the product bound give a safe suffix. Its two-point complement
then forces a cost at the first threshold after one product cost.
-/

namespace Stars.FirstAny
open Finset Stars.Extras Stars.Nested

variable {r c n D : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}

/-- A safe suffix at the second threshold exists avoiding any chosen point. -/
private theorem two_arrows (size : r = 2+c) (high : c ≤ 2)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,2] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) (large : n^2 * d 2^c < R.card) :
    ∀ x, ∃ y, y ∈ K R (d 1*d 2) x := by
  intro x
  let W : Finset (Fin r) := ({x} : Finset (Fin r))ᶜ
  have count : W.card = r-1 := by
    unfold W
    rw [card_compl, Fintype.card_fin, card_singleton]
  have pieces (P : Finset (Fin r)) (_ : P ⊆ W) (card : P.card = min (W.card-c+1) c) :
      ∃ S ⊆ P, S.Nonempty ∧ safe R (d 2) S := by
    apply Nested.safe_piece
    rwa [show P.card = c by omega, show r-c = 2 by omega]
  obtain ⟨S, sub, cs, good⟩ := select_exact W c (by omega) (safe R (d 2))
    (by simp [Nested.safe]) Nested.safe_union pieces
  have xs : x ∉ S := fun hx => mem_compl.mp (sub hx) (mem_singleton_self x)
  have pre : Sᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, cs]; omega
  rcases two_costs pos (by decide : 1 < 2) active obs pre good {x}
      (singleton_subset_iff.mpr (mem_compl.mpr xs)) (card_singleton x) with
      ⟨y, hy, price⟩ | ⟨y, hy, price⟩
  · have le := Nat.le_mul_of_pos_right (d 1) ((active 2).mp (by simp)).2.2.le
    exact ⟨y, mem_K.mpr ⟨by simpa using (mem_sdiff.mp hy).2, price.trans le⟩⟩
  exact ⟨y, mem_K.mpr ⟨fun eq => xs (eq ▸ hy), price⟩⟩

/-- For each x, a nonempty safe subset of its complement misses at
least two points in total. If all such sets are too small, two
different safe singletons give the required pair. -/
private theorem two_suffix (size : r = 2+c) (low : 1 ≤ c) (high : c ≤ 2)
    (large : n^(r-min 3 (r-1)) * D^min 3 (r-1) < R.card)
    (arrows : ∀ x, ∃ y, y ∈ K R D x) :
    ∃ S : Finset (Fin r), S.card = c ∧ safe R D S := by
  by_contra! miss
  have single (x : Fin r) : ∃ y, y ≠ x ∧ safe R D {y} ∧ c = 2 := by
    let W : Finset (Fin r) := ({x} : Finset (Fin r))ᶜ
    have count : W.card = r-1 := by
      unfold W
      rw [card_compl, Fintype.card_fin, card_singleton]
    have many : n^(r-W.card) * D^W.card < R.card := by
      rwa [show W.card = min 3 (r-1) by omega]
    obtain ⟨S, sub, ne, good⟩ := Nested.safe_piece many
    have xs : x ∉ S := fun hx => mem_compl.mp (sub hx) (mem_singleton_self x)
    obtain ⟨y, hy⟩ := arrows x
    have proper : S ⊂ W := ⟨sub, fun back => arrow_out hy good xs
      (back (mem_compl.mpr (by simpa using (mem_K.mp hy).1)))⟩
    have lt := card_lt_card proper
    have pos := card_pos.mpr ne
    have other : S.card ≠ c := fun eq => miss S eq good
    obtain ⟨z, eq⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have zx : z ≠ x := fun e => xs (by rw [eq, e]; exact mem_singleton_self x)
    exact ⟨z, zx, eq ▸ good, by omega⟩
  obtain ⟨x, _, hx, two⟩ := single ⟨0, by omega⟩
  obtain ⟨y, ne, hy, _⟩ := single x
  have both := Nested.safe_union hx hy
  rw [singleton_union] at both
  exact miss _ ((card_pair ne.symm).trans two.symm) both

/-- Choose an arrow from the safe suffix. The two complementary
points force a first-threshold arrow in either direction, so its
target can be kept distinct from both ends of the chosen arrow. -/
private theorem two_charges (size : r = 2+c) (low : 1 ≤ c)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,2] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (obs : Obstructing R d) (arrows : ∀ x, ∃ y, y ∈ K R (d 1*d 2) x)
    {S : Finset (Fin r)} (cs : S.card = c) (good : safe R (d 1*d 2) S) :
    R.card ≤ n^(r-2) * d 1 * (d 1*d 2) := by
  have pre : Sᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, cs]; omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨w, hw⟩ := arrows x
  obtain ⟨z,hz,cover⟩ : ∃ z ∈ Sᶜ, w ∈ Sᶜ → w = z := by
    by_cases hit : w ∈ Sᶜ
    · exact ⟨w,hit,fun _ => rfl⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
    exact ⟨z,hz,fun key => (hit key).elim⟩
  have force := forced_costs (Y := ∅) pos (by decide : 1 < 2) active obs pre good (by simp)
  obtain ⟨y, hy, _, cheap⟩ := force {z} (singleton_subset_iff.mpr hz) (card_singleton z)
  obtain ⟨out, other⟩ := mem_sdiff.mp hy
  have yz : y ≠ z := by simpa using other
  have xy : x ≠ y := fun eq => mem_compl.mp out (eq ▸ hx)
  have wy : w ≠ y := by
    intro eq
    exact yz (eq.symm.trans (cover (eq.symm ▸ out)))
  have free : Free R (d 1) {y} := by
    intro U sub ne ok
    have zu : z ∉ U := fun h => yz (mem_singleton.mp (sub h)).symm
    obtain ⟨v, hv⟩ := ne
    have yu : y ∈ U := (mem_singleton.mp (sub hv)) ▸ hv
    exact arrow_out (mem_K.mpr ⟨yz,cheap⟩) ok zu yu
  obtain ⟨wx, early⟩ := mem_K.mp hw
  have count := arrow_free_bound wx.symm early (show x ∉ ({y} : Finset (Fin r)) by simp [xy])
    (show w ∉ ({y} : Finset (Fin r)) by simp [wy]) free
  rw [card_singleton, pow_one, show r-1-1 = r-2 by omega] at count
  exact count.trans_eq (by ac_rfl)

/-- Upper bound for the two active positions 1 and 2 in ranks 3 and 4. -/
theorem two_relation_bound (size : r = 2+c) (low : 1 ≤ c) (high : c ≤ 2)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [1,2] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    relationMaximum r n d ≤ max (max (n^(r-min 3 (r-1)) * (d 1*d 2)^min 3 (r-1))
      (n^(r-2) * d 1 * (d 1*d 2))) (n^2 * d 2^c) := by
  classical
  apply Finset.sup_le
  intro R hR
  have obs := (mem_filter.mp hR).2
  by_contra bad
  have large := lt_of_not_ge bad
  rw [max_lt_iff, max_lt_iff] at large
  obtain ⟨⟨prod, mixed⟩, second⟩ := large
  have arrows := two_arrows size high pos active obs second
  obtain ⟨S,cs,good⟩ := two_suffix size low high prod arrows
  exact mixed.not_ge (two_charges size low pos active obs arrows cs good)

end Stars.FirstAny
