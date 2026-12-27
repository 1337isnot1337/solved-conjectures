import GSFourLowerSums

/-!
# The last four positions in an arbitrary order

Among three groups of size at most three, the 4-term suffix has profile
2+1+1, 3+1 or 2+2. In the first case a singleton remains after the
second split. Otherwise a completed group gives the smaller support.
-/

namespace Stars.FourLower
open Finset

variable {r n k j : ℕ}

set_option synthInstance.maxSize 512 in
/-- The four group labels in the suffix. The first three alternatives select
a singleton strictly after the second split. In the last alternative a group
is already complete, and a singleton occurs at or after the second split. -/
private theorem profiles : ∀ a b c d : Fin 3, ¬(b = a ∧ c = a ∧ d = a) →
    (a ≠ b ∧ c ≠ b ∧ d ≠ b) ∨
    (a ≠ c ∧ b ≠ c ∧ d ≠ c) ∨
    (a ≠ d ∧ b ≠ d ∧ c ≠ d) ∨
    ((∃ i : Fin 3, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i) ∧
      ((b ≠ a ∧ c ≠ a ∧ d ≠ a) ∨
       (c ≠ b ∧ d ≠ b) ∨ (b ≠ c ∧ d ≠ c) ∨ (b ≠ d ∧ c ≠ d))) := by
  decide

private theorem before_or_after {l : List (Fin r)} (all : l.toFinset = univ)
    (a : ℕ) (y : Fin r) : y ∈ (l.take a).toFinset ∨ y ∈ l.drop a := by
  rw [List.mem_toFinset, ← List.mem_append, List.take_append_drop, ← List.mem_toFinset, all]
  exact mem_univ _

private theorem single_of_drop {c : Fin r → Fin 3} {l : List (Fin r)}
    (all : l.toFinset = univ) {a : ℕ} {y : Fin r}
    (only : ∀ z ∈ l.drop a, c z = c y → z = y) :
    (group c (c y)).erase y ⊆ (l.take a).toFinset := by
  intro z hz
  obtain ⟨ne,mem⟩ := mem_erase.mp hz
  exact (before_or_after all a z).resolve_right fun h => ne (only z h (mem_group.mp mem))

private theorem full_of_drop {c : Fin r → Fin 3} {l : List (Fin r)}
    (all : l.toFinset = univ) {a : ℕ} {i : Fin 3}
    (none : ∀ z ∈ l.drop a, c z ≠ i) : group c i ⊆ (l.take a).toFinset := by
  intro z hz
  exact (before_or_after all a z).resolve_right fun h => none z h (mem_group.mp hz)

private theorem mono {d : ℕ → ℕ} (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    {i s t : ℕ} (lo : 1 ≤ s) (is : i ≤ s) (st : s ≤ t) (hi : t ≤ r) :
    blockProduct d i s ≤ blockProduct d i t := by
  apply le_trans (Nat.le_mul_of_pos_right _ (blockProduct_pos pos lo hi :
    0 < blockProduct d s t))
  exact (prod_Ico_consecutive d is st).le

private theorem axis {d : ℕ → ℕ} (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    {a t : ℕ} (at' : a < t) (hi : t ≤ r) : d a ≤ blockProduct d a t := by
  have first : d a = blockProduct d a (a+1) := by simp [blockProduct]
  exact first.le.trans (mono pos (by omega) (by omega) at' hi)

private theorem both {d : ℕ → ℕ} (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    {a t : ℕ} (at' : a+1 < t) (hi : t ≤ r) :
    d a * d (a+1) ≤ blockProduct d a t := by
  have first : d a * d (a+1) = blockProduct d a (a+2) := by
    rw [blockProduct, prod_Ico_succ_top (Nat.le_succ a)]
    simp
  exact first.le.trans (mono pos (by omega) (by omega) at' hi)

/-- The linked relation obstructs every order at one of the last two splits. -/
theorem Linked.obstructing [NeZero n] {d : ℕ → ℕ} {c : Fin r → Fin 3}
    {e : Fin k × Fin j ↪ Fin n} {R : Finset (Fin r → Fin n)} (link : Linked c e R)
    (small : ∀ i, (group c i).card ≤ 3)
    {a : ℕ} (rank : r = a+4) (lo : 1 ≤ a)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (fst : 1 < d a) (snd : 1 < d (a+1))
    (size : k*j = d a * d (a+1)) (ja : j ≤ d a) (jb : j ≤ d (a+1)) :
    Obstructing R d := by
  rw [obstructing_iff]
  intro l nd all
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  let u := l[a]'(by omega)
  let v := l[a+1]'(by omega)
  let w := l[a+2]'(by omega)
  let z := l[a+3]'(by omega)
  have tail3 : l.drop (a+1) = [v,w,z] := by
    rw [List.drop_eq_getElem_cons (by omega : a+1 < l.length),
      List.drop_eq_getElem_cons (by omega : a+2 < l.length),
      List.drop_eq_getElem_cons (by omega : a+3 < l.length),
      List.drop_eq_nil_of_le (by omega : l.length ≤ a+4)]
  have tail4 : l.drop a = [u,v,w,z] := by
    rw [List.drop_eq_getElem_cons (by omega : a < l.length), tail3]
  have diff : ¬(c v = c u ∧ c w = c u ∧ c z = c u) := by
    rintro ⟨h₁,h₂,h₃⟩
    have sub : (l.drop a).toFinset ⊆ group c (c u) := by
      intro x hx
      rw [List.mem_toFinset, tail4] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [mem_group] <;> assumption
    have lt := (card_le_card sub).trans (small _)
    rw [List.toFinset_card_of_nodup (nd.sublist (List.drop_sublist a l)), List.length_drop] at lt
    omega
  let Test := ∃ i t : ℕ, 1 ≤ i ∧ i < t ∧ t ≤ r ∧ 1 < d i ∧
      ∃ y, l[t-1]? = some y ∧ conditionalSupport R (l.take i).toFinset y ≤
        ∏ h ∈ Ico i t, d h
  have firstLong (y : Fin r) (hy : y ∈ l.drop (a+1))
      (single : ∀ x ∈ l.drop a, c x = c y → x = y) : Test := by
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hy
    rw [List.getElem?_drop] at hp
    have lt := (List.getElem?_eq_some_iff.mp hp).choose
    have high : a+1+p+1 ≤ r := by omega
    exact ⟨a, a+1+p+1, lo, by omega, high, fst, y, hp,
      (link.single (single_of_drop all single)).trans (size.le.trans (both pos (by omega) high))⟩
  rcases profiles (c u) (c v) (c w) (c z) diff with h | h | h | ⟨⟨i,hi⟩,rest⟩
  · exact firstLong v (by simp [tail3]) (by simp [tail4, h.1, h.2.1, h.2.2])
  · exact firstLong w (by simp [tail3]) (by simp [tail4, h.1, h.2.1, h.2.2])
  · exact firstLong z (by simp [tail3]) (by simp [tail4, h.1, h.2.1, h.2.2])
  have full : group c i ⊆ (l.take a).toFinset :=
    full_of_drop all (by simp [tail4, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])
  have later (y : Fin r) (hy : y ∈ l.drop (a+1))
      (single : ∀ x ∈ l.drop (a+1), c x = c y → x = y) : Test := by
    obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp hy
    rw [List.getElem?_drop] at hp
    have lt := (List.getElem?_eq_some_iff.mp hp).choose
    have high : a+1+p+1 ≤ r := by omega
    have full' : group c i ⊆ (l.take (a+1)).toFinset :=
      full_of_drop all (by simp [tail3, hi.2.1, hi.2.2.1, hi.2.2.2])
    exact ⟨a+1, a+1+p+1, by omega, by omega, high, snd, y, hp,
      (link.complete (single_of_drop all single) full').trans (jb.trans (axis pos (by omega) high))⟩
  rcases rest with h | h | h | h
  · have single : ∀ x ∈ l.drop a, c x = c u → x = u := by
      simp [tail4, h.1, h.2.1, h.2.2]
    exact ⟨a, a+1, lo, by omega, by omega, fst, u, List.getElem?_eq_getElem (by omega),
      (link.complete (single_of_drop all single) full).trans
        (ja.trans (axis pos (by omega) (by omega)))⟩
  · exact later v (by simp [tail3]) (by simp [tail3, h.1, h.2])
  · exact later w (by simp [tail3]) (by simp [tail3, h.1, h.2])
  · exact later z (by simp [tail3]) (by simp [tail3, h.1, h.2])

end Stars.FourLower
