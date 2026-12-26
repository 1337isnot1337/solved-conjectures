import GPShortChords

/-!
# High scores in triangle-free traceable graphs

Write k for the order of the graph minus its transitive capacity.
A missing score t between three and the capacity forces a terminal path
of order h with
3(t−1) ≤ 2h+2 and h ≤ t+k, giving t ≤ 2k+5.
-/

namespace GPInterval.Rank
open Finset

section
variable {V : Type*} {U D : Arcs V} {H S : Finset V} {r : V → ℕ}

/-- In path order, three consecutive selected vertices would force a triangle
by transitivity. The omission count from `forward_path_bound` gives the
ceiling of two thirds of the order, including the last incomplete block. -/
theorem triangle_order (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U H r) (sub : S ⊆ H) (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) :
    S.card ≤ (2 * H.card + 2) / 3 := by
  have := forward_path_bound sym tri ord sub o tr fwd
  omega

end

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {t : ℕ}

/-- The size bounds apply at every path cut of capacity t.
The first inequality counts selected vertices in path order. -/
theorem triangle_cut_bounds [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    {H : Finset V} (inside : PathOrder U H r) (before : HasPath U (univ \ H))
    (target : cap U H = t) (missing : Bip.Missing U t) :
    t - 1 ≤ (2 * H.card + 2) / 3 ∧
    (3 * (t - 1) + 1) / 2 - 1 ≤ H.card ∧
    H.card ≤ t + (Fintype.card V - cap U univ) := by
  obtain ⟨_, path⟩ := before
  obtain ⟨D, R, state, _, _, size, gen⟩ := initial U sym loopless H path
  have high : t ≤ score D := by rw [← target, ← size]; exact score_bound D R gen
  obtain ⟨S, sub, E, o, tr, fwd, bound⟩ :=
    selected_order U sym H r inside.inj state high missing
  have := triangle_order sym tri inside sub o tr fwd
  have growth := cap_growth U E o H univ (subset_univ H)
  have total := card_sdiff_add_card_eq_card (subset_univ H)
  rw [card_univ] at total
  omega

/-- The shortest suffix reaching a missing score t has capacity exactly t.
Its first vertex in the given Hamilton order is essential. -/
theorem triangle_missing_suffix [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U univ r) (lo : 3 ≤ t) (hi : t ≤ cap U univ)
    (missing : Bip.Missing U t) :
    ∃ (H : Finset V) (z : V),
      (∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x) ∧
      (∀ J : Finset V, (∀ x, x ∈ J ↔ Fintype.card V - J.card ≤ r x) →
        J.card < H.card → cap U J < t) ∧
      PathOrder U H (fun x => r x - (Fintype.card V - H.card)) ∧
      HasPath U (univ \ H) ∧ z ∈ H ∧ r z = Fintype.card V - H.card ∧
      cap U H = t ∧ cap U (H.erase z) + 1 = t ∧
      t - 1 ≤ (2 * H.card + 2) / 3 ∧ (3 * (t - 1) + 1) / 2 - 1 ≤ H.card ∧
      H.card ≤ t + (Fintype.card V - cap U univ) := by
  classical
  let n := Fintype.card V
  let suffix := fun H : Finset V => ∀ x, x ∈ H ↔ n - H.card ≤ r x
  let cuts := univ.powerset.filter fun H : Finset V => suffix H ∧ t ≤ cap U H
  have mem (H : Finset V) : H ∈ cuts ↔ suffix H ∧ t ≤ cap U H := by
    simp [cuts]
  have ne : cuts.Nonempty := ⟨univ, (mem _).mpr ⟨by simp [suffix, n], hi⟩⟩
  obtain ⟨H, hH, least⟩ := exists_min_image cuts Finset.card ne
  obtain ⟨endH, high⟩ := (mem H).mp hH
  have shorter (J : Finset V) (s : suffix J) (lt : J.card < H.card) : cap U J < t :=
    lt_of_not_ge fun ge => lt.not_ge (least J ((mem J).mpr ⟨s, ge⟩))
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨R, _, sub, _, _, size⟩ := cap_attained U D o H
  have pos : 0 < H.card := by have := card_le_card sub; omega
  have hn : H.card ≤ n := card_le_univ H
  have lt (x : V) : r x < n := by simpa [n] using ord.lt x (mem_univ _)
  obtain ⟨z, _, hz⟩ := ord.onto (n - H.card) (by rw [card_univ]; exact Nat.sub_lt (pos.trans_le hn) pos)
  have zh := (endH z).mpr hz.ge
  have count := card_erase_add_one zh
  have drop : cap U (H.erase z) < t := by
    refine shorter _ ?_ (by omega)
    intro x
    have same : x = z ↔ r x = r z := ⟨congrArg r, ord.inj x (mem_univ _) z (mem_univ _)⟩
    rw [mem_erase, Ne, same, endH]
    omega
  have growth := cap_growth U D o (H.erase z) H (erase_subset _ _)
  rw [card_sdiff_of_subset (erase_subset _ _)] at growth
  have target : cap U H = t := by omega
  have inside := middle_order ord H (n-H.card) n (Nat.sub_le ..) le_rfl
    (fun x => by simpa only [lt x, and_true] using endH x)
  have before : HasPath U (univ \ H) := by
    refine ⟨_, middle_order ord _ 0 (n-H.card) (Nat.zero_le _) (Nat.sub_le ..) ?_⟩
    intro x
    simp only [mem_sdiff, mem_univ, true_and, endH x]
    omega
  have bounds := triangle_cut_bounds sym loopless tri inside before target missing
  exact ⟨H, z, endH, shorter, inside, before, zh, hz, target, by omega, bounds⟩

/-- A score in the target range can only be missing up to twice the
number of vertices outside a largest transitive set, plus five. -/
theorem triangle_missing_bound (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (lo : 3 ≤ t) (hi : t ≤ cap U univ)
    (missing : Bip.Missing U t) :
    t ≤ 2 * (Fintype.card V - cap U univ) + 5 := by
  classical
  obtain ⟨_, ord⟩ := path
  obtain ⟨H, _, _, _, _, _, _, _, _, _, _, lower, upper⟩ :=
    triangle_missing_suffix sym loopless tri ord lo hi missing
  omega

/-- Every score from 2k+6 through the transitive capacity occurs in a
triangle-free graph with a Hamilton path, where k is the order minus
the capacity. -/
theorem triangle_high_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (t : ℕ) (lo : 2 * (Fintype.card V - cap U univ) + 6 ≤ t)
    (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  by_contra miss
  have := triangle_missing_bound sym loopless tri path (by omega) hi
    (fun D o eq => miss ⟨D, o, eq⟩)
  omega

end GPInterval.Rank
