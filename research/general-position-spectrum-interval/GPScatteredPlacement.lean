import GPScatteredDefs
import GPConsecutivePair
import GPEndpointCut

/-!
# Placing a separating pair in a Hamilton order

Each stretch left after deletion stays on one side of any witnessing
partition. An edge from the middle stretch to the first therefore
forces the last stretch to be anticomplete to both.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ}
    {p q : V} {t : ℕ} {M H : Finset V}

/-- Membership in the partition is constant along each intact stretch. -/
private theorem same_stretch (ord : PathOrder U univ r) {C : Set V}
    (side : ∀ x ∈ H, ∀ y ∈ H, U x y → (x ∈ C ↔ y ∈ C))
    (i j : ℕ) (sub : ∀ u, i ≤ r u → r u < j → u ∈ H)
    (x y : V) (ix : i ≤ r x) (xj : r x < j) (iy : i ≤ r y) (yj : r y < j) :
    x ∈ C ↔ y ∈ C := by
  obtain ⟨a, ha, ra⟩ := ord.onto i (ix.trans_lt (ord.lt x (mem_univ _)))
  have same (u : V) (lo : i ≤ r u) (hi : r u < j) : u ∈ C ↔ a ∈ C := by
    induction eq : r u - i generalizing u with
    | zero => rw [ord.inj u (mem_univ _) a ha (by omega)]
    | succ k ih =>
      obtain ⟨v, hv, rv⟩ := ord.onto (i + k) (by have := ord.lt u (mem_univ _); omega)
      have vu := ord.next v hv u (mem_univ _) (by omega)
      have vl : i ≤ r v := by omega
      have vh : r v < j := by omega
      exact (side v (sub v vl vh) u (sub u lo hi) vu).symm.trans (ih v vl vh (by omega))
  exact (same x ix xj).trans (same y iy yj).symm

variable [DecidableEq V]

private theorem scattered_of_hit (ord : PathOrder U univ r)
    (left : 1 ≤ r p) (gap : r p + 1 < r q) (right : 1 ≤ reverseRank r q)
    (mid : ∀ v, v ∈ M ↔ r p < r v ∧ r v < r q)
    (cut : DisconnectedOn U ((univ.erase p).erase q))
    (hit : ∃ x ∈ M, ∃ y ∈ front r (r p), U x y) :
    Scattered U r (front r (r p)) M (front (reverseRank r) (reverseRank r q)) p q := by
  refine ⟨ord, left, gap, right, rfl, mid, rfl, hit, ?_⟩
  obtain ⟨C, a, ha, b, hb, ac, bc, side⟩ := cut
  obtain ⟨x, hx, y, hy, xy⟩ := hit
  have lt (v : V) : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
  have mem (v : V) : v ∈ (univ.erase p).erase q ↔ r v ≠ r q ∧ r v ≠ r p := by
    have same (u : V) : v = u ↔ r v = r u := ⟨congrArg r, ord.inj v (mem_univ _) u (mem_univ _)⟩
    simp only [mem_erase, mem_univ, and_true, Ne, same]
  rw [mid] at hx
  rw [mem_front] at hy
  have link := side x ((mem x).mpr (by omega)) y ((mem y).mpr (by omega)) xy
  have early (z : V) (hz : r z < r q) (ne : r z ≠ r p) : z ∈ C ↔ x ∈ C := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (same_stretch ord side 0 (r p) (fun u _ hu => (mem u).mpr (by omega))
        z y (Nat.zero_le _) h (Nat.zero_le _) hy).trans link.symm
    exact same_stretch ord side (r p + 1) (r q) (fun u lo hi => (mem u).mpr (by omega))
      z x h hz hx.1 hx.2
  intro u hu v hv uv
  simp only [mem_union, mem_front, mid] at hu
  have vq : r q < r v := by
    rw [mem_front, reverseRank, reverseRank] at hv
    have := lt q
    omega
  have edge := side u ((mem u).mpr (by omega)) v ((mem v).mpr (by omega)) uv
  have vx := edge.symm.trans (early u (by omega) (by omega))
  have all (z : V) (hz : z ∈ (univ.erase p).erase q) : z ∈ C ↔ x ∈ C := by
    rw [mem] at hz
    rcases lt_or_gt_of_ne hz.1 with h | h
    · exact early z h hz.2
    exact (same_stretch ord side (r q + 1) (Fintype.card V)
      (fun w lo _ => (mem w).mpr (by omega)) z v h (lt z) vq (lt v)).trans vx
  exact bc ((all b hb).mpr ((all a ha).mp ac))

/-- A missing score rules out endpoints and consecutive attachments.
The separated-middle theorem supplies an edge to an outer stretch,
which we place first by choosing the direction of the path. -/
theorem scattered_placement (m : MissingDegree U t) (path : HasPath U univ)
    (p q : V) (pq : p ≠ q) (cut : DisconnectedOn U ((univ.erase p).erase q)) :
    ∃ (r : V → ℕ) (I M B : Finset V) (x y : V), Scattered U r I M B x y := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨p, q, before, cut⟩ :
      ∃ p q, r p < r q ∧ DisconnectedOn U ((univ.erase p).erase q) := by
    have ne : r p ≠ r q := fun h => pq (ord.inj p (mem_univ _) q (mem_univ _) h)
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨p, q, h, cut⟩
    exact ⟨q, p, h, by rw [erase_right_comm]; exact cut⟩
  have swap : DisconnectedOn U ((univ.erase q).erase p) := by rw [erase_right_comm]; exact cut
  have target : 2 ≤ t ∧ t ≤ cap U univ := ⟨le_trans (by decide) m.low, m.high.le⟩
  have rev := reverse_order m.sym ord
  have left : 1 ≤ r p := Nat.pos_of_ne_zero fun h => m.miss
    ((endpoint_cut_spectrum U m.sym m.loopless ord q p h cut t).mpr target)
  have right : 1 ≤ reverseRank r q := Nat.pos_of_ne_zero fun h => m.miss
    ((endpoint_cut_spectrum U m.sym m.loopless rev p q h swap t).mpr target)
  have gap : r p + 1 < r q := lt_of_le_of_ne before fun h => m.miss
    ((consecutive_pair_spectrum U m.sym m.loopless ord p q h cut t).mpr target)
  let M := univ.filter (fun v => r p < r v ∧ r v < r q)
  have mid (v) : v ∈ M ↔ r p < r v ∧ r v < r q := by simp [M]
  by_cases first : ∃ x ∈ M, ∃ y ∈ front r (r p), U x y
  · exact ⟨_, _, _, _, _, _, scattered_of_hit ord left gap right mid cut first⟩
  have lt (v : V) : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
  have bound := lt q
  by_cases last : ∃ x ∈ M, ∃ y ∈ front (reverseRank r) (reverseRank r q), U x y
  · have mid' (v) : v ∈ M ↔ reverseRank r q < reverseRank r v ∧
        reverseRank r v < reverseRank r p := by
      have := lt v
      rw [mid]
      unfold reverseRank
      omega
    exact ⟨_, _, _, _, _, _, scattered_of_hit rev right (by unfold reverseRank; omega)
      (by unfold reverseRank; omega) mid' swap last⟩
  exfalso
  apply m.miss
  refine (separated_middle_spectrum U m.sym m.loopless ord M p q gap mid ?_ ?_ t).mpr target
  · intro z hz v zv
    have early : ¬ r v < r p := fun h => first ⟨z, hz, v, mem_front.mpr h, zv⟩
    have late : ¬ r q < r v := fun h => last ⟨z, hz, v, mem_front.mpr
      (by have := lt v; unfold reverseRank; omega), zv⟩
    have same (u : V) : v = u ↔ r v = r u :=
      ⟨congrArg r, ord.inj v (mem_univ _) u (mem_univ _)⟩
    rw [mid, same p, same q]
    omega
  obtain ⟨a, _, ra⟩ := ord.onto 0 (by rw [card_univ]; omega)
  have outside : (((univ \ M).erase p).erase q).Nonempty := by
    refine ⟨a, ?_⟩
    have same (u : V) : a = u ↔ r a = r u :=
      ⟨congrArg r, ord.inj a (mem_univ _) u (mem_univ _)⟩
    simp only [mem_erase, mem_sdiff, mem_univ, true_and, Ne, same, mid]
    omega
  have size := outside.card_pos
  have hp : p ∈ univ \ M := by simp [mid]
  have hq : q ∈ (univ \ M).erase p := by
    have ne : q ≠ p := fun h => by rw [h] at before; omega
    simp [mid, ne]
  rw [card_erase_of_mem hq, card_erase_of_mem hp] at size
  omega

end GPInterval.Rank.Pair
