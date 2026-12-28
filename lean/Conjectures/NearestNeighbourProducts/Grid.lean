import Conjectures.NearestNeighbourProducts.Geometry

/-!
# The sets `N_j`

This file states Lemma 1 of the written proof for the sets `N_j` as they are defined there, in the
coordinates `u = x + y` and `v = x - y`, and connects them with the indices `(a, b)` of
`RawVertex`:

* `gridPoints_disjoint`, `le_doubleSq`, `existsUnique_parent`, `le_doubleSq_of_ne_parent` and
  `ncard_children`: Lemma 1;
* `mem_gridPoints_iff`: the points of `N_j` are the positions of the nodes `node j a b` of `G_L`.
-/

namespace NearestNeighbourProducts

open RawVertex

/-- The set `S_j = {-(2 ^ (L - j) - 1), -(2 ^ (L - j) - 3), …, 2 ^ (L - j) - 1}`. -/
def coordSet (L j : ℕ) : Set ℤ := {x | ∃ i : ℕ, i < 2 ^ (L - j) ∧ x = 2 * i - (2 ^ (L - j) - 1)}

/-- The set `N_j` of the points with coordinates `u, v ∈ 2 ^ j * S_j`. -/
def gridPoints (L j : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ s ∈ coordSet L j, ∃ t ∈ coordSet L j, p = (2 ^ j * s, 2 ^ j * t)}

/-- Twice the square of the distance of two points that are given by their coordinates `u, v`. -/
def doubleSq (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The position of a vertex of `G_L` in the coordinates `u, v`. -/
def position (L : ℕ) (r : RawVertex) : ℤ × ℤ := (gu r - 2 ^ L, gv r - 2 ^ L)

lemma mem_gridPoints_iff {L j : ℕ} (hj : j ≤ L) {p : ℤ × ℤ} :
    p ∈ gridPoints L j ↔ ∃ a b, Valid L (node j a b) ∧ p = position L (node j a b) := by
  have h : (2 : ℤ) ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a, b, ⟨hj, ha, hb⟩, Prod.ext ?_ ?_⟩ <;> simp only [position, gu, gv, h] <;> ring
  · rintro ⟨a, b, ⟨-, ha, hb⟩, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, Prod.ext ?_ ?_⟩ <;>
      simp only [position, gu, gv, h] <;> ring

lemma doubleSq_position (L : ℕ) (r r' : RawVertex) :
    doubleSq (position L r) (position L r') = hor r r' := by
  unfold doubleSq position hor; ring

/-- Lemma 1 (1): the sets `N_0, …, N_L` are pairwise disjoint. -/
theorem gridPoints_disjoint {L i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hij : i ≠ j) :
    Disjoint (gridPoints L i) (gridPoints L j) := by
  wlog h : i < j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨a, b, -, rfl⟩ := (mem_gridPoints_iff hi).1 hp
  obtain ⟨a', b', -, h'⟩ := (mem_gridPoints_iff hj).1 hp'
  have h1 : (2 : ℤ) ^ i * (2 * a + 1) = 2 ^ j * (2 * a' + 1) := by
    have := congrArg Prod.fst h'
    simp only [position, gu] at this
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h2 : (2 : ℤ) ^ i * (2 * a + 1) = 2 ^ i * (2 * (2 ^ k * (2 * a' + 1))) := by
    rw [h1, pow_add, pow_add]; ring
  have h3 := mul_left_cancel₀ (by positivity) h2
  omega

/-- Lemma 1 (2): two different points of `N_j` have distance at least `√2 * 2 ^ j`. -/
theorem le_doubleSq {L j : ℕ} (hj : j ≤ L) {p q : ℤ × ℤ} (hp : p ∈ gridPoints L j)
    (hq : q ∈ gridPoints L j) (hpq : p ≠ q) : 2 * (2 * (2 ^ j) ^ 2) ≤ doubleSq p q := by
  obtain ⟨a, b, -, rfl⟩ := (mem_gridPoints_iff hj).1 hp
  obtain ⟨a', b', -, rfl⟩ := (mem_gridPoints_iff hj).1 hq
  have h1 := one_le_sq_add_sq (s := (a : ℤ) - a') (t := (b : ℤ) - b') (by
    by_contra hc
    push Not at hc
    exact hpq (by rw [show a = a' by omega, show b = b' by omega]))
  have h2 : doubleSq (position L (node j a b)) (position L (node j a' b')) =
      (2 ^ j) ^ 2 * (4 * (((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2)) := by
    rw [doubleSq_position]; simp only [hor, gu, gv]; ring
  have hP : (0 : ℤ) < (2 ^ j) ^ 2 := by positivity
  rw [h2]; nlinarith

/-- The distances between `N_j` and `N_(j+1)`. -/
lemma doubleSq_parent (L j a b a' b' : ℕ) :
    (a' = a / 2 ∧ b' = b / 2 → doubleSq (position L (node j a b)) (position L (node (j + 1) a' b'))
      = 2 * (2 ^ j) ^ 2) ∧
    (¬ (a' = a / 2 ∧ b' = b / 2) → 2 * (5 * (2 ^ j) ^ 2) ≤
      doubleSq (position L (node j a b)) (position L (node (j + 1) a' b'))) := by
  have h2 : doubleSq (position L (node j a b)) (position L (node (j + 1) a' b')) =
      (2 ^ j) ^ 2 * ((2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2) := by
    rw [doubleSq_position]; simp only [hor, gu, gv]; ring
  have hP : (0 : ℤ) < (2 ^ j) ^ 2 := by positivity
  have hsq : ∀ c c' : ℕ, c' = c / 2 → (2 * (c : ℤ) - 4 * c' - 1) ^ 2 = 1 := by
    intro c c' h
    rcases (show 2 * (c : ℤ) - 4 * c' - 1 = 1 ∨ 2 * (c : ℤ) - 4 * c' - 1 = -1 by omega) with
      h | h <;> rw [h] <;> norm_num
  have hodd : ∀ c c' : ℕ, 1 ≤ (2 * (c : ℤ) - 4 * c' - 1) ^ 2 := fun c c' => one_le_sq (by omega)
  have hnine : ∀ c c' : ℕ, c' ≠ c / 2 → 9 ≤ (2 * (c : ℤ) - 4 * c' - 1) ^ 2 :=
    fun c c' h => nine_le_sq (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h2, hsq a a' h.1, hsq b b' h.2]; ring
  · have : 10 ≤ (2 * (a : ℤ) - 4 * a' - 1) ^ 2 + (2 * (b : ℤ) - 4 * b' - 1) ^ 2 := by
      by_cases ha : a' = a / 2
      · have := hnine b b' fun hb => h ⟨ha, hb⟩
        have := hodd a a'
        omega
      · have := hnine a a' ha
        have := hodd b b'
        omega
    rw [h2]; nlinarith

/-- Lemma 1 (3), first part: a point `p` of `N_j` with `j < L` has exactly one parent, a point of
`N_(j+1)` at distance `2 ^ j` from `p`. -/
theorem existsUnique_parent {L j : ℕ} (hj : j < L) {p : ℤ × ℤ} (hp : p ∈ gridPoints L j) :
    ∃! q, q ∈ gridPoints L (j + 1) ∧ doubleSq p q = 2 * (2 ^ j) ^ 2 := by
  obtain ⟨a, b, ⟨-, ha, hb⟩, rfl⟩ := (mem_gridPoints_iff hj.le).1 hp
  have hP : (0 : ℤ) < (2 ^ j) ^ 2 := by positivity
  refine ⟨position L (node (j + 1) (a / 2) (b / 2)), ⟨(mem_gridPoints_iff hj).2
    ⟨_, _, ⟨hj, half_lt hj ha, half_lt hj hb⟩, rfl⟩, (doubleSq_parent _ _ _ _ _ _).1 ⟨rfl, rfl⟩⟩,
    ?_⟩
  rintro q ⟨hq, h⟩
  obtain ⟨a', b', -, rfl⟩ := (mem_gridPoints_iff hj).1 hq
  by_cases hc : a' = a / 2 ∧ b' = b / 2
  · rw [hc.1, hc.2]
  · exact absurd (((doubleSq_parent L j a b a' b').2 hc).trans_eq h) (by omega)

/-- Lemma 1 (3), second part: the points of `N_(j+1)` that are not the parent of `p` have
distance at least `√5 * 2 ^ j` from `p`. -/
theorem le_doubleSq_of_ne_parent {L j : ℕ} (hj : j < L) {p q : ℤ × ℤ} (hp : p ∈ gridPoints L j)
    (hq : q ∈ gridPoints L (j + 1)) (h : doubleSq p q ≠ 2 * (2 ^ j) ^ 2) :
    2 * (5 * (2 ^ j) ^ 2) ≤ doubleSq p q := by
  obtain ⟨a, b, -, rfl⟩ := (mem_gridPoints_iff hj.le).1 hp
  obtain ⟨a', b', -, rfl⟩ := (mem_gridPoints_iff hj).1 hq
  exact (doubleSq_parent L j a b a' b').2 fun hc => h ((doubleSq_parent L j a b a' b').1 hc)

/-- Lemma 1 (3), third part: every point of `N_(j+1)` is the parent of four points of `N_j`. -/
theorem ncard_children {L j : ℕ} (hj : j < L) {q : ℤ × ℤ} (hq : q ∈ gridPoints L (j + 1)) :
    {p | p ∈ gridPoints L j ∧ doubleSq p q = 2 * (2 ^ j) ^ 2}.ncard = 4 := by
  obtain ⟨a, b, ⟨-, ha, hb⟩, rfl⟩ := (mem_gridPoints_iff hj).1 hq
  rw [Nat.succ_eq_add_one] at ha hb
  have hP : (0 : ℤ) < (2 ^ j) ^ 2 := by positivity
  have hpow : 2 ^ (L - j) = 2 * 2 ^ (L - (j + 1)) := by
    rw [← pow_succ']; congr 1; omega
  let f : Fin 2 × Fin 2 → ℤ × ℤ := fun e => position L (node j (2 * a + e.1) (2 * b + e.2))
  have hf : Function.Injective f := by
    intro e e' h
    have h0 : (2 : ℤ) ^ j ≠ 0 := by positivity
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [f, position, gu, gv, sub_left_inj, mul_right_inj' h0] at h1 h2
    push_cast at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h : {p | p ∈ gridPoints L j ∧ doubleSq p (position L (node (j + 1) a b)) = 2 * (2 ^ j) ^ 2} =
      Set.range f := by
    ext p
    constructor
    · rintro ⟨hp, h⟩
      obtain ⟨a', b', -, rfl⟩ := (mem_gridPoints_iff hj.le).1 hp
      by_cases hc : a = a' / 2 ∧ b = b' / 2
      · refine ⟨(⟨a' % 2, by omega⟩, ⟨b' % 2, by omega⟩), ?_⟩
        simp only [f]
        rw [show 2 * a + a' % 2 = a' by omega, show 2 * b + b' % 2 = b' by omega]
      · have := (doubleSq_parent L j a' b' a b).2 hc
        omega
    · rintro ⟨e, rfl⟩
      refine ⟨(mem_gridPoints_iff hj.le).2 ⟨_, _, ⟨hj.le, ?_, ?_⟩, rfl⟩, ?_⟩
      · omega
      · omega
      · exact (doubleSq_parent _ _ _ _ _ _).1 ⟨by omega, by omega⟩
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]
  simp

end NearestNeighbourProducts
